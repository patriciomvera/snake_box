import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925227) (lf 1062939682751217700) (lf 57349)) (node (lf 1261056275853262856) (lf 3391803) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 3288670225) (lf 98966650126366) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 1062965521677123622) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 22541129293831) (lf 892977) (lf 8707800041680603316260) (lf 22541129293831)) (node (lf 417827) (lf 3178869) (lf 417827) (lf 417827)) (node (lf 12282388631) (lf 837765196524503086) (lf 12282388631) (lf 12282388631)) (node (lf 102762974726248130400632900) (lf 1071984268823871592) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7527046280383705464964) (lf 8389615675) (lf 8707718984583891894322) (lf 7527046280383705464964)) (node (lf 11342766217) (lf 1597564) (lf 11342766217) (lf 11342766217)) (node (lf 34638576148511) (lf 136353669906516) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 8781713103371979554824) (lf 614427) (lf 614427))) (node (node (lf 114910844559497) (lf 3293455) (lf 114910844559497) (lf 114910844559497)) (node (lf 792728653582860428) (lf 112160387203096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135164195684672269221896) (lf 1004399483456716814) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 765690006005432334) (lf 1892547) (lf 1892547)))) (node (node (node (lf 1204359) (lf 1941613) (lf 96767761154096) (lf 1204359)) (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 98967321215016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297806) (lf 122607358148656) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 110512261111943) (lf 66528306159701) (lf 1044926379994873894) (lf 110512261111943)) (node (lf 99517145063557) (lf 79169333723152) (lf 99517145063557) (lf 99517145063557)) (node (lf 16711606425) (lf 136351522422836) (lf 16711606425) (lf 16711606425)) (node (lf 679959) (lf 639585917903945736) (lf 679959) (lf 679959))) (node (node (lf 96216999387271) (lf 8523833407) (lf 1071986461069115452) (lf 96216999387271)) (node (lf 90068884532267570048622626) (lf 918813493921284112) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551833775) (lf 950337595827666952) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 792721504743063564) (lf 6510321749) (lf 6510321749))) (node (node (lf 12013756563) (lf 3391773) (lf 12013756563) (lf 12013756563)) (node (lf 61026184060943) (lf 11274616860) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 950356288330924052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 747685509006147604) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 4630618117) (lf 1957999) (lf 1099005863165591656) (lf 4630618117)) (node (lf 10478164998020038557708) (lf 3391829) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8929061901273685835922) (lf 6641611587432091074604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 1062965522482430002) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 2885804043) (lf 1117027414004498644) (lf 1044928579018129450) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 13087637548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 67624059232299) (lf 112162668904506) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023623) (lf 738665109706276872) (lf 2023623) (lf 2023623))) (node (node (lf 26939175854093) (lf 1040481) (lf 26939175854093) (lf 26939175854093)) (node (lf 8633913991695749628042) (lf 100065222246416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 97926681115941660810297348) (lf 936823494854443016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 7674611223571009454092) (lf 778271) (lf 778271))) (node (node (lf 117108257235091) (lf 3326245) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403519221931) (lf 95665833492508) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 10738098236) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 747678906030800916) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1006706695) (lf 1144045712696787118) (lf 8707655926492527198244) (lf 1006706695)) (node (lf 8191210140627843104918) (lf 3473761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12148170901) (lf 116559775957036) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556881) (lf 1044951124778221630) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 42334217707533) (lf 17114783975) (lf 1044931877553012784) (lf 42334217707533)) (node (lf 57727112241189) (lf 13087752250) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 855758700152324104) (lf 14564368585) (lf 14564368585))) (node (node (lf 97316511015053) (lf 3457287) (lf 97316511015053) (lf 97316511015053)) (node (lf 59927477755949) (lf 900799098633388048) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528711) (lf 950357387305697292) (lf 4899528711) (lf 4899528711)) (node (lf 876645) (lf 1071933684510588940) (lf 876645) (lf 876645))) (node (node (lf 3691175943) (lf 3522863) (lf 3691175943) (lf 3691175943)) (node (lf 131404458745999) (lf 15033171996) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960662733) (lf 122606552842276) (lf 130306960662733) (lf 130306960662733)) (node (lf 7047028777) (lf 1044916484390223892) (lf 7047028777) (lf 7047028777))))) (node (node (node (node (lf 90119) (lf 8255266859) (lf 91270203015206) (lf 90119)) (node (lf 88520954929289) (lf 3244349) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524493969) (lf 837756400431480862) (lf 97318524493969) (lf 97318524493969)) (node (lf 100949364644900102929432590) (lf 950357389318963242) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 40134926016521) (lf 7047094321) (lf 9003083054849314373668) (lf 40134926016521)) (node (lf 1466531) (lf 3252619) (lf 1466531) (lf 1466531)) (node (lf 16577454263) (lf 116559910174766) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771093) (lf 1099009165123027054) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1171471) (lf 17114816699) (lf 1071961172301299772) (lf 1171471)) (node (lf 97318121808009) (lf 954875282128011340) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638307647519) (lf 15033401440) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810635) (lf 6493893502061884063756) (lf 1810635) (lf 1810635))) (node (node (lf 7674638247921714299016) (lf 3457297) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1062944631225090188) (lf 136349643374616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 950363984509779982) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 801718803024461838) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1335435) (lf 8389500973) (lf 1098976176351641650) (lf 1335435)) (node (lf 10671579283) (lf 3457353) (lf 10671579283) (lf 10671579283)) (node (lf 92487031319406406267060242) (lf 102265856147496) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 950373882396278832) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 110511187435657) (lf 68727329300565) (lf 8560172046994641551398) (lf 110511187435657)) (node (lf 125906229436549) (lf 918841536031588368) (lf 125906229436549) (lf 125906229436549)) (node (lf 16711491737) (lf 9150503893848021368884) (lf 16711491737) (lf 16711491737)) (node (lf 974871) (lf 6567707497755597504520) (lf 974871) (lf 974871))) (node (node (lf 113811198713999) (lf 140204578889919) (lf 9003074065242245660740) (lf 113811198713999)) (node (lf 102816082665643) (lf 6862945479326081286160) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298414) (lf 1004392885984198664) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8389369941) (lf 1062937482385784844) (lf 8389369941) (lf 8389369941))) (node (node (lf 29139004465171) (lf 3522845) (lf 29139004465171) (lf 29139004465171)) (node (lf 34637770743823) (lf 783720896249823260) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 950363984912433172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 936836693356052500) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 9463472261) (lf 7449731119) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 3539285) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 64325524299827) (lf 7379508371979579588652) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223433) (lf 116011630624828) (lf 6510223433) (lf 6510223433))) (node (node (lf 13624254603) (lf 1103514964915290292) (lf 8560145027595900534826) (lf 13624254603)) (node (lf 127004935774343) (lf 837765199141748782) (lf 127004935774343) (lf 127004935774343)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 747672308961034248) (lf 1777753) (lf 1777753))) (node (node (lf 44533509398543) (lf 991329) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055131661) (lf 9371783738148436525072) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713432342661) (lf 1044951121154342920) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 7010555458514021908492) (lf 1826975) (lf 1826975))) (node (node (lf 117110136316053) (lf 3260711) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015240155279) (lf 954862082686615580) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 116012436684880) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 765693304540315668) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 79187223900077411688054791) (lf 7449976913) (lf 9002812838871671652388) (lf 79187223900077411688054791)) (node (lf 88521357598865) (lf 3195235) (lf 88521357598865) (lf 88521357598865)) (node (lf 12148056213) (lf 139649520484396) (lf 12148056213) (lf 12148056213)) (node (lf 1008921229322190992) (lf 1098994320306765886) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 81000834017446539126980612) (lf 2039929) (lf 8707718983484380266544) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 13423370312) (lf 26940786647049) (lf 26940786647049)) (node (lf 68723570860077) (lf 113263388508236) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711950553) (lf 1062924286098374664) (lf 16711950553) (lf 16711950553))) (node (node (lf 114908697059465) (lf 3260681) (lf 114908697059465) (lf 114908697059465)) (node (lf 59926403915789) (lf 10200776728) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503843527) (lf 950367282910494732) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 8707800028486463782924) (lf 942183) (lf 942183))) (node (node (lf 12282175639) (lf 3309873) (lf 12282175639) (lf 12282175639)) (node (lf 8781505959783715651726) (lf 954873077803057180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1062965521542905892) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915945) (lf 8707745989688981749780) (lf 136904835915945) (lf 136904835915945))))) (node (node (node (node (lf 548883) (lf 15906726091) (lf 792727003643379754) (lf 548883)) (node (lf 10805780629) (lf 3244351) (lf 10805780629) (lf 10805780629)) (node (lf 97318457409680) (lf 116558836432926) (lf 97318457409680) (lf 97318457409680)) (node (lf 131405666967751) (lf 950373881993625642) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 79791760605864921497911300) (lf 7852679219) (lf 792724797909237798) (lf 79791760605864921497911300)) (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015642841239) (lf 139649654702126) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 6493884492663606050824) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 43433863667727) (lf 8389615677) (lf 1071964470836232252) (lf 43433863667727)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 11732696719070832476190) (lf 17046683772) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1728715) (lf 6051198665889813790732) (lf 1728715) (lf 1728715))) (node (node (lf 1204243) (lf 3277077) (lf 1204243) (lf 1204243)) (node (lf 34637904994347) (lf 774706000279355420) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035269) (lf 1062965520066510862) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 1062927584633257998) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 7158066364012550996100) (lf 130307900154029) (lf 129753110380604) (lf 7158066364012550996100)) (node (lf 12550627467) (lf 3440973) (lf 12550627467) (lf 12550627467)) (node (lf 133603213615283) (lf 116559507521576) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 1071972721602969648) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 7379382255801213173892) (lf 112434676543674628493180980) (lf 7010555475006696325162) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 1335324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1116992775226982552) (lf 112162400469046) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 2023641) (lf 765699906710355976) (lf 2023641) (lf 2023641))) (node (node (lf 6420178585566483398790) (lf 1148555360443547838) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 129205167038635) (lf 8264898028930557345808) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371806279240076607646) (lf 1004399483054063624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 7674584201973245181964) (lf 8389369885) (lf 8389369885))) (node (node (lf 46732801155093) (lf 3473695) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585063) (lf 11543085084) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893214411) (lf 1062965520469164052) (lf 13893214411) (lf 13893214411)) (node (lf 16443613413) (lf 6567779561946705330196) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 10000375941) (lf 140203773485231) (lf 7231889378995314442276) (lf 10000375941)) (node (lf 88521357615247) (lf 3359067) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661720085) (lf 102266124582956) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858317001) (lf 127558314950716) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 11476885643) (lf 7986896951) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 6715398561535624495238) (lf 12080021539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001528610987) (lf 900822188377571386) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 7674611221371986198536) (lf 5973385241) (lf 5973385241))) (node (node (lf 44533509398537) (lf 3219847) (lf 44533509398537) (lf 44533509398537)) (node (lf 59926403964965) (lf 116557896908816) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 1098994316682887176) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 8707655913298387664908) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 954862087250813074) (lf 3162411) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 96218744414351) (lf 12482723868) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 130856044986478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 8560081965106489327636) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 13355786375) (lf 7449944113) (lf 1044925280483246116) (lf 13355786375)) (node (lf 88521290481808) (lf 3342697) (lf 88521290481808) (lf 88521290481808)) (node (lf 1098977826827436180) (lf 98967723868206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1071972722945146948) (lf 696403) (lf 696403))) (node (node (lf 112709673787531) (lf 16712130805) (lf 8781713125362212110384) (lf 112709673787531)) (node (lf 10920940892388331913224) (lf 13826023502) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 68723570810909) (lf 13691224140) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711884953) (lf 7674728314962298044424) (lf 16711884953) (lf 16711884953))) (node (node (lf 88520417976457) (lf 3195149) (lf 88520417976457) (lf 88520417976457)) (node (lf 130304007577771) (lf 7822176175558769311768) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 1071972719187050508) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 6493920524759159963662) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12282224791) (lf 3277107) (lf 12282224791) (lf 12282224791)) (node (lf 26941189365777) (lf 112158508154908) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 1004399485067329574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 8707908119275567382548) (lf 128108474212521) (lf 128108474212521))))) (node (node (node (node (lf 1204357) (lf 16040943787) (lf 1044928582776586282) (lf 1204357)) (node (lf 119307817394313) (lf 3195205) (lf 119307817394313) (lf 119307817394313)) (node (lf 32439284441139) (lf 139648580960286) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 84122371432583) (lf 16577880243) (lf 7010564480006927826982) (lf 84122371432583)) (node (lf 88255274414894044026257412) (lf 3539325) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12282405017) (lf 112162266251316) (lf 12282405017) (lf 12282405017)) (node (lf 729159) (lf 8707493781512778776584) (lf 729159) (lf 729159))) (node (node (lf 87420906365067) (lf 68727329366077) (lf 1098992666072973372) (lf 87420906365067)) (node (lf 15637749897) (lf 774698303697944592) (lf 15637749897) (lf 15637749897)) (node (lf 105015911243935) (lf 1144024264971616328) (lf 105015911243935) (lf 105015911243935)) (node (lf 1663131) (lf 8707529812508821061644) (lf 1663131) (lf 1663131))) (node (node (lf 10134659219) (lf 3424537) (lf 10134659219) (lf 10134659219)) (node (lf 26941189316623) (lf 954849988058529820) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668971721) (lf 116009215361044) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258181) (lf 8781532962685419290638) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 2483101701) (lf 1067481769849749676) (lf 1071964474192019524) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 3440975) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6863008549520194945170) (lf 139649252048936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 950363986925699122) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 7379454317793767399556) (lf 136905641205973) (lf 8707664936990316838954) (lf 7379454317793767399556)) (node (lf 30239724199943) (lf 10940039198) (lf 30239724199943) (lf 30239724199943)) (node (lf 34638710399027) (lf 136351656640566) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 1062937482117349384) (lf 1728663) (lf 1728663))) (node (node (lf 7600842271574581174406) (lf 8523849849) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6862972516324592599178) (lf 7600842263873569800208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 74773166522376) (lf 1663171) (lf 1663171)) (node (lf 123160135106764) (lf 747674507984289804) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 83418980840614172431630340) (lf 3195173) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91277957943850287122137102) (lf 11677319196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634004080183119200394) (lf 116009618112550) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 13221666949) (lf 140203773255855) (lf 792723698397610020) (lf 13221666949)) (node (lf 105014166282383) (lf 3318163) (lf 105014166282383) (lf 105014166282383)) (node (lf 11363464594523139899412) (lf 9371783753541599313964) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912858284177) (lf 130856044576828) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 15944059559947) (lf 16712130791) (lf 8707664940288851722288) (lf 15944059559947)) (node (lf 8486322024707295297670) (lf 918841538447507508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126004372998078634) (lf 1116994970491748410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901705) (lf 8707655911099364409352) (lf 8120901705) (lf 8120901705))) (node (node (lf 10035389090457605750792) (lf 3293443) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 33538393350181) (lf 139647641436176) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 950349690724188172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764448) (lf 882782497342455820) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 131403384971407) (lf 13422362652) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 950356289404665892) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 9002812830075578630164) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 11208417415) (lf 893033) (lf 7674728330355460833316) (lf 11208417415)) (node (lf 123156108083344) (lf 3342701) (lf 123156108083344) (lf 123156108083344)) (node (lf 11437512784544503578662) (lf 100067235512366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 1062965524495695952) (lf 1728659) (lf 1728659))) (node (node (lf 112711552868493) (lf 16712114393) (lf 1062947375842558002) (lf 112711552868493)) (node (lf 128104447402149) (lf 15033983072) (lf 128104447402149) (lf 128104447402149)) (node (lf 95509714816837451367415836) (lf 136353267253326) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778267) (lf 8707800026287440527368) (lf 778267) (lf 778267))) (node (node (lf 114909770817677) (lf 3326221) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318390243469) (lf 100065759117336) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 950349690858405902) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 1062937482520002574) (lf 1876163) (lf 1876163))) (node (node (lf 1261021641035644936) (lf 3408183) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3288719377) (lf 92369580261406) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 950363986120392742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1049465172316979368) (lf 792723705108496420) (lf 1049465172316979368) (lf 1049465172316979368)))))) (node (node (node (node (node (lf 90117) (lf 7449976939) (lf 1098968479770247204) (lf 90117)) (node (lf 1261056275853246472) (lf 3440955) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11215841098488869093392) (lf 9150395795362336374814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644900102929465414) (lf 1071972720931880998) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 40134925950983) (lf 7315529777) (lf 8781587017975575740452) (lf 40134925950983)) (node (lf 1351843) (lf 3228021) (lf 1351843) (lf 1351843)) (node (lf 16577388723) (lf 109962840309806) (lf 16577388723) (lf 16577388723)) (node (lf 102762089264516544363790356) (lf 1099005866588143720) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 918828891648401546) (lf 8523833403) (lf 936853181466918972) (lf 918828891648401546)) (node (lf 15637749927) (lf 17046986878) (lf 15637749927) (lf 15637749927)) (node (lf 69823216705591) (lf 14228095060) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 9003074032256896827400) (lf 1007643) (lf 1007643))) (node (node (lf 114910844690577) (lf 3375377) (lf 114910844690577) (lf 114910844690577)) (node (lf 1062946280693907620) (lf 113259898847256) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 950357387439915022) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 792711603769704462) (lf 1892515) (lf 1892515)))) (node (node (node (lf 1335431) (lf 8389501035) (lf 882802294725836848) (lf 1335431)) (node (lf 2080612379) (lf 3375433) (lf 2080612379) (lf 2080612379)) (node (lf 92487031319406406334308386) (lf 7379508369780556333096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125265038) (lf 950363986791481392) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 110510650499205) (lf 68727597867093) (lf 1062940778772791334) (lf 110510650499205)) (node (lf 125906229469349) (lf 10939924496) (lf 125906229469349) (lf 125906229469349)) (node (lf 12148088985) (lf 12080611380) (lf 12148088985) (lf 12148088985)) (node (lf 778263) (lf 7674485120582419595272) (lf 778263) (lf 778263))) (node (node (lf 113809185431687) (lf 8523735103) (lf 1099008059235991612) (lf 113809185431687)) (node (lf 90068884478223274941366282) (lf 79173158928400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551833759) (lf 950340894362599432) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 87970325954572) (lf 6510321741) (lf 6510321741))) (node (node (lf 7748434236364146507923) (lf 3440925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34637770743847) (lf 918826688060915740) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 950357387842568212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 765699907515662356) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 2483200005) (lf 7449927759) (lf 1099008062188847212) (lf 2483200005)) (node (lf 1302559) (lf 3424597) (lf 1302559) (lf 1302559)) (node (lf 1482805) (lf 6862972516317008347180) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1071972721737187378) (lf 6510223437) (lf 6510223437))) (node (node (lf 9597722763) (lf 1117027414004498612) (lf 1062942977796046890) (lf 9597722763)) (node (lf 88859811120685952352403462) (lf 918828892922937388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576115755) (lf 113262180548666) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 7674584199774221926408) (lf 1630359) (lf 1630359))) (node (node (lf 44531361898509) (lf 1024121) (lf 44531361898509) (lf 44531361898509)) (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 950373879711924232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 8707628891700623392780) (lf 1843423) (lf 1843423))) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015240155303) (lf 837768490630152220) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 14161281084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2617319431) (lf 1144045712428351662) (lf 9002803831672416895012) (lf 2617319431)) (node (lf 8191210140627843104910) (lf 3514795) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16443154611) (lf 123156845821996) (lf 16443154611) (lf 16443154611)) (node (lf 123709085524113) (lf 1062965523287736382) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 42334217805837) (lf 17114783927) (lf 1062946276330930224) (lf 42334217805837)) (node (lf 26940786663433) (lf 102265521143866) (lf 26940786663433) (lf 26940786663433)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711885013) (lf 882780298319200264) (lf 16711885013) (lf 16711885013))) (node (node (lf 114908697059469) (lf 3178761) (lf 114908697059469) (lf 114908697059469)) (node (lf 59926672416781) (lf 7600977371862391160848) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893181639) (lf 116007872462860) (lf 13893181639) (lf 13893181639)) (node (lf 942181) (lf 1098955282677465100) (lf 942181) (lf 942181))) (node (node (lf 10268893331) (lf 3178801) (lf 10268893331) (lf 10268893331)) (node (lf 7010555477762724118670) (lf 16643981340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 950363985986175012) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500509225) (lf 1062930883168141332) (lf 66527500509225) (lf 66527500509225))))) (node (node (node (node (lf 155655) (lf 7181262891) (lf 936839992696242214) (lf 155655)) (node (lf 10805780631) (lf 3277117) (lf 10805780631) (lf 10805780631)) (node (lf 97318390276241) (lf 109961766567966) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644899552838074382) (lf 116009885728810) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 40134926082057) (lf 663601) (lf 6494019617145101828134) (lf 40134926082057)) (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (node (lf 12282290327) (lf 123156980039726) (lf 12282290327) (lf 12282290327)) (node (lf 134704470204565) (lf 5239505895649074839560) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 25840603766799) (lf 16846315707) (lf 936856480001851452) (lf 25840603766799)) (node (lf 128104984289445) (lf 954875284275494988) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672799) (lf 139653010145376) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 639588116927201292) (lf 2056413) (lf 2056413))) (node (node (lf 7674638256168252850316) (lf 3522833) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1062946280693858444) (lf 10201563160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107132035271) (lf 1004407180038225934) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 855761998687207438) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1597579) (lf 7315497005) (lf 107762877497404) (lf 1597579)) (node (lf 10671579275) (lf 3539273) (lf 10671579275) (lf 10671579275)) (node (lf 102816619602099) (lf 109962437656616) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 1044951123838697520) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 110512261177481) (lf 68727329169461) (lf 8560226090190170095654) (lf 110512261177481)) (node (lf 6641602578041397330052) (lf 10939990040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100067639099544) (lf 954862085371232308) (lf 100067639099544) (lf 100067639099544)) (node (lf 103367511432038938879508502) (lf 666607515668217864) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 96217938911371) (lf 140204578824383) (lf 8781713142954398154832) (lf 96217938911371)) (node (lf 96218878664843) (lf 92368640737296) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019321196298398) (lf 950350789967396872) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701))) (node (node (lf 46731190509587) (lf 3359007) (lf 46731190509587) (lf 46731190509587)) (node (lf 61027123585067) (lf 810742494416699420) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443753096) (lf 950367283447365652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 1062937482922655764) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 10000343173) (lf 69826438094895) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 3359063) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 29140480991253) (lf 810742499248603180) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 116012436029500) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 10403045515) (lf 1117027413064843444) (lf 8707718980185845383210) (lf 10403045515)) (node (lf 100617059360903) (lf 837765192699297838) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911276699) (lf 12483264570) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 7674593206973476683784) (lf 6510288981) (lf 6510288981))) (node (node (lf 26939175837705) (lf 3162371) (lf 26939175837705) (lf 26939175837705)) (node (lf 59926672416811) (lf 109960827043856) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377215173) (lf 1044957718224109576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297))) (node (node (lf 117110136283269) (lf 3309863) (lf 117110136283269) (lf 117110136283269)) (node (lf 131404458762415) (lf 1116991671687872540) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 122609506451536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 8707628896098669903892) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 9597689991) (lf 7449976881) (lf 855774093315112996) (lf 9597689991)) (node (lf 123705863954585) (lf 3228003) (lf 123705863954585) (lf 123705863954585)) (node (lf 16443154597) (lf 7822320301741961707564) (lf 16443154597) (lf 16443154597)) (node (lf 1008921229322158224) (lf 950373883738456132) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 81000834017453136196747268) (lf 8121131113) (lf 8707746005082144538672) (lf 81000834017453136196747268)) (node (lf 57727649128485) (lf 13691543628) (lf 57727649128485) (lf 57727649128485)) (node (lf 68723570860061) (lf 116561923440716) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272217) (lf 1071931485487333384) (lf 15101272217) (lf 15101272217))) (node (node (lf 97317584773263) (lf 3293449) (lf 97317584773263) (lf 97317584773263)) (node (lf 59927477723149) (lf 83571205439512) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165191) (lf 950373879980359692) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 8781587004781436207116) (lf 942187) (lf 942187))) (node (node (lf 10671546515) (lf 3162419) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959233624260750) (lf 109959484866588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 1071972720797663268) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 8781532965983954173972) (lf 128108608430249) (lf 128108608430249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15906726059) (lf 801734202898137130) (lf 77978150488493595035746308)) (node (lf 10268876937) (lf 3350935) (lf 10268876937) (lf 10268876937)) (node (lf 97318457376912) (lf 123155906297886) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858267791) (lf 1044951123436044330) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 79791760605869319544422404) (lf 16577896691) (lf 8560081975002093977638) (lf 79791760605869319544422404)) (node (lf 88255274414894044227608610) (lf 3375485) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 630578718649188360) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 81604190059559036492267526) (lf 8389566573) (lf 1044949469739221052) (lf 81604190059559036492267526)) (node (lf 11879653513) (lf 83572547584016) (lf 11879653513) (lf 11879653513)) (node (lf 105015911309487) (lf 7600977402648716738632) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 3293461) (lf 1543675923) (lf 1543675923)) (node (lf 26941189349391) (lf 10603446300) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 1071972719321268238) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 1071934784022216718) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1089541) (lf 130307497500845) (lf 130852622024764) (lf 1089541)) (node (lf 837756402512576650) (lf 3457357) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816619585683) (lf 123156577386536) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 1071979318672736304) (lf 5436465225) (lf 5436465225))) (node (node (lf 7379454313395251101828) (lf 112434676557187076642734132) (lf 7674638261661448142890) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 1597468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 136351657033880) (lf 113261912113206) (lf 136351657033880) (lf 136351657033880)) (node (lf 1777815) (lf 792721504474628104) (lf 1777815) (lf 1777815))) (node (node (lf 7600770206283894702214) (lf 1148555359906676926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 129204227498123) (lf 94567664025616) (lf 129204227498123) (lf 129204227498123)) (node (lf 565315) (lf 950357387037261832) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 8560027917512914272268) (lf 15101305045) (lf 15101305045))) (node (node (lf 46732801187861) (lf 3490079) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026049777679) (lf 918828887084204060) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1071972719723921428) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 738671706776043540) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 11074117765) (lf 140203773452495) (lf 7674611236765148987428) (lf 11074117765)) (node (lf 105014166282395) (lf 3391835) (lf 105014166282395) (lf 105014166282395)) (node (lf 64325524299813) (lf 7379535393577343860780) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085573325) (lf 129749620514876) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 13624500363) (lf 8523800631) (lf 9003074050948594499626) (lf 13624500363)) (node (lf 8486322024707362447522) (lf 12080930868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102816351084699) (lf 918836586887086138) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 792708305234821128) (lf 6510288969) (lf 6510288969))) (node (node (lf 10035389073414974177288) (lf 3227907) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538124898317) (lf 123154966773776) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172896167502018) (lf 950340894631034892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 8781442889593360089100) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7822230218758660702340) (lf 3195179) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403384971431) (lf 918836583665713180) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 134154579869812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 8707655917696434176020) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 10134610055) (lf 909393) (lf 1062939679261163556) (lf 10134610055)) (node (lf 123156108132504) (lf 3178861) (lf 123156108132504) (lf 123156108132504)) (node (lf 1499191) (lf 7822230230848925761582) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1098994320709419076) (lf 1745107) (lf 1745107))) (node (node (lf 112711552835723) (lf 16712130793) (lf 9003074054247129382960) (lf 112711552835723)) (node (lf 97318121824421) (lf 14228414548) (lf 97318121824421) (lf 97318121824421)) (node (lf 68723570745373) (lf 139651667968076) (lf 68723570745373) (lf 68723570745373)) (node (lf 761931) (lf 8560172030501967134728) (lf 761931) (lf 761931))) (node (node (lf 97316510998665) (lf 3244301) (lf 97316510998665) (lf 97316510998665)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 1098994316951322636) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 666610814203101198) (lf 1892581) (lf 1892581))) (node (node (lf 12282159239) (lf 3309875) (lf 12282159239) (lf 12282159239)) (node (lf 3288719405) (lf 1144026463994478620) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 950357389050527782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 8781713109969049321492) (lf 136904835670185) (lf 136904835670185))))) (node (node (node (node (lf 1335429) (lf 16846250155) (lf 1062942981286101034) (lf 1335429)) (node (lf 14563942553) (lf 3227973) (lf 14563942553) (lf 14563942553)) (node (lf 32439150206995) (lf 94569274638376) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405532684431) (lf 950357389721616432) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 110510650499207) (lf 16846315699) (lf 855775192826740774) (lf 110510650499207)) (node (lf 99517413531813) (lf 3383707) (lf 99517413531813) (lf 99517413531813)) (node (lf 16711606453) (lf 113261777895476) (lf 16711606453) (lf 16711606453)) (node (lf 974937) (lf 8781280757807751200776) (lf 974937) (lf 974937))) (node (node (lf 96216999387275) (lf 114852565098911132447113276) (lf 1062977062656868412) (lf 96216999387275)) (node (lf 8560081976655523119240) (lf 819734300642738192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551866543) (lf 927853681746493516) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056347) (lf 738678309214519308) (lf 2056347) (lf 2056347))) (node (node (lf 10403094675) (lf 3473689) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060967) (lf 783718697226534940) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013001) (lf 950349691261059092) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258149) (lf 8781587005880947834894) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 4630585349) (lf 130307833036972) (lf 1062963872007028816) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 3457359) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8929061901273753084066) (lf 7822320299542938452008) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465169) (lf 950367285460631602) (lf 5436465169) (lf 5436465169))) (node (node (lf 1138699) (lf 136905641205941) (lf 855777391849996330) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 13087522846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638710399019) (lf 12214829110) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 6125057697579801018376) (lf 1827015) (lf 1827015))) (node (node (lf 7600842271574514024582) (lf 1040509) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8633913991695816810658) (lf 98965710602256) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1613893) (lf 122604673794056) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 6494019602851450667020) (lf 794719) (lf 794719))) (node (node (lf 83418980840616371454885892) (lf 3227941) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524510375) (lf 900815587817930780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 116009886548010) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 8781388850795878055956) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 13221798021) (lf 1144045712696983758) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 105014032031887) (lf 3375457) (lf 105014032031887) (lf 105014032031887)) (node (lf 11363716799950764785684) (lf 109962706092076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085573265) (lf 134154579509308) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 15944059559941) (lf 16712130743) (lf 855780690384879664) (lf 15944059559941)) (node (lf 1384489) (lf 12215148598) (lf 1384489) (lf 1384489)) (node (lf 1126004372998078618) (lf 112163608428616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 8781442887394336833544) (lf 5973286937) (lf 5973286937))) (node (node (lf 10035389090457605734408) (lf 3318163) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941055082509) (lf 7527172381168909221904) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 950350790235832332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 936825693676208140) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2080579607) (lf 3326251) (lf 2080579607) (lf 2080579607)) (node (lf 105015105872015) (lf 13690830876) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 1004399484933111844) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 855765297222090772) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13356032135) (lf 7315726417) (lf 8707745998485074772004) (lf 13356032135)) (node (lf 303139) (lf 3285391) (lf 303139) (lf 303139)) (node (lf 11437512784544503578646) (lf 102266258800686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 1098994321514725456) (lf 1744981) (lf 1744981))) (node (node (lf 112711552835717) (lf 16712016089) (lf 1071954575231516722) (lf 112711552835717)) (node (lf 11879653543) (lf 16644333688) (lf 11879653543) (lf 11879653543)) (node (lf 11658900734476825231388) (lf 13825441870) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 680011) (lf 8781587002582412951560) (lf 680011) (lf 680011))) (node (node (lf 114910844559501) (lf 3162383) (lf 114910844559501) (lf 114910844559501)) (node (lf 130304007577765) (lf 819738703387082776) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 950350790370050062) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 738668408241160206) (lf 1876131) (lf 1876131))) (node (node (lf 10330573011789929414664) (lf 3424567) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 26941055115281) (lf 94568603549726) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695823) (lf 1004407181648838694) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 801730904363253796) (lf 9150634525732254580904) (lf 9150634525732254580904)))))) (node (node (node (node (node (lf 155653) (lf 7315742763) (lf 792724804620124198) (lf 155653)) (node (lf 88520954929301) (lf 3506491) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 100066161770526) (lf 97318524526761) (lf 97318524526761)) (node (lf 100948774286038799349235726) (lf 1098994318696153126) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 22541666230281) (lf 860241) (lf 8707908128071660404772) (lf 22541666230281)) (node (lf 1368227) (lf 3277173) (lf 1368227) (lf 1368227)) (node (lf 12819292327) (lf 112161863598126) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 1071986467847127148) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 918828891447050372) (lf 17114816755) (lf 1044939574134423612) (lf 918828891447050372)) (node (lf 128104447402121) (lf 17047249022) (lf 128104447402121) (lf 128104447402121)) (node (lf 34638576082975) (lf 139652204838996) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 720654015100207116) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6493974569610265067656) (lf 3408145) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8707655931444491223180) (lf 116558433779736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485861384) (lf 116008006680590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 7674638246268285353998) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1597575) (lf 8389501029) (lf 1062946279820984368) (lf 1597575)) (node (lf 3959660571) (lf 3408201) (lf 3959660571) (lf 3959660571)) (node (lf 92487031301390908245950482) (lf 7822230227550390878248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 1004407182319927344) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 110511187370117) (lf 68727597867061) (lf 1071947978161750054) (lf 110511187370117)) (node (lf 99517413499013) (lf 9664225296) (lf 99517413499013) (lf 99517413499013)) (node (lf 16711590057) (lf 139650057355316) (lf 16711590057) (lf 16711590057)) (node (lf 974919) (lf 6051198663690790535176) (lf 974919) (lf 974919))) (node (node (lf 96217938927759) (lf 115457101795695841518534718) (lf 8707800059272789360708) (lf 96217938927759)) (node (lf 90068884532266470469812234) (lf 6862900443329807499280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551768223) (lf 116009215262728) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321693) (lf 936836692819181580) (lf 6510321693) (lf 6510321693))) (node (node (lf 1220629) (lf 3473693) (lf 1220629) (lf 1220629)) (node (lf 25841409253391) (lf 954855485616750620) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 116008409333780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 801728704534691860) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 4630683653) (lf 8523735119) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 3473749) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538661834789) (lf 95669054717996) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 1098994319501459506) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 10403029131) (lf 1117027414004367540) (lf 1071950177185005610) (lf 10403029131)) (node (lf 100617059377319) (lf 918841537910636588) (lf 100617059377319) (lf 100617059377319)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 8560027915313891016712) (lf 2023575) (lf 2023575))) (node (node (lf 26939175854089) (lf 8389599329) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055131685) (lf 102264245534736) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 936823495659749384) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 8781415867995595816972) (lf 1827023) (lf 1827023))) (node (node (lf 99516071190661) (lf 3211559) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524477583) (lf 12080021532) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 10738196540) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 7674593213570546450452) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 2617368583) (lf 7449976937) (lf 801730897652367396) (lf 2617368583)) (node (lf 8191210140627843072142) (lf 3539297) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99517816152213) (lf 136350985551916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322191048) (lf 1071972722542493758) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 80999653353768227677749252) (lf 16577781943) (lf 1071953475719888944) (lf 80999653353768227677749252)) (node (lf 57727649128487) (lf 107214866972730) (lf 57727649128487) (lf 57727649128487)) (node (lf 68723570860085) (lf 13422788680) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368537) (lf 936823494652952584) (lf 14564368537) (lf 14564368537))) (node (node (lf 88520417992841) (lf 3211529) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538124849165) (lf 918813497142902800) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794375) (lf 950363984375562252) (lf 15503794375) (lf 15503794375)) (node (lf 827459) (lf 7674701295563557027852) (lf 827459) (lf 827459))) (node (node (lf 10671562903) (lf 3211569) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 1015836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 1044951123033391140) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 1098959680723976212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))))) (node (node (node (node (lf 155659) (lf 16040960235) (lf 1062940782262845478) (lf 155659)) (node (lf 10268893321) (lf 3309885) (lf 10268893321) (lf 10268893321)) (node (lf 797232803100295312) (lf 112160789856286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405666967755) (lf 950363986388828202) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 79790579942186610048679940) (lf 1990771) (lf 765703200144965670) (lf 79790579942186610048679940)) (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (node (lf 16577388711) (lf 136351119769646) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 5460866824533992112136) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 43432789811215) (lf 16846250171) (lf 1044942872669356092) (lf 43432789811215)) (node (lf 11342749833) (lf 112163273277516) (lf 11342749833) (lf 11342749833)) (node (lf 69823216607263) (lf 16644014200) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810587) (lf 7674485122781442850828) (lf 1810587) (lf 1810587))) (node (node (lf 7674638256168252850312) (lf 3178773) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 950367283044712462) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 936826793187835918) (lf 1990819) (lf 1990819)))) (node (node (node (lf 1335443) (lf 68726792233005) (lf 114359947362364) (lf 1335443)) (node (lf 12550660251) (lf 3375437) (lf 12550660251) (lf 12550660251)) (node (lf 100617462112403) (lf 112161460944936) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 1044957720908464176) (lf 5436465229) (lf 5436465229))) (node (node (lf 110512261243017) (lf 112434676557187077582389300) (lf 8781587019075087368230) (lf 110512261243017)) (node (lf 8412526040113757855906) (lf 13087473688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 136351657132200) (lf 102266795671606) (lf 136351657132200) (lf 136351657132200)) (node (lf 1777875) (lf 7231790284410349322248) (lf 1777875) (lf 1777875))) (node (node (lf 96217938911367) (lf 140204310388927) (lf 9003074071839315427408) (lf 96217938911367)) (node (lf 129204361732267) (lf 7600815242275805528080) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019321196232862) (lf 950352988990685192) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8389369933) (lf 6493992581253686394892) (lf 8389369933) (lf 8389369933))) (node (node (lf 29139004497941) (lf 3408159) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026049810447) (lf 819749693805658140) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 950373880517230612) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1098966279941685268) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 11074084997) (lf 110621361574202983892762670) (lf 6494019616045590200356) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 3424599) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64324987412517) (lf 6863008545114027376684) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 122609505796156) (lf 5436416017) (lf 5436416017))) (node (node (lf 11476787339) (lf 2023543) (lf 8707746001783609655338) (lf 11476787339)) (node (lf 127005875364007) (lf 11678277678) (lf 127005875364007) (lf 127005875364007)) (node (lf 138001528610995) (lf 139650460008506) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 8560036922513145774088) (lf 5973385289) (lf 5973385289))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538124898341) (lf 112159850332176) (lf 33538124898341) (lf 33538124898341)) (node (lf 125907571875973) (lf 1062965519663857672) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517712) (lf 7674638245168773726220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 810731505810817156) (lf 3326247) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 131403519221903) (lf 837769590141796380) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 127557510103144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 792714902304587796) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 10134560903) (lf 909417) (lf 882795691481989156) (lf 10134560903)) (node (lf 123705863954577) (lf 3309923) (lf 123705863954577) (lf 123705863954577)) (node (lf 16443154581) (lf 7822338316140471222316) (lf 16443154581) (lf 16443154581)) (node (lf 1008921229187940496) (lf 1044951125180874820) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 81000834017453136398098436) (lf 13872496543863466164312) (lf 8707800048277673082928) (lf 81000834017453136398098436)) (node (lf 57727112224777) (lf 13691805772) (lf 57727112224777) (lf 57727112224777)) (node (lf 33538661785629) (lf 123158993305676) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711885001) (lf 1098953083654209544) (lf 16711885001) (lf 16711885001))) (node (node (lf 114909770817679) (lf 3326217) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318390292645) (lf 86871619387416) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503777927) (lf 1044951121422778380) (lf 15503777927) (lf 15503777927)) (node (lf 876611) (lf 8707908114877520871436) (lf 876611) (lf 876611))) (node (node (lf 12282159251) (lf 3195187) (lf 12282159251) (lf 12282159251)) (node (lf 1450033) (lf 1008918473160097820) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 1098994318561935396) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 8707800032884510294036) (lf 136904835899593) (lf 136904835899593))))) (node (node (node (node (lf 1106053) (lf 16846282987) (lf 93469226270762) (lf 1106053)) (node (lf 14563877013) (lf 3547567) (lf 14563877013) (lf 14563877013)) (node (lf 97318323159184) (lf 136350046027806) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967695) (lf 1062965521945559082) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 79791760605869320014209030) (lf 16846332147) (lf 8707655927592038826022) (lf 79791760605869320014209030)) (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9076653868811560468630) (lf 102266661453876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 7674476113383164837896) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 81605370723237347941498886) (lf 8389566525) (lf 1062963868517138492) (lf 81605370723237347941498886)) (node (lf 15637815465) (lf 7822104113566684741648) (lf 15637815465) (lf 15637815465)) (node (lf 105015911309471) (lf 7822338331533634011208) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 6567707499954620760076) (lf 1728667) (lf 1728667))) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060971) (lf 900806791724777500) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906181) (lf 1071979316391034894) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 1098956382189092878) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 872488965) (lf 130307833233612) (lf 134151156957244) (lf 872488965)) (node (lf 33537050976269) (lf 3359055) (lf 33537050976269) (lf 33537050976269)) (node (lf 133603213631667) (lf 136350717116456) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1098994319367241776) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 7379454317793297612932) (lf 136905641320661) (lf 8707655929791062081578) (lf 7379454317793297612932)) (node (lf 1368103) (lf 112163272884252) (lf 1368103) (lf 1368103)) (node (lf 136351522816152) (lf 116560447045686) (lf 136351522816152) (lf 136351522816152)) (node (lf 1728711) (lf 87970057519112) (lf 1728711) (lf 1728711))) (node (node (lf 7600842263877932630150) (lf 1148553160883421374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816082649227) (lf 6862972500923845558288) (lf 102816082649227) (lf 102816082649227)) (node (lf 1614019) (lf 74772361216008) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 8707601870102859120652) (lf 15101305037) (lf 15101305037))) (node (node (lf 83417800140907063963435012) (lf 3522847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61027123585039) (lf 954857684640038940) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980235) (lf 1098994317488193556) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 7231862348601457147924) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 13221601413) (lf 140203773452463) (lf 8560054952304818077732) (lf 13221601413)) (node (lf 88521357582479) (lf 3473755) (lf 88521357582479) (lf 88521357582479)) (node (lf 64325524299797) (lf 7527109346167288709164) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858316945) (lf 129756532932668) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 7453250302387237781643) (lf 16712130803) (lf 801737494722134064) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 12080144436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 138001260109995) (lf 927843786141843514) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 7674638242969750470664) (lf 8120967257) (lf 8120967257))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 59927477723179) (lf 136349106503696) (lf 59927477723179) (lf 59927477723179)) (node (lf 7822338331541218279556) (lf 87970326142988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 9002803818478277361676) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 954862087049461892) (lf 3244331) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015105904783) (lf 954865381221548060) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323595) (lf 950350791846445092) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 8781442893991406600212) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11208351879) (lf 909361) (lf 1071946878650122276) (lf 11208351879)) (node (lf 123156108132496) (lf 3244397) (lf 123156108132496) (lf 123156108132496)) (node (lf 34638307680295) (lf 9150395804158429397038) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 1044949469739245648) (lf 1728707) (lf 1728707))) (node (node (lf 95117487743109) (lf 136905641238745) (lf 855781789896507442) (lf 95117487743109)) (node (lf 11342766245) (lf 14228676692) (lf 11342766245) (lf 11342766245)) (node (lf 11658617006051033448476) (lf 116562057658446) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1007709) (lf 9002893888271801679880) (lf 1007709) (lf 1007709))) (node (node (lf 114908697043081) (lf 3260685) (lf 114908697043081) (lf 114908697043081)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 950340894765252622) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 792721504877281294) (lf 1925349) (lf 1925349))) (node (node (lf 6715326495144419672198) (lf 3424565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 26941189333009) (lf 116556554731548) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132620) (lf 116009617293350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 747687708834709540) (lf 1117020816129425608) (lf 1117020816129425608))))) (node (node (node (node (lf 1597573) (lf 15772246187) (lf 1098971778305130538) (lf 1597573)) (node (lf 14563877001) (lf 3260741) (lf 14563877001) (lf 14563877001)) (node (lf 63225878454323) (lf 7822194198753371848744) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092566125297862) (lf 96762593771568) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 92919001325703) (lf 9224480056519836713138) (lf 882796790993616934) (lf 92919001325703)) (node (lf 95119098552453) (lf 3539327) (lf 95119098552453) (lf 95119098552453)) (node (lf 12282306713) (lf 116560312827956) (lf 12282306713) (lf 12282306713)) (node (lf 729111) (lf 720654014831771656) (lf 729111) (lf 729111))) (node (node (lf 113809185431691) (lf 2089087) (lf 1071984262045827132) (lf 113809185431691)) (node (lf 1400875) (lf 837748699420655632) (lf 1400875) (lf 1400875)) (node (lf 140200551866527) (lf 1144027563506499662) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 747685508469276684) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 12013707411) (lf 3522841) (lf 12013707411) (lf 12013707411)) (node (lf 34637904994319) (lf 810740295393411100) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035209) (lf 950350790772703252) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 9002947934765865107470) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 1409392645) (lf 1067481769849749676) (lf 1098992669026058320) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 3539279) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8929043885775664726162) (lf 900812292772921384) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 950373882530496562) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 1006739467) (lf 136905641074869) (lf 882798990016872490) (lf 1006739467)) (node (lf 88859811120685952419553314) (lf 783718698635870248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064487979) (lf 139650191573046) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 6272631650169745866760) (lf 2023647) (lf 2023647))) (node (node (lf 1187857) (lf 8523849825) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 9150395787665754980368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 950363984107126792) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 765688906493804556) (lf 778319) (lf 778319))) (node (node (lf 83418980840616371656237060) (lf 3260709) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015240155307) (lf 918829986595848220) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928551710789) (lf 116010289201200) (lf 59928551710789) (lf 59928551710789)) (node (lf 9003074085041038983332) (lf 9002749779680795328532) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 7231862348606289805445) (lf 1144045712696983726) (lf 7674638258362913259556) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 3408225) (lf 105014031999119) (lf 105014031999119)) (node (lf 11363716799950764670996) (lf 112161729380396) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 123709085556937) (lf 950367286265937982) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 24740957921293) (lf 17114783987) (lf 882802288551755824) (lf 24740957921293)) (node (lf 26940786663461) (lf 13087719478) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126004372998013082) (lf 113263120072776) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901657) (lf 801715504489578504) (lf 8120901657) (lf 8120901657))) (node (node (lf 79724190736521) (lf 3350935) (lf 79724190736521) (lf 79724190736521)) (node (lf 59926672416805) (lf 7600959357463881646096) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 950352989259120652) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1044912086343712780) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3691192343) (lf 3359023) (lf 3691192343) (lf 3691192343)) (node (lf 131404458746023) (lf 13825064988) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 950357388916310052) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121032777) (lf 882786895388966932) (lf 8121032777) (lf 8121032777)))) (node (node (node (lf 7305658333200028598407) (lf 7315726385) (lf 8781532974780047196196) (lf 7305658333200028598407)) (node (lf 319523) (lf 3342703) (lf 319523) (lf 319523)) (node (lf 12819292339) (lf 7379535394676855488558) (lf 12819292339) (lf 12819292339)) (node (lf 64327672045589) (lf 1062977069569114216) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 774698310208405636) (lf 1121531563521933528) (lf 1098976173398392882) (lf 774698310208405636)) (node (lf 97318121824393) (lf 16644595832) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564735) (lf 139651802185806) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 9002947931467330224136) (lf 679963) (lf 679963))) (node (node (lf 97317584773257) (lf 3211535) (lf 97317584773257) (lf 97317584773257)) (node (lf 130304007577741) (lf 102264782405656) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 950352989393338382) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 747675607495917582) (lf 1925351) (lf 1925351))) (node (node (lf 1261056275853262868) (lf 3506487) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3288703017) (lf 7527046288075924013086) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139599) (lf 950367284655325222) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117020816129196200) (lf 90170691387428) (lf 1117020816129196200) (lf 1117020816129196200)))))) (node (node (node (node (node (lf 548869) (lf 7449960491) (lf 801732003874881574) (lf 548869)) (node (lf 10268893333) (lf 3178813) (lf 10268893333) (lf 10268893333)) (node (lf 97318524526737) (lf 102265185058846) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465358) (lf 950356289807319082) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 40133852274697) (lf 860209) (lf 9003074047650059616292) (lf 40133852274697)) (node (lf 1400995) (lf 3309941) (lf 1400995) (lf 1400995)) (node (lf 12819292311) (lf 113261375242286) (lf 12819292311) (lf 12819292311)) (node (lf 119311307415701) (lf 1099008065611399276) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 918828891648401540) (lf 17114816747) (lf 1062953972912341052) (lf 918828891648401540)) (node (lf 11879653541) (lf 1144024269602144328) (lf 11879653541) (lf 11879653541)) (node (lf 69823216705567) (lf 136354475212896) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 6272532573176966791180) (lf 1810643) (lf 1810643))) (node (node (lf 7674566190327676371080) (lf 3440913) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1062946280693907596) (lf 123155503644696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912455614661) (lf 122605076447246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 8707655914397899292686) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1204363) (lf 8389501005) (lf 97867272781874) (lf 1204363)) (node (lf 3959676955) (lf 3424585) (lf 3959676955) (lf 3959676955)) (node (lf 92487031319405306755432466) (lf 810740300225347624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 950367285326413872) (lf 1712209) (lf 1712209))) (node (node (lf 92919001391241) (lf 66528305913909) (lf 1098969576328626214) (lf 92919001391241)) (node (lf 125906229502117) (lf 13087408144) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711590041) (lf 900818889842688052) (lf 16711590041) (lf 16711590041)) (node (lf 581655) (lf 6493920521460625080328) (lf 581655) (lf 581655))) (node (node (lf 113810124972175) (lf 140204578889967) (lf 8781713136357328388164) (lf 113810124972175)) (node (lf 90068884532267569981440010) (lf 86871082516496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 860289795624386718) (lf 950349690455752712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820749) (lf 1044923083876270092) (lf 6241820749) (lf 6241820749))) (node (node (lf 29138736029715) (lf 3490077) (lf 29138736029715) (lf 29138736029715)) (node (lf 61026049810471) (lf 92367298560028) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 81370236289044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 87970862825492) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 4630814725) (lf 8523735087) (lf 747687702123823140) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 3490133) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33538661834773) (lf 98967589650476) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 116011227922492) (lf 5436448785) (lf 5436448785))) (node (node (lf 11476770955) (lf 9150688575524852891828) (lf 1098971775351881770) (lf 11476770955)) (node (lf 96218610196615) (lf 107213927448620) (lf 96218610196615) (lf 96218610196615)) (node (lf 94905178124558541550600218) (lf 123157785346106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 6494001586253917896712) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 44531361898505) (lf 1024097) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538393350187) (lf 837748703850086416) (lf 33538393350187) (lf 33538393350187)) (node (lf 125907840344261) (lf 1004417075240370184) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 792710504258076684) (lf 2089183) (lf 2089183))) (node (node (lf 117108257235077) (lf 3227943) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403519221927) (lf 918833285130780700) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132458639373) (lf 116011631378500) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040927463) (lf 6494019607249497178132) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 2617434119) (lf 909421) (lf 7010564478907416199204) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 3162467) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 134702322573477) (lf 11543740460) (lf 134702322573477) (lf 134702322573477)) (node (lf 941365585509941392) (lf 1071979319612260414) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 81000833945388945089052676) (lf 9372063017957968363702) (lf 1098975073886765104) (lf 81000833945388945089052676)) (node (lf 57727112241161) (lf 13423108168) (lf 57727112241161) (lf 57727112241161)) (node (lf 33539064438813) (lf 139651399532616) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272265) (lf 1044909887320457224) (lf 15101272265) (lf 15101272265))) (node (node (lf 97316511015049) (lf 3227913) (lf 97316511015049) (lf 97316511015049)) (node (lf 59927477723173) (lf 1116971880747565072) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512007) (lf 1004407179904008204) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 8707745985290935238668) (lf 876647) (lf 876647))) (node (node (lf 10268893319) (lf 3244337) (lf 10268893319) (lf 10268893319)) (node (lf 8781442908838841073806) (lf 17046683676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 1044957720103157796) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 7674728321559367811092) (lf 136904835915977) (lf 136904835915977))))) (node (node (node (node (lf 548875) (lf 16846266603) (lf 1098969579281874982) (lf 548875)) (node (lf 88520954912905) (lf 3162431) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318457409704) (lf 113260301500446) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858300559) (lf 950367284923760682) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 79791760533807327459983364) (lf 8255348851) (lf 6567833615037838524454) (lf 79791760533807327459983364)) (node (lf 55528088969221) (lf 3187075) (lf 55528088969221) (lf 55528088969221)) (node (lf 105015642841255) (lf 11677958190) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 720652915320127496) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 43433863553039) (lf 1144052310303654074) (lf 1062957271447273532) (lf 43433863553039)) (node (lf 15637749925) (lf 1144026468625399884) (lf 15637749925) (lf 15637749925)) (node (lf 11732696719070832541742) (lf 139654620758136) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 2056415) (lf 8781289767206029213708) (lf 2056415) (lf 2056415))) (node (node (lf 7674638256168252833928) (lf 3227925) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941189349415) (lf 7822320290746845429784) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 1044951121556996110) (lf 128106595147913) (lf 128106595147913)) (node (lf 1597603) (lf 1044913185855340558) (lf 1597603) (lf 1597603)))) (node (node (node (lf 1597587) (lf 110016824868412175078228012) (lf 127554087092284) (lf 1597587)) (node (lf 12550627475) (lf 3391821) (lf 12550627475) (lf 12550627475)) (node (lf 102816485367955) (lf 113260972589096) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 1062965522348212272) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 6198790635083801870468) (lf 112434528969722038816768052) (lf 792726996932493354) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 918841536568459288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 136351657132184) (lf 109963377180726) (lf 136351657132184) (lf 136351657132184)) (node (lf 1777863) (lf 7674512142180183867400) (lf 1777863) (lf 1777863))) (node (node (lf 113811198828687) (lf 1148555360443678942) (lf 113811198828687) (lf 113811198828687)) (node (lf 102815948431499) (lf 7822176171160722800656) (lf 102815948431499) (lf 102815948431499)) (node (lf 1144019320927797406) (lf 950356287525617672) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6241755165) (lf 738667308729532428) (lf 6241755165) (lf 6241755165))) (node (node (lf 46731190542357) (lf 3440927) (lf 46731190542357) (lf 46731190542357)) (node (lf 34637770711055) (lf 837764092583575580) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 1044951121959649300) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 6493992585651732906004) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13221568645) (lf 140203773485263) (lf 765702100633337892) (lf 13221568645)) (node (lf 88521357615255) (lf 3473751) (lf 88521357615255) (lf 88521357615255)) (node (lf 64324987412501) (lf 100067101294636) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223377) (lf 127557509644348) (lf 6510223377) (lf 6510223377))) (node (node (lf 13624270987) (lf 8121147447) (lf 8781532978078582079530) (lf 13624270987)) (node (lf 127005338427527) (lf 11677491246) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015911211163) (lf 7822320309438543102010) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 765686707470549000) (lf 8120901717) (lf 8120901717))) (node (node (lf 44533509398541) (lf 3195139) (lf 44533509398541) (lf 44533509398541)) (node (lf 24741897609229) (lf 113259361976336) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 1071972718918615048) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961569) (lf 8560081960708442816524) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 954846693886673028) (lf 3424553) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015105904807) (lf 12214255644) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827885064449117683724) (lf 129756533358700) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 7231916391796985692180) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 11208302727) (lf 7449944145) (lf 936838887815741476) (lf 11208302727)) (node (lf 123705863905425) (lf 3211625) (lf 123705863905425) (lf 123705863905425)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1062965523690389572) (lf 1728595) (lf 1728595))) (node (node (lf 95117487743115) (lf 136905775554793) (lf 8707908134668730171440) (lf 95117487743115)) (node (lf 57727649128457) (lf 13825761358) (lf 57727649128457) (lf 57727649128457)) (node (lf 68723570810925) (lf 136353133035596) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564270233) (lf 7674701293364533772296) (lf 14564270233) (lf 14564270233))) (node (node (lf 114910844559503) (lf 3178765) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390292621) (lf 92369177608216) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 1062965519932293132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942147) (lf 9003074034455920082956) (lf 942147) (lf 942147))) (node (node (lf 10671546503) (lf 3227955) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 1117004865827602460) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132676) (lf 950352991003951142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 9002947938064399990804) (lf 136904835899561) (lf 136904835899561))))) (node (node (node (node (lf 1138821) (lf 16040943819) (lf 882798996190953514) (lf 1138821)) (node (lf 10805780617) (lf 3178821) (lf 10805780617) (lf 10805780617)) (node (lf 1466419) (lf 10604216350) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1071972721200316458) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 79791760605869320014209028) (lf 16443662515) (lf 801731997163995174) (lf 79791760605869320014209028)) (node (lf 88255274414891845003001860) (lf 3416479) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12282405033) (lf 109963242962996) (lf 12282405033) (lf 12282405033)) (node (lf 729171) (lf 8559919828922833928200) (lf 729171) (lf 729171))) (node (node (lf 81605370723245044522893318) (lf 8389500989) (lf 1071971067906097212) (lf 81605370723245044522893318)) (node (lf 128104984289417) (lf 756683904920027152) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551866551) (lf 1117002667073142856) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 666609714691473420) (lf 2056395) (lf 2056395))) (node (node (lf 3422724115) (lf 3408153) (lf 3422724115) (lf 3422724115)) (node (lf 34637904994343) (lf 918821190502694940) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595131529) (lf 1098994317085540366) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 8707745986390446866446) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1409359877) (lf 130307833233580) (lf 1062957274937262148) (lf 1409359877)) (node (lf 51129237020685) (lf 3408207) (lf 51129237020685) (lf 51129237020685)) (node (lf 133603213598867) (lf 11275305000) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223439) (lf 116010422599730) (lf 6510223439) (lf 6510223439))) (node (node (lf 7379454317793767399558) (lf 136905641320629) (lf 801734196187250730) (lf 7379454317793767399558)) (node (lf 30239724216359) (lf 8322048028) (lf 30239724216359) (lf 30239724216359)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 936836692550746120) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174410) (lf 9408965512754617893054) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 129205167055019) (lf 95667175669776) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630403) (lf 116007604027400) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 9002749775282748817420) (lf 14832804045) (lf 14832804045))) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 1144008871808172060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 116009483894820) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 7674584206371291693076) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 11074183301) (lf 131407143362735) (lf 8707628904894762926116) (lf 11074183301)) (node (lf 105014166282391) (lf 3539291) (lf 105014166282391) (lf 105014166282391)) (node (lf 64324987297813) (lf 7822257251347178405932) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 129757338239036) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 1155085) (lf 17114800375) (lf 7674647272159237783600) (lf 1155085)) (node (lf 8486322021408760414342) (lf 13087703092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 855786745484361882) (lf 954865383906115642) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 8560081958509419560968) (lf 6510288921) (lf 6510288921))) (node (node (lf 10035389090457605750796) (lf 3285391) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 59926403964941) (lf 9664692240) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412634141899923931268) (lf 116009215295500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 855760899175579660) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 954862087250813060) (lf 3260715) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 131404458746027) (lf 102262903357468) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724082829) (lf 950352990869733412) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 801722101559345172) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13355835527) (lf 7449747505) (lf 1098968476816998436) (lf 13355835527)) (node (lf 1008894837821472912) (lf 3309933) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11437260579116744491030) (lf 810743598760230958) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990867) (lf 1044951125986181200) (lf 1990867) (lf 1990867))) (node (node (lf 112709673787525) (lf 16712114409) (lf 1044932977064640562) (lf 112709673787525)) (node (lf 92919941079177) (lf 15033720928) (lf 92919941079177) (lf 92919941079177)) (node (lf 11658900734477227950124) (lf 123159127523406) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 761883) (lf 8560226073697495678984) (lf 761883) (lf 761883))) (node (node (lf 97317584773261) (lf 3293453) (lf 97317584773261) (lf 97317584773261)) (node (lf 130303739125901) (lf 98966247473176) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 116009215311886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 87970460172302) (lf 1990885) (lf 1990885))) (node (node (lf 1253401) (lf 3506485) (lf 1253401) (lf 1253401)) (node (lf 3288719401) (lf 123153624596508) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 122606687060006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129425576) (lf 765702107344224292) (lf 1117020816129425576) (lf 1117020816129425576))))) (node (node (node (node (lf 1138823) (lf 9224444023324234301610) (lf 801737501433020464) (lf 1138823)) (node (lf 7969714099905612644488) (lf 3293509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 63225878470707) (lf 95668786282536) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191291231262545068174) (lf 116010288382000) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 110511187370119) (lf 2007157) (lf 936839987327369254) (lf 110511187370119)) (node (lf 125905692598437) (lf 89619861569552) (lf 125905692598437) (lf 125905692598437)) (node (lf 16711606441) (lf 123157382692916) (lf 16711606441) (lf 16711606441)) (node (lf 680007) (lf 6493893499862860808200) (lf 680007) (lf 680007))) (node (node (lf 87420906365063) (lf 8523833463) (lf 1099005860212703292) (lf 87420906365063)) (node (lf 90067113590792198824411146) (lf 9663905808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015642808479) (lf 950336496316022792) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810525) (lf 765699906978791436) (lf 1810525) (lf 1810525))) (node (node (lf 12013723795) (lf 3375389) (lf 12013723795) (lf 12013723795)) (node (lf 61027123601455) (lf 837761893560287260) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906121) (lf 950352989795991572) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 738678309751390228) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 2483134469) (lf 130307430383788) (lf 1062977066146562152) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 3375445) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8929061900174174208146) (lf 1116985074887098408) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 1044951123972915250) (lf 5436448841) (lf 5436448841))) (node (node (lf 2885787659) (lf 134705544077493) (lf 936842186350624810) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 13087604776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064422427) (lf 109963645616186) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826967) (lf 6493992579054663139336) (lf 1826967) (lf 1826967))) (node (node (lf 9346855575561) (lf 1040505) (lf 9346855575561) (lf 9346855575561)) (node (lf 8633913990596238000266) (lf 6863008529720864587792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681079912863791333380) (lf 950367282642059272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 7010528436916257636364) (lf 1040479) (lf 1040479))) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524510351) (lf 954858784151683100) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 116010423418930) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 6494001592850987663380) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1105927) (lf 1076488969238724782) (lf 8560081973902582349860) (lf 1105927)) (node (lf 8191075032088930599054) (lf 3440993) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12148170917) (lf 113261241024556) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 950373883335802942) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 42333143965709) (lf 16577880247) (lf 936845484885508144) (lf 42333143965709)) (node (lf 22542605918217) (lf 12483584058) (lf 22542605918217) (lf 22542605918217)) (node (lf 1126002723126591642) (lf 116561655005256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272277) (lf 7674647250169005228040) (lf 15101272277) (lf 15101272277))) (node (node (lf 88520417992845) (lf 3547567) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538393350157) (lf 7822320286348798918672) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302198343) (lf 950356287794053132) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 1062926485121630220) (lf 843877) (lf 843877))) (node (node (lf 3691241495) (lf 3457327) (lf 3691241495) (lf 3691241495)) (node (lf 131403384938639) (lf 14227767324) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 116009483075620) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032745) (lf 936830091722719252) (lf 8121032745) (lf 8121032745)))) (node (node (node (lf 1122313) (lf 893009) (lf 8560226089090658467876) (lf 1122313)) (node (lf 352291) (lf 3482023) (lf 352291) (lf 352291)) (node (lf 12282388647) (lf 7822257252446690033710) (lf 12282388647) (lf 12282388647)) (node (lf 64327135043605) (lf 1062977070374420584) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 918813498284261508) (lf 2056315) (lf 8560145031993947045938) (lf 918813498284261508)) (node (lf 128104984289447) (lf 1335420) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148527) (lf 123159530176596) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 8707908112678497615880) (lf 1007691) (lf 1007691))) (node (node (lf 114909770817673) (lf 3244303) (lf 114909770817673) (lf 114909770817673)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 950356287928270862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 6494019603950962294798) (lf 1990887) (lf 1990887))) (node (node (lf 10330573011789929414664) (lf 3359035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3288702993) (lf 95668115193886) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 1044951123167608870) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117020815994978472) (lf 882795697656070180) (lf 1117020815994978472) (lf 1117020815994978472)))))))
set_option maxRecDepth 524288 in
private def p41910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c25d8eef08fa10ec21c8897033a3bf422a8eaea4134784768919d129a29e625e8ee492bb257453c51e5951e270a8cec27d1d960bd413f8ed108860a0c8ff87b506ea0ab24a6c44305523b5414191dd129a0d0c15682ab0f6a014c77c83631d29253622191dd240e3bc41548ed5050647fc3da82ad05620dfc1ba8019003a00cc02b8ee51d2a3b4475780bf08aa111c77e8edf112e10f423991e508fe46a476589d113a625344a889c5233a230c17288f71ded480677c82a924023b52903c28300b61eec15852058f3a14cc02085c90a8622ac41752039df2110c1548ed505060ab4900c7af23bd47fe15491fd9df2220476a51fb857e019475151f98b7620d28fbc955138d2b0e14182b30f763bc43da8ef905523b5474a85f30b922b0a8fac813106d47ce1a182a91daa0a0c00b80c705663a543da83631df147c61088eb6a3df14dc03b861b0fa215ba8f6c805064147ae4438ef6a3d320d48f3c80f10221c728d4c343055246a476a51e59da23b548c48391091e3bba8f0c3751df20aa48f08ed4a3c7270c54789e2a3c30c3c8efc87d1ded47761878ef70552221c76a51a9a3520c8474a880506fe3be28d4c0bf06920c7a8cec533057a1d7c3df87c523521e4477d85c9101a3be2154d19d0551476e4e291d99522274a8d9c2f305060eec8eb82af0ee61dd48d951d7802a005c16a877d067947560cb8420a3470e8c8d18ed092af255c4f851a3871a0ec41d791a2a3a708d405f835309ea0c7c8e58a06a3a314d402d87bb0aad473e29a805b0f7615628e6c6e30d25256e4ad8992a3972a3c4e851c9902620e28e3c9c5238b2a444f651c38502002c02f842508e60b5a8dec1771d6d46ce16a85f9803e0cf22f9c5f90e1217ca8cec28306f60de41b68ef91dca3a5476891b3233a3bc43dd91bd060e0ac28e0c0210ace074c37785a8a37f096413851bda33a3bc43dd837b1df23b941bc8e9506da3b448d988050686110c2348eaf2372117c76f51bb94b225da8dcc03d046a14d405f827f097a065c19289d1129a25bc4c680eb037616ec33d855aa33b0de474a836d1da202fc1bd8ef9100a09fc77283430f3e1724020919d23723b7c25e832513a225344b78a7301d620bc11a89191d5e11bc77e51b9808214cc23284671d5e3bf411a867f01d6150c8dbc973236b2a2450d519d86f23a54020837b1df217243cf85331dca0db476891b3017e201413f834305060c1c15887770f723bf448c882f14e629d44a6895513a2286c1928543096e12f433f8edf233a3aba8d9c0bf100a09fc1a18283003200cc02d82a500ae3bc475785330f3e172411a80eb12de25cc4a6895513a2286c1928543096e12f433f8edf1dfa2a0644b843e85530c1c14191b11de22a0400b803300a6015c74a8eaf05520ab4221845f08d63b7c77e8ee50502065c448867f046a06ec4c6894d13d6109c25b84bd09723b4477783bd06710aa602b8eaf00a63a540198019002e14cc14187750eee1e4c3d787b50f720aa477b8ef91dfa172433f8543142e286c4a689551386299c4b991b31da202fc1ab80eb046a3b928d9c33d071a0f041df83bb1df63a8c76588030f82019413e877105862244239843d1dbd2a0618391b11de20a0c15582af088611a422f846b0eea1e4c3da8eaf1dbe3bf47728ef9032e19fc1408891123222c4540894d13d6109c25b84bd09723b4477783bd067546c6141805b0f760aba8d7ca89137546b63d08043053146ae40e80d3067d46760ce843e95872b0c8ce82b2a35325bc50b80eb0366150a8d3c8711df546964aa8a6b0ee1468e7518efb234303348cfc819067946763da919b90fa3be241fc7330dbe1d5a41dc83b0eea20fa8ccc27f00ca0e9415f51979306465654d89aa9dff1f1c3fa41398d5626bc5468a4c826f04dc00f81389a273b0c77284511d5d2d765ae864d0c7e46525aecd13232a18b45ae4d138c8e18ec6894ef39de63bfc2e48e96a32b2d8c3198b5aa327018c3e182be9deb14cc02385430a7e3bd42bb867f1d5d3bd677e85771de946463d588c0a31f03344098340a31b1d0c3a9892f0e2e1872621c347097a310a8c5c6a703fd28a653f8a28a3133b2c76a838f1da1461e3a186e70cc61d5a3ffc7ff0ee61ff28c2c7430ce61b7c3634ec585ca0b7476251838e861ba43ac51818e86194c2d8861ea2b31d148ac517f818e0dbc07e517d87a6359a8bdc5950b121b1a6b3c81910bd35966b28d670d8d45e68b8885aa2ef137c485c90d12161e422d5c22b006116962d586af0b4945d629a868b0f6e156a8b9c79711d61f928b8c817102a1c728b7ca97148145b611580d4a2d71cac341823b22d3290c8b3ca8d134545964d08a9714b9458e2d785cca2c31d1c36389290e39457e37387430cae455c3848754a2bb1d142b185b10ca2187a8adc7430cae45662b18622a2af158c3a186570c3d45564848932a2a71d0c32e87350ea945463a388e3121224dc1ec84dca29f242444d843e90c720641a0486190c61df4430514d93562a6c4ca514b91c614b226cc22509c6131226bc4d90e36135a8a4c1eb0452099a8a3c3df05b145163d587f4a28708b41305141883211ea89fc86f10d2446a89ec1df048d44ee77d8ef910d63b5289cc0c501921c7289bc7890eea015c159513584fe0eac25d8320a267067421e513184f60a52897c05101fd) (q (ReplayFast.packedGroup 6 0x2a4454489e51412100c27a84f7027a08d474a882301fa0ddc77c478384f60d1418f458983263b0c0ce8eaf033e009c76a828908761ddc3bf889b1132225c77e84570b123be43c1831b1841162640088050b1225461a08ed08f07064c76184571002350c6a3878306823b444038efb10be186c36388fb0fea45ec3708ef10cfe31ca3c1c1931d86010c13d8761052e26ec54489731002351c2ca8ed1100e0d1477d831f07c23bbc2818931194916560c98ec300860cfc1bb83431d2a3b9411a91f901d5162640288031da20f6477d449383263b0c13d847308fe3b2c16e82bc840f02fc0c98ec31dde09ec103831f09763b92103c9b703263b0c01f8eef04f6350c6a389d512aa27bc2498ecb040e0a6414887630f261e943cd87a705b63bf477b8ef111ee1ffc3fb8ee50b1216543bf87830f9212ec36388df1dbe11d421148df88c612040cf843c840f124c76589d312a227145398a17136e064c761803f1dde350c6a3844324963be440287a122620b6c1708ef711be3bf42268457240a3b7c7578ef10a6a1eb402c88e511e6244c41785bb0aae45ec2408207095523963d684ad096a1204241821522f61b1c3e587fa91bf3b2c0c98ec3136e00fc3d0913105c23bdc16d844311ee1eac25684b503d2495476f84950896239446f8eaf24ba231c3458ef0a4ab1eac92a524b8886064c761827b24963bf43d8925722621d7c3cd82bd1dee11d492a8edea4af1ec422181931d86350c6a382db05c23bdc47b8ee51a261fdc3ff84450efe1e0c3e587c91dbe44cc4638481249b1b84363524b83263b0c2298ee4892726dc0c98ec3007e350c6a3828524963bdc3e6924d1dbe124c221925722620b6c92c8ef124ba3be492f8efd08ae3abc23f82d7226601e403d88990d8e23ec256525f8f52495292ec53303263b0c4db803f22620b6c5398a17100a1724902853f1dfa15c43d587f8a4b71a2c0ea52598f5a110c3e6828503263b0c6a18d4724b23bf422b8eaf08fe0b5c8998079113245ec3fc52598f5a110c92a52578886064c76187930f4a3bf492ac89724a723dc46144938f9a0a140c98ec304f6350c6a3829905221e4c3d287a705b63bf477887f70ff223bc8bd849300f20b5a926d24b1dee1f344db81931d8600fc13d924d05320a443c987a505b63bf4928c8f70fed49369258ef70f9a285c0c98ec30886112c2268eaf1dfa23dc18187ab0ff615c49268ef1249f1a2c465524d83263b0c01f85330f4e150433d88caa49726dc0c98ec3007e09ec3cd92450531492603d82d6a48f1f5c363524588860a140c98ec31dca344c22284531dbe3bf423f88972265490e191800f0ee149064068836a47f08c41178030a47b09fc25d91d2a47709fc4e189d1057e00241914971952225c291cc9191df948de77c8919105d48d68d38ef6a3bb27548fb9198832747740c95233900e3bea4a5c94b002548c648a84f6a45f05042014ad99d2a3be429a8ef10be6172456c522d845e136a915c9c3151e278c201494f929e004a914c8971df9489e3da8836a44b096475b522383ee12ba910c25d0261487e13e838d057a0afc23a80651dde0f547514a6990361c724a6ca8914e9223e33d867f1de2176629a85c78bd6156a20ec5330f4619fc2a142a98bce176438e419385523b5414181930686107415780531d2a0d7c772441d83260aa476a87b51df20d8477241939dca29a477e894d0066014c74a805b1de2015c75789150325065654789ea832708d420e8d451a8213ec33f87a30a6628244aa898f14362a0c0dd81bd0a82150c4588193032a1b6c2e385bf111e1c1452b899d8402257e4af899c929b0aa476a894d243b220477c51a9916206ec561c95b150d25365618eaf1dca29a477e841d05061ed415782b106ea117c768894d1dbe09fc25e8891032e109c8d4921b93de2a244ea5211916216ec90851f3a3e627aa561c28308d22b0c158521987ba3bba90bd1f10969485610884aa983b307441d87370d29484e1ed8ea2a42319ec33f855b1de1483e03b86c6a41b14d42ad520b80f61b1a904c7c70ff1480e3e387f6a40328748ffca7b150947ce5478a06a3c316ec07f4a6994d23b9289bc07505a92f1e16882d3003e1df41a04a6994d246741b987b906ea0a0c89b8e951df2107402d82a500ae3bc42f98eaf0b9208d45e3519d8f720a0c8ce4a698f720a0c534919d88d60ab289bc46b056129a68ff8ed10f720a0c7728a69096e12f476f8467150200641584a6988d629a24a6ced105523b548c48393129a01d47514a6986fe3a547728ed104fe1ee420e82830562005402b8eaf23a6253676882a91daa0a0c1c69189072a0b543e98efa883b0a0c221919d129a12dc20e8a6915860ac400c91371dfa47fc54083751dbe29e47685137888610741418ac30562015c75784551dc92b0e3da920094d310742218283055a1ed4901441da3c246744a684b708860a0c20e87b90566006402b8a811d5e3b7c2238ee4883b0c3c77b91e1233a25341418efd083a3b7c772920b08aa3b445618eae883b0c3c77b879705ea3b2c3e191e105b646744a6844305520a0c20e8419089e3abc02b82b30f6a1eec77c8ef10a662b0c7689189100a0af43b889c5152229a2561c443226e015c8ce894d096e0a0c19f80c723e62b0a8f0d19d129a0a0c8f08ed124123b7c772920b896e) (ReplayFast.packedGroup 6 0x23ac77b480b8ace00c2249c88d03263b0c13d87a500860a644de8a7b150a124a2e3c88d0efe1ddc0c98ec30f4a1fdc4748493922a22b2033c28903263b0c13d8d431a8e3b5403382db05ba0bac7658ef708fe1f3416b801f004201ec03c849308721104221846108c61ddc3c288991d5e3bf453986c700861e9414c88fb137e1fec52c857122f6287c2cacef1096314cc33f854089273b540c98ec300ce0b7476582db08fe0a241758ef70f9a0b5c03a8ea300f201ec012802105a60e3413d8d431a8e12dc249843d088611842318eaf1dca3bf402187a509620d647688299066e26ec3c88a890f5228246398ef8896309ec1a280c1063e275454489bb0531124e3bb889908621b1c47d84b10dde1fea033ced500ce11fc2ca84b710160e348c48ed10926171c60e8ee48b8f064c761877f0fa61f3477d8ef70f362472249c4b71a86351c00a802100f601e403a84931d46226444b84310d8e171c77e51899daa019c2ca880b226b0f4c6a2c8751df5202e23f82891016124c89a491d8512064c761827b068a0e54403832113aa2a244dd8293052a110c02191331d5d124e25b847f0512064c7618015003e008403a843d1d46110c2318ee51dfa124c4db89b913762a3c5488a8913a22794504891d1da20e4c6a0c0c10f0524760c98ec306b21324777839d18e6100c77c813d02823a541bb80fc901711fc144877f1a8a0b4a2e3c1931d861e9413d8393068a030418f89d5151226ec14984571d5e08540e6459580ce11fc76a828903263b0c13d85951016171c48e8a7306823b448c4877f111a225c16c82d31dfa008402f807506061e9421c8ea31dee110c06082931dca26dc54789d112f6299c3c18d4109763bec777852710be090c2fd8116a3130a2423f8441004244d616882d906061f4c91a491d85121df43c282d9004211022e3ced500ce11fc2ca82891a86351c8c49135004201ec03c8075058e1104751877711323b943638493136e2a3c4e885c71da2247447d87f6a3133b5403387d30f9a48d22e3c0c10b8d44d676a806708fe0a2416b8d45860647aa6a0c8070f82490a60ec1931d860d1423f8289092626dc54789d10b8e0304751914707b63bec7778951900e44d248ecef71daa019c46fc3d3234d202e23f85950512064c761801f004e02ec21c844108c21dfc7578ee505b2010c1ac8493136e26ec5478a8913a225cc2e38ed107a2031c7518e950cfb08d450745c783263b0c1ac827b06461e0c40384bb24323bea2cac289071a165400f802705b21dfc2204595871a0a242ca82d9004201d42208ea30f0a0e4c4a84595871a1df43e983411df60e5476840679daa0a247658067071a0e648c4839b072e3a8c77d8eef019a2064264834080cf3b540338a8f136e124c7724589a4a63bda249c1931d8609ec1ac84931dfa118c2c48ef90f420a4c14a8d130066011c0ce925b1de11626144889711be118c0c98ec304f6350c6a387b1097e0a4414a8d130f4e1e6c8998ef11dee120c29a80590d1645ec2ac44bf8f62064c7618033008e010c01f8ef11d5e3a5429a868b0b8d124e13d87a508a60a4a033cecb1daa105c14481931d8609ec4e189d109261624221846108c63abc7728efd06b224742ca8ed12422130425d84bf23fa24540c98ec304f6010c14889bd14f62a143d28d451a82307419187670ed6202c15e82bf115a22c403388cf0cfa11ec38289f9152e294a60ec1931d861e9413d8009017e0afc74a87690f8622c477b867f0f523bc402a888e8b2b165440c8813227516560c98ec304f63b54772835900860a444dd8a8912e6307474a8235141e3a8c066833f06820e2c1ec8efb0f8a0afc43880091dee1ea42ca4c1d83263b0c13d8ed506b2010c14889bd14f62a144dd8a8914ea26e454889e50f4a031c19f834106ee3be448c913b07b23a8c0328403057e04f43b38769105e22c42dd867f01fe01547784a0f817a0504072491d83263b0c13d8ed506b23abc021829113762a245048efd1d96350c25b8c7324223be47688813240a1ecc3d48ef1063613d433f82351d2a0ddc60e4493941e27444e1828903263b0c13d8473092611f415d87bf0ece1f14777800900ca3bec751921d06463b4440c83d9019a0d0425b850f123a217290ec19312aa3b0a2c4ced50512064c7618589087210f444b8efd12aa064c76187a5096e09ec7728453052626ec5448a09246148464e889c306420c7c3b38009057d481625b84f5046a20dc1bb8e9498e712dc411cee5123213da2c4c9d11daa0a240c98ec304f6009c00c802f032206840ce8eaf00861624411843b0eee1e14446889b112e3bf43d28457052e26ec4de8a8914f629d44c88a8514e631cc19f8ee503263b0c22b87a5240a3be448c9211105d48160c98ec308ae010c6a18d4706ee3a5411a81bb0cf619fc77891f98552156a639c1931d86010c13d84570f4a0a5c4de8a7b150a26444e88ed106420c8c05f8e95188e3b941c1888f116213ac0dd4a7383263b0c1a18345067e3b42411c1931d86208c4aac3591dc9208e25b81931d863abc021827b06423b447728d13052226e44dd8a9115122794504840309ea04f411a8e9501fa0ddc90e458983263b0c0ce8eaf0086006401389d113863b2c76a827b0ec21d9c15e82bf001201947518589096e1e0c7688ee51a260d6414b89b91376))) (q (ReplayFast.packedGroup 6 0x45cc18f8325100231cc77b8a6f13762a244b98a0923fa0bec2058ecb074a3a8c902921109f208d47578eb704b248561088270a4230a240c98ec30886114c914843ca40b20d43d889151df947f60c98ec3007e019c8fe8413027a0392639c7a91069171e0c98ec3007e09ec4ea8a8913762a0c5378ef71d6e171c221846318e5171e03383151dca10dc1448193087a12ac44b82111dfa344c2e351fd846a3abc75b8461242947e68f289b6a2e7064c761827b071a0f2c919832098e73bf43d2829894df064c761879b04f629ba540d1bd020d29be14c8295248a17a22edc7770f0a20e221bc0270032068421b8ee50686003c0c98ec31a86351c1b2834d06ce3a547688ef909aa04142cac5db0bda1c7221bc193033a3abc0078437085e06840c8802f0032009c03382891dca344c5378ef91502165477e87b11327064c761804304f6230c46488f70cf63bdc0dd879b13260a6452c89be8b2b064c761804304f61e9414c89bd14f626440dd81b50cf619fc2ca81f71de2203c25784ab0f6615643c886ed062a15942d44a81846a3adc74a817706fa03f2537c19d0326344c7728eaf0032009c00784b700ce3b0c13d87a1235a26ec5448a75141229bc77e891909f208d475b8a811d2929be0ce81931a263abc0078437085e0644537922303263b0c13d91ad137a29ec4c88043037219ec4624a8182ee45fc07f8ed10b761032537c8f710f23bda2f4c2e11d9516566a18d470cf619fc77887b323f116261c683a31d960bec168400f801e3b92249c2fb05ad003e03381931d86003c14485890876225c77e8439033a3abc22b8595092623a413d87a500860a644de8a7b132206840c88a6f095e08d40fb8e950bd206e22c4c47f1d9611f477784730b2a003c033828903263b0c77291fd1dfa225c5408027033a3abc689804318e616240c98ec304f61e6c3e182e1053245cc54789b6a3fb3b9400781931d86114c5e28ee503263b0c2298c9509d6328a8fdc2110969469e0ce918980a207328b9c1931d8609ec4e189d1057a1ff41c683b11da2218c77d4c7383263b0c13d87750f261eac14c8ef7136e1f0c1708a8f138645cc15e83a31da129be2ca800f00ce0a240c98ec304f610ec21c87770f16225c00c8191033a3bf475787a50086115c14c89b9137a2a4453d8a6f132206ec0da867b0cfe07dc77884af0956156447482db062a0bec2b88ef71d961f0c3f2459583263b0c14480670b2a3b4448ec34d1dc9165677281931d860d941b385951d29003e033828903263b0c772800f06ca0d341b38e951da2165677c80c710263072007c1931d86118c77e87a508c23abc0218ee50886019c144827b053226dc54789c313a224740078595088211cc23e847f1dde3b2c3fe8ed106de031c60e833923462064450c3bf1df63a8c3e2888f80ca0b0a3fec3a309760c8418f876700120b0a2cac1931d8609ec3d2844300860a644dd8a8914ea009c00c8eb702ee45fc07e80ff1da20df42ca45e9805e00640138d431a8e19ec33f8ef10bd21ff476845e986de30748d587751036156c2f4871c8ffb19fc77881931d8609ec3d28043053226ec5448a750ffa1eb43d98ef710f23be23fec67f1de219ec017801903263b0c3d2855b111e16562dd8ef912321036402882e801f24740c98ec304f6118c77e87a5088611847578043053226fc52c8a1f137a29ec4c889bb151225cc53a89b7151e274477282891a86351c74a8235001e1ff4765840d05c23bdc2ca8441003200bc0c8819f037619ec33f8ef111421eb42ac917b0f921e42450c775114216ec2ad459583263b0c2318efd0f4a118475780431a86351c24d848109061ffc2b8917b0b291ff6033828908fe110401082d1078e0f0c1dd8efb1dde2544768440d9d2a003c2308eaf1dca08d448e81931d8609ec2318efd0f4a110c021829913762a244b989b7151e270c03382891a8e103463991730f7e1f0c3e28ef71df60f046b383410b6e009c066861f0882158c24d87fca2e70a240c98ec304f645cc1a08027019a1104751847300ca0b028b9c1931d8609ec1c683bf23f531ce74a89d113863b940c98ec304f63b4405f80e5027a299c19192110ece12ec8cc8eef1d4629ce1e4841294cf0e34209440d9d2a003c2308eaf1dca08d448e81931d8609ec2318efd0f4a110c0218299137a29ec4c889bb151225cc53a89b7151e27444e18067100222842dd8a6701ca04f45398ed106460e341d38efb101a0e242064a73882a0cb42094a678f0e1dd40c98ec300860a2413d8009001a02fc0dd8ed10cf619fc40c8ef11df6156c3e28019058211cc22048a19002064c76187a501d602fc7688813246d003e2308eaf1dca08d448e81931d8609ec2318efd0f4a110c0218299137a29ec4c889bb151225cc4dc8a9114de26dc5478a6700ce0a2416d831505f6125c77b8ecb08821f0c00c802f032206ec33d867f1de229cc3ba88010ab615642dd857101d61f9400788a10ee129ce33f8ef10cf61f0c11a81931d8609ec3d28043053226ec544897313722a4453789b7151e270c63980eb0b7615542b89172923b118c77e844308c23abc7728067092629cc18a891c98e7064c761827b0176002405f82bf1da20e341a04c1d86de0cfa539c44308c23abc77284631dfa124c0c98ec304f61e940218299137a29ec54285c7123b) (q (ReplayFast.packedGroup 6 0x2a444db89d305261d84219455b8d5e1ac48c644d594f6282a21bc4cb04b6149a21ac7c710b910ce06083a506450b261d387c52475081e13c873501fd061e399869080cf01ec16a400f819a4812001cee5000611fc765847d1dde003c2198435085611cc033828903263b0c13d8d431a8e061c7578d130086156c76884d309aa081c164834324620d9c8d18e951df2031c2ca8813067a0f041df8efb1d461f1441c80650f520b0c77b89c305c22a3c4db82968593156c76881931a263abc77284b71d8609ec21b89b713762a3c54489c314120b2477e8687234631041e088a08d0f0dc41b78ef91d2a246411a84f885933abc0c98ec304f60b2477b82e10f860af416091a300be002c1b8836f065e3a5456c8031046a01743db8992840f064c76187a50f36081a21bc1931d863abc0218d1304f610da2adc1931d863abc0218d131dca09ec1a68689151e26dc21bc29914de1e94103cef705923bf20c3cee5000611fc765847d1dde11cc03381931d8609ec2ad818706860dc41be8ed11d2a0e8c3448a8f040d061e2ad8ee5001e064c7618d431a8e061c77888e51da20d346a38d4300ce003c2ad81871de22394768800308fe3b2c23e8eef1dca10ac23981931d8609ec3448a8f136e10dc3fe8a6f0f4a3bdc77e83150d0d10de0c98ec3007e3a542f5843691cb1ecc26984d510260aa441e47fd9dca003c001842b03263b0c13d8d431a8e0a6414a8a6f08a60b6c77b8efd0d0f23dc47241878ab63b94001847f1d9611f4777800f086a10ac23981931d8609ec29d87a7008e061c768834d0d0e26dc5478689938627443fe46879dca064c761827b05320a54537845305b63bdc77e88f70f521a222c4c1931d860d3413d8951063e3bec06083cd1d45061e144800308fe3b2c23e855b001e10ac23980671a86351c26984d5030e48c474a8595086d061e77791a3188a064c76180470f4e3b9413d83c1077e3bec75187c500ca0b0c4e18a8f136e0a6414a8a6f08a60b6c77b8efd082a23dc8de91fb030d156e7728003001e10cc21581931d863be41b385891d2a156c3438ef10be6172462e4687950a3b940c98ec31df20d9c3458efd08a6312a2adc1931d860a2400780030856120423e843308fe3b2c77c8a75136e2a3c4e185891d2a00fc13d84731dca0d9c4e88eef0ffa3b444df8a59143e1e842418d431a8e0cbc54083af1d46156c33d88231de214d402c8687241e00c22adc1931d8609ec00184731dca0d9c53a89b7151e274423f8ecb08fa3bbc4e187fd1da2003c194832f0512019c21584330b123a544dd8a8912e645cc8f885bb0b923bc429a80590ab6155401887ad238147c60c98ec3007e09ec07580ed001204f48f882c105b6104a8f8c7c31dee3bd618a84129503064c761827b000611cc7728ef906ce29d44db8a8f13a211fc765847d1dde270c3fe8ed1001e0ca421584330b123a544df8a59143e2a045428ef10be617246424c778ece0b0a542c05903a92a060c98ec3007e3be43d08ee50cf6208c778868b1dfa114c48c8c7694eb064c7618003001e10cc2158a75007e162474a4a759dca064c76183670f42000c0078435085609ec6a18d4705320a54537845305b63bdc77e88f70f562394344c8c70fee1ffc34487cb0b45208e29985c90a85162602891f1039910de0288a8085931eac929400383263b0c1648ef900060d9c77240039dca064c76180031d2a00fc1648ef9086e3bd477e87a5001e12dc144827b2422246414c89bb137a2a2453d8a09150a13e411a91731d5e19ec2309133111a22c2001c2c91df2064c76184371dea3bf43d2800f096e019c144827b10460dbc7728ed1242224644028003053226dc4dd8a8f1512274453a91ed064a20bc1c68589017603042dd8eef1d46058407f8015244a04c2001c2c91df2019c411836f1da2201421b8ef51dfa3b9448c921103263b0c3d2800f096e0a2413d800300860c9475789d508c244cc544888d13762a0c14988ad05b623a4256482385923be421b8ef51dfa064c761882300863abc2308ee52422312e48c8c4a904710dc90e82c91df2064c76184371dea3bf43d2800f096e09ec14c89bb1512282441145c7a39626da164c1931d8610dc77a8efd0f4a003c25b8067051209ec16485c70462134c11684cb1dca3b447779211069a16248fe8299136e2a3c4e88951063e3bec05f80c11d2a3a8c1be8161079a03f400a8130a3fb064c7618033008e00fc7788e950bd60df40824ef58512118c44b843c8b130ea41d185891d4601d476542c9886e003c25b80670512064c761827b101e242444d84d5099a10f47728ed11dde110c2308463069a3abc77e80430f4a0a644db89bb137e2a3c5448a5913a225cc50f89511df63bd41be8e9524320c7c1c683a30b1247f442e82c91d953bd60c98ec31dfa1e9441b883b0f661ea42dd8ef11dea3bda2e3c43700ce0a240c98ec31a86351c2e385bb055216547788e950f4e011c90c923124523b9491881931d86011c3d38533086e09ec9089173053219ec4df8543246b296450f523183263b0c1b28ee4a453064c761827b01d625cc54489bb053248769088ee4a43302ec05f80bd1da23a8c1b88813240b0efc19e5173846a3abc75b8461042207422e3c437001e12dc03381931d8609ec41d834306e20df477284dd1da23a5401f80bf0b8e) (ReplayFast.packedGroup 6 0x1d7e49d893f1a1916260088ed503263b0c16e80031dbe001c7778475020e0e3413d8293136e2a3c4e189eb0576002c2104493832a26da146c0031dbe064c7618443089612d41088eae800b041c0088ed5000e3bbc1c680031dbe064c76180051d460a3476583df1a890a3623a82dd0806279c544828d150900160088ed5000e3bbc1c680031dbe064c761827b000a3b2c23a82dd00ca100c8f182ba88531edc92742c98f521fda002c10700223b541c680031dbe064c7618005089a3bf416489e3151e27446a091351da1001608380111daa0e340018edf03263b0c13d88751df60f4c76880c10f0627544e98a89152226ec4f789e505923bf43d288910532001421342c980223b541c681931d86100c16d82dd05d621d47658ef71df61f4c53c428f9dde000c4478ede820f000c76f8007111e3bba008c0071dde000c76f888f00063b7c1478efd1122064c76187a5089a0e3413d8d431a8e0b2476881071d960a141e383c508523bec75180c1064e275454489bb13de29ac211842708e6001400882990ee20d443df87c11df2124c77b8a0b00f601e447988fb0d8d041e1648ed100063b7c1478efd1122064c761844d000e3bbc1c6827b08ea108c4f88a7b1392275c2c48ea3079a3bec40387c5020d1626060806518ee0c9a164c0031dbe0a3c77e889103263b0c22680071dde0e3413d83bf07760f047518ecb1df611d403287c50846471c161428f83263b0c3b282c90f261e8477c828f06e247d2147c7650592001c777838d00063b7c0c98ec31da2130c1478ea3078a3b2c2c4847513aa2a241464589800e3bbc0018edf09860e342c48ee4851b1d8c3af827b138e27bc15e828d08450a3e00388a103263b0c3b282c90f363bdc3d08ef902120a3c1f548a18eca0b243af80071dde0e340018edf03263b0c13d83c1078e0f347688ecb1d46130c23a806501820b0c8ed83268ecb001c777838d00063b7c0c98ec304f620043b384291d9611d43b28efb07820f344508ed11d463be4261806501821ec416189c51522274c18f891d868620da3b2c0031dbe001c7778765111f12e47724765871a064c761827b08523b2c3b380031dbe001c7778475100e3b441df8ea300ca0b0c4e28a9113da1dac540842288530eec1e392331da10b260038eef071a000c76f81931d8609ec164842908e611d476583bb078e0f1417d8ed11df63a8c26187c101823bdc19388f713aa282c5448ef913760d443b244298f7e001c777838d00063b7c0c98ec304f610a477d83c1078e0f347688ecb1d46130c3e1806501823bdc19387ab13aa2a244e382bb05b64942214c769000e3bbc1c680031dbe064c761827b0f8a1f047658ef707760f1417f8ed11d46130c060832713aa2a244f784290846065c2218eaf11ee485a164c2c91df222844478efa9143001c777838d00063b7c0c98ec304f60f041e383cd1da23b2c75188a108ea01944ea91f70585228613d84c306a247b2447c2c910ce3be22f5c16101f90b2625f80071dde0e340018edf03263b0c13d8ee5088a0b241a683651da23a541df83bb1d463b2c03284750586270c54789b706860a5c8de82db08290b260018edf03263b0c22280071dde12e41c6827b053226dc54789c313a20c8453a8ed11d960efc23a888f1d450a3e47b8a0a820f0b0c0048326800f064c76181071da2247400341078592064c76183bd079e3b5416e8eca800f0b240c98ec304f6001c54489d5020e3b5416e8ecb07ba0f6c450400785920b6c1c680031dbe064c761827b1376271c535828f0bd60f0c1e483cb1d963a8c77d82e100ca201c3e28ef7058611cc0038efd11ee1d942568ef9088612fc14c400784f61134448800705311d960c98ec304f623dc3b245eb851e27bc4dd82c905b6064c7618ed505ba0bac7658ef707ba17ac89d4a7991ee25de3d587f68ecb12b4221846d235a3aba2f5c0031dbe064c761827b0eca3bf42268891053200142f54765890a064c761827b11ee12fc14c844309590a3e4f789530592000c76f81931d8609ec3b1828d051e3abc0cb85eb94f2109a147c1931d861e9477e87a11df21e9c77882c9051e1d943b0838d04f6016434591750b7617ac74a80bf0646276452c897701d22b6476a83c307923b2c7518065002611b40c881d495b30b240c98ec305ba05049098eca8593000c76f81931d8609ec1648ecb07860f3c1ee83db1daa3b4477d8ea3068a1ff44ea8a8913760a4c221844b089a3abc77e8ad90f261e9c3cd8ef11dee1a2c47b88ca95b3000c76f81931d860a4c2268efd04f60a5425f913a950b09ec4dd89c7052a000415d42c99dca2a1476880031dbe064c7618445069a2a1476881931d860a4c34389b71d462a3c1f082c91df5001e0038770950b000c76f81931d860ef41eb8ed51df61f1490f89c3151e26dc4aa80031dbe064c761829315031114772429383263b0c13d8291052600cc0238043007e1e843d28ef11d5e3a5477c8efd0bd645d2083c3cb2466064c761827b071a0f2419180c11d45040e0818017020d29d61c683bb0b123b42537c6ed0d8d17e63e988190bf20b62505c7a90f9a0bfc3fb49938f6e230a164c80705912396406838891433bec75187fd900e0eb406083228d130f143e682ff226d1a1e03283a504f61a1c15f875f0ece0a4c2e384328d0f09ec4e189c5151e)))) (q (q (ReplayFast.packedGroup 6 0x2a5c4cb81f8a52722ac9494ac19836316c633929918c24a9c3f086cd25422b041358bfb04464a4c94f4ac18e86316c6308c6715821d6439a8c5d1076209c29e903f208640dc3d5855293cf279c51752a9844a13ac94652a798c64a964a38c66a5471ebc3fc52a191564a7e2538c46a53b27ac2bf529b8e66306c41f91870cba4a5e599841508024a5a08cc119023e00c2912c6dd0e62489294ccc651286319a92bc40f24ae18b462f52979666319c62e883b0206209c06f8f50a52b1c145118a9b14a14a4e39884f113854a460f29142a51f3194633894518c54a3675b81f8a51716c4944c7350ca617ba943c74103b6091a8e6c28323994a160d281f8944f2a345134a15a33e07e24d4ca1513514a0e0f282690152087a4f7ca8913dd1f8e04487e29ddf1d242b186591ddd4a0615b9004820f1d242918106a4ff03dc018527d8ce21a0a93dc0df047d49e60ed81ad0e56229c4e952778e5649d60d789d28fc71f8c0ac9273944e2a344c352718abe160a937ca35130548e63979238a4db09bc8c349c38366270a935c53d0afd49a60d9823ca4cf113c224823c92b3004c52c8958a4cb1ea43c8526383b607f2930c7410a1644f2149c7470525497e3a085092279063637780a9031e0634061810500aa01442d186c3043d49764aa8984a4b707e42c192599452266a92bc12922ad291e5318a46931728544c54a35953628d2540c04901f9080e1438a8083f3080c34e81f8a4331d0c1359218a4ab19c436781b3114e1cac34245458ce61512929c0df0c5e055a446c67311191f8e3f186d90112157c31a8582a4a31d1c927c8d71261454647191511de1492e0928278a3fb1b448fe5249a146171479c49e1942a27824efca7f13bd491e0d7823ca3e319cc8f851a18e6206b48f191679d4607f28a8c9090a2e08b492284dd22a246824ccc72f01be26648b3823aa44b19c40d792248387072c0e18030a48b1d240f8822d04cd490e3ee8582a477089427181ad047948e606f823aa46f16c438e523388fe11c2918c1b30e56229c4e152298e5606bc0ed89d2a44b228c342521f8e621b744518c76a43b1d0c90c49f98c2a04da23dc47b098a27e4500ca97140148663758758a42f214490852138abe292e54d8a4b0d55484646e88e10f21483e50384f8947729fc51d5205810e08028fec1af03f945064679140a3f7106426c51438e9214748a151f183921a428f6c12722b947ae3e687f8a3c706b4278823ca3bf021c0fd51cd8f5e0ab2325c6d30c961d320c3c673030d26d650a89b4a3831cd43308756a37b26bc23d89fb951a27ea8d1c1fd233f297c8cdca8d1331463645589d2a2eb236446a8790a2e71aac4ca8a9b14952a0e5448a82952b1cec113874d14b62a6c0ed850515292b6656c89aaa29b241c4828790a277009c08251358cee241444e4efd8ce6473277cc3ad21c93bc63a389090a3a24da777c1270c3d3b7e33987370d211a3633986908a8b15143464ed18f5220da765c6730d193ade11e8ea392aa265a74ac22303b6237c1234d47a29a07f205cc1ef0ace1b1a05bc0b7002a02e26a2c7c71a871ea43fc4d4190a221543c84d13916e22ec3c84c77835e270e33889c298971eac4644c41883243d256cca9b14b52a564d58246950b08ac08c825e93a71b4433889d29503204c19e4a75827e08ea149c517052529ae11389010e82077c20c8501098a280454b89ad048d290e2b185a8943f2a5c54a4a0b8832116a4f8c83b01be209c79449ed8b0a27ae52089e7952e28924f1ca8d1485274e34281fd13a3290454b8996938f290454b89ac93871a145218a8d134608f24ddc7c7125d26ce33988b922e21e424d0ca631365255654b89a091bf08f4450c9ab1536267a41fc743107d223e36b874c852b011c14a488d8e6e151434747838b6e455a3b2c0c707a6467a2c4c09113862a3c4b1450f8fae1f5436344bf90322172149c909020f238c4984067850a1f5c9244011850a004424686c70fae019a008c28505a612b446c9246801b1e143c481a1087d001e3c4877d00de0b52001c1931d86004476a89550005001602881048007041c0088ed5071a000c76f81931d8609ec00385891d96001477b82eb052626dc54789d113d6143c213800d0f0612fa287c00700223b540c98ec3000a3bdc1758293136e2a3c4e885891d96041c1c6827b0ed60c8425fc8df1da100160088ed5000a001c25f8401052512fe00385891d960c0c77287cd050a001409e8107071a000c76f81931d8609ec4db89bb151e2a244e889eb141213d427b850f097e3abc0cb823523aa109c74a8473111a1dac16b8321002a007c0128ed101fa0cb43c844bf9dca041c00389bb1512282427b850f137e296450f85891d960c0c3e681931d86245c48a8ef91dfa12fc23688f70852232c3fd8ef10cf615c429987a70a81143e3d487ab24723be2146c0c701f9001e0038ecb00063b7c0c98ec3089a3bf40088ed5051a47ac3d887cd06064942146c0071d96000c76f81931d86113477e850f060623dc1468eb68a1f3be400891df1da9001e0018edf03263b0c2268efd00223b540038eef071a09ec23a82dd0a1e3bdc3cd87c3057a270c54789b7052a12fc8cd450f800e3bbc0088ed500063b7c0c98ec3089a3bf447b82dd08ea112c7578443020e0e342148ef10f4e2a145448a110a1e) (q (ReplayFast.packedGroup 6 0x478e5d88b7318c206348f1866118c648f48ea52b78baa1c728f1d1e32567318c952c6e9253f1cd43aa529b908a180a8f1d1e318c14a5e627924f83ba47f28f1cb73031a478c91ec1dd093e313a8f1cbb116e6475639592bb14be474e8cd91fca3271fcc2d24f01894a311a76dc7ad0aa53b660098972831b2ec40c68f0116663b6476d8627107e193c6314edb9db2306c5b98f01166602145d88c670e62063494c8415252e100475980b72536478c8c94ed99e022ec40c692990dc609e476c86271d893b66780827916e62ec4780924f18b61b6c05b91d5031a1ccc60d8b33010a4a6420a929708021f843298ed718be157c2c18a2b12be474c2ee854f1db21fe443387c71db547565d8818d253245ae3718ec49e033c045d8818d25321b8c9528c63228f1ccc3ac4f01a28e05e40c1817f16e645ac62d86db1836022c5d88c670e62063494c86e30fc2475429d923d18ba20ec4138ed91de60fdc43a8947127631147808c6318d2215439987f911723b2a91ec6270e6e19848e991e398c6475e8cd8a5f257547563138585144a289c5178a5f0e9a318c330865b2565474e37192850d1d470e45e8c46a373012c027868ea35b01c436351938dc64a14446516b98ce451c331929ea28f2ec40c692990dc64a9c762c7330ea93a560f6803098ef18b44138c1d8b96180c51a8a2c936722d44d94bc7888e46e254dc73d256d1f8e31a87e293871cac4e14a978e823a5254ac72b18ed2a4614291c2951f09fc8e94a8d8ce245aa545c6d715292a2639891e294ff0e4491e464b8e76192a14ac7a7052902e63a480b894fb0a1c5e34a7b850e3072219c27d0865208e3cf88228bf30a1c2fc4a7185c63b12536c28123a9298e173919294b30a1c8eb4a5784f646b2124c74104910aee13e82ba94ab0a148a3442585021092211c2810845109e140842688430a0421042bf84fa0afa161c27d05850af613e82bc864709fc191431f84fe0c7a192c27f06490c8613f8320864f09fc193453f8a6614fa2a0c5330a81150e2998542853309ec14c46058e7a1812342c6710d091a063388680849b1d0412642458e820912125c7410495249639f89248c171cf430546098e7a1822301c73d0c05181e39e8606852f09ec14b429184f60a424d3ca63134d004e5448012931f2a244c749679512259a4a7ca91129d28665488a1893732a444dc406994fe01a2519ca7f1465262653f898892a72a344a949cf951a273a529ca8d151527d654689f492c32a5c4b04a2f952e28ba526ca9b149927fe54d89fe93bb2a6c4ee4a13942629f2528ca1314e128865098a20930329644c0496b94b225aa4c8ca7b1321252e547894a92f72a3c4bd477194da1dc2382ca570e09293e52a8704949b2944382496194a61c12355ca4f0d55254e52686aa80d32584034401392a6004a160c7c304fa0b0295ec1df048f1d0412352bb8dae1d3639d874c8a8b1b8439b8544a557079413049bb8e8e26ea8e0c74323814a0e3779282883b011420e47fd84fe1ff2007c287001d44de14291368ecb0a1c3b2518f850e463a8bec7d322f945563a39154a29f0a248a74863850e218a159c28305650ac614182b08aa714d42a945598a6a156244ec6771139068e33c81a2855b0a0c15642af85060aba155c28305550b5e14282d685b30a1416c4339850e0ce23adc7430eb51d663a187588eaf1d0c3ab47558e861d5216ac28505a90b4e14282d285a30a1416846958ce61a52347c6730d1d1a4e33986928b7314e42dc45558a6a15522abc5350aad187e3a2861e8ebb1d0c3ae456f8a6e15ba1a0c28706810cee143833a867f0a1c19f433d850e0cf2310c7450c4118763a2861c8c471d1431146258e8a189249bc747126d24be3a3892e92671d1c4994ec383263b0a21fc289087d11061448440887b0a2421e4439851210e221dc289087544ce144913284cb1d24132425f8e92097a130c74904c1098e3a4826292631d1c49849358e8e24d2922c6e72555145628a9244a26b237489a4689850a1a228d5c287235546ce1b691b2a2a71b9c8a951498e92452228fc1f10a3e099e3a482669437286c0fe52b98aca1b1a95bc2450e02181295ac5630cb216a2959cc5d18be209c2d785caa56300840e9519f83ba223e36b873b0402467c44752af8b6217d2956c9ab00614a8602480aea4db05fc05b52578efe1fda4ddc8e113751a460c692a70e664a646338c1b094e311c278869118b649b4927c18d25321b8c92746918e661d0c37186730eb209bc108821716661a4404488f70fc23b9a89ec7450ac61b1a542ca01135926ae3a48a848d07163c363418d98c206345b981af0da24a6434192a70e861bb4633915325424a5c136866317f61d5438581db044646840fe8c47132a126c54d8c4f135644f20c6d2990d064a9c376818d04de493e8a99296a30f19fc71a418da5321a0c95386ed18ce4aac62e883b252e209c8c38663031a1c2492b903aa27b1d04930913d18d213f49275297a52e306a955c7430e6a19743ab52a1a5321a0c95387430dda306c8a9875d0cc64a5a50dc1dd189d25364a68a1a8d074a6463386830dd24a7e4a38c6295831cc411284eb04791a0e6308c5b18ce306c9538ac116e6022c0d787430d9a1cc4341853d18ba1cd43aa86270ca61f8462f925b8abe496a341c08b0d9a19c43418a419482) (ReplayFast.packedGroup 6 0x4db60888244a6d702240ac53698e421d329b3d19518b54d963e3914ca6c71b1413353618f8e1eac3c8535fa29a24ba9aec22726b71414124535980a60aca3f5c7eb0fe21e429abc7b126ab20343c853539212136a9a8c3df10bd2cce0868b330c0d4d3e19b84dca69b0434122530b844e4c2a9a5c085233d4d2651089c098cf214c427879098cb1ecc2ab4bb1836628520c6cbb118ce250c0c68c64a67724bc498884109fa4cec3045261844649829a3c223048d4d1606f88271ebd4d0e2b786c6a6831a0476285d2a67f1c9c8b18ec50d014cf64808a4ca67728f44da8248a67322ac0d984f11fc94cde4cf9195146a317662e82448d23494c43585d0831b06342548690a66b1eac8a2877f11854cce3db8552a663030c07e532f921224da996c6c10b514cae2b1861ca6531bfc2e85327844608f2992c3d91acd4c8e2d78a4ca643235444e531f8d621b1410f531d80aa155298dc55f1e014c662ac87b30be94c5e133812b825604b40184a5580ea295298acad90e994c4e46b892ea60b1d2436086b5126e094c38e52eb8fde1e42959c7bb24194a9e51d8a60a28f451c3425225a4fa451e8b78c6194ba1d3262ec6a70c090a86150803098b7140411392bc96671c0412249f1901a20e2465c6df228d0636953818d11962ccc4f8864d0c8e316c9228c5c96e7255411d49f1a54e063463389f10e6a2dcc9828c6096e72dcc0c692a7248a316c36d88cb1666021c5d8931318ca48943ee92b3148a1a9c9755313831a4a9c39a9182a6231b0431252f381be4bca4f8cc6711962ccc5d8818d18ba040c4f8530f8a460982986c53b0b9927b629e872713da49f2985c507250d4c2602a8556a60f226c89953058dbe1d62981d19b25c104060618100a603478c34252ff8dce1d6297ec729036222ac34252dd8db6227c34a853b25ba160297ac7170bed4b9e02780b098d31b8445c854b1d9531464718523126d311e1208c458ba228c651989a4831b319c0c692e6943701ac058418d98ce232c599818d1762286c62e883b0206209c06f84a5188e13c47af4a1ba5ea2ec45b988cb1666286c62d808718ce311449d8c6911ae28c462892df8a3a317a954c0b1254b00840e64c5f921224c2518c7312551286e63392e7254a4b7c32b8c5f0cba31742d78c670e5a209c41d862711962ccc0c68b730fe62ec408180df1eda17444368a2d146228d48cd86030d32129450d52fb926224bc27e88410496181c97cca3b13614bde0d889d2a5eb232c13852f38e5e2554517823b0e021732978c05101f94bbe2d98790a5d728a42c152a598ce4b7c46592eb254a4b9a976c22d04cd4bae5998c5d0c8e2ec46338b3318ba040c41d80df104e3da2974c02703994b9e4a18c64a5cb01242f852e38f5645144f5c77f118110b64f5868083db07b421652e1935e28e454d52df919609e296ec6a704014b6e35385808c3345c430c85b8a5b3158c30f52d78aba182296ac1dd04014b460278554a5331ec441b4c638b661c72465cc6311964b4462e863f18b618b462f818d0dce02ac95a87f325313a560f98e94a5a3318c46586270e6a4b443ad52d38dd21d52968d2d118be318c39a88cb0c4e4b540af92d323014b562d887350bea17c43d98837101a1874969c6af0ea94b4663188cb0c66454c62d528f83b6088c1224c63a51e06344658c630c9218dc62d8c5f253b02ac37687f3256931160d78c610e6e311291ec53d24fa172c762ca3314892856393853d253a49f2465c8cb2531279e2bf89e70b95232e4658ec50cc231743318a15031a2dcc91e86e918b61b6c3ac873317624a5c63052438abe490a967c1eb006110b621681a2a5971edc2ab4fa98b621872465d2cb142a3b1441f92cd11963ea281ec8490c11232e6328c6118ce228c81e846d118b232c3bb88c4a59b1ba43ae52cb942a3b1441f8c6116e606bc5d852c98e021812762cec5251d4b1e3cd91309d8b3b146314a1b988e06b450d4a15942a4a6294bc72f035e4a5a962c9590ee14b0e3738754a5831eb42ab52bf90ca180a959c6dd035e48948f1c9d103f5470e39986df0ea9468e4a5898ca2d7016c3dd82b29e0316bc3014bfb8e4a4aea50acbb116e628547628c6304da198c5fd8c5b0db62dcc0ed8223031a129462391a118cd3b165d88f0116e61c9436b92bb14be466c50d41cb9d961a340e58556943706345b9849f143528565b98a1518c61b5c7624a15a2d62852762cb73031a48f4762518b80b2155a762cbb1142a2dcc76292bb23463c060c68b73035a3c02762c6e30e4a3b146314c4f8b62187a622c6e3034a06b48e1868c942b2ec45b98c610da21cac0d791e3188a285462e8c4f0e9a318c136866317f6316c0ed853d03f6274493e4a15988a478c5d88b7318c206bc3958661142a318a622d1e317622dcc63081af0e561b440c692b318ba31140558c5b0a7a49f45228a491452257c8c58580a5674acc8f18bb116e631840d7872b142b285495d51e397622dcc63081af0e561b4403f91e318ba3114627874d18c609b43318bfb18b6076c94bc53d24fa29244af91fc989f2dcc630818d14be466c24f9296988b2ec45b981af0e561b440c692bf24fa28fc524916f232a26a452e874d18c609b45fd822303b6091c122823b0212035c0c48409188a14242868505189e31a41498c50a57f14ec29e919318b5))) (q (ReplayFast.packedGroup 6 0x2326c5d1f929350ed66ca8d8b073e0ed26c5cd8b1c4936566ca8e67073a38caa52d3b701c9528e16a8dfb804a1e42281c50b0a06301a6f8cc37187224f46194d8180c6524a23cc50119990ed61c683b50762360423c8df09b170e341d0839b1b1611e46fd54a18fa60b52a4ec7450e92030ca4e549f900e0c8aa4ec15d2909526e03283b3292552660378030a92f125c16c54958f8e1d143a3880d10b5524e3e282bea9231d143a38860a91f20c43c8548d819a218aa45c4a704e54da63659368a913117c26f5487974230dc2758c28a90b01ac099548392322e9aa40c7d3226d51fe01f8290a8fb171c19144798e8a1d240668075027511de23c86a908ed51ee37686f1016951e6020853f236e039aa3bc039226151d603d80750c3d003e4098371001d4d4640687d30c2a4d42a39c03f226151c61ec833ca8df28844b6546d817e0e3c1914b0b8dd609bc8e04b0996162c24018541780920574a0b4491833e124421e546b901a20d2a34c53d0c7e4492a33c5970f5a013c2ac54658d0a45a491c53418d9a4d02a31c7a90f6223f256cc6990d4e1d3456c8246a8c33d1c82c836921c5517e19d8341018e0e2aa2ec8130f6a0dd441c545b86e6014c082545987820cf2a2bc64323a9411622084709d8f006c01480fc9d773b1c17582e505de3aea763d04505da0b847635045a08a3afaa2ad06306ca3d52a29c81926e53d3e7a790711eba0d6c8704f4fa8a63d3c1ac8f32a8a70d941af905ea8a321e487c544fa89e41bc1a78f5aa89f0d4c1a68f30a89b42fc7a0836520a550bea26942f1e7a0d44797542f86ae50baa26cf5f20e60d3c861544ba8960d4c1b29056a8973d0c1a68f34a89307748ea544785c20b9482c544584a2032c0985443804600949085441809a50fe3da82aea28f1b2c8a350c9a192130c25c90c0a193441425e90c8a87b0f4c169538d8d964e32a1dc4e3138550e606f815aa86f194c3aa54358f720ab2a19cf1f069a3c6aa18d06f1eb60d6c86f542f86d2413aa16c053055550ae89c92f098c32554630542990320cea822c2e72089509e18482aaa84b07748b3c6d722cd508e01381d494ab44e49fa80fc8def1ed415642418fa6295211cc2390dee0902a10c7c911cd507e303941d8de61d32a0dc933126a23848a6541980aa505e06180fea82b031c07f541380ae016c34754118ef6006c3c681cd11861a32a07c7c70fea50363ba885ea81713cc11f46fb8df6180aa04c9b1147626bc3a0810d0abe254ca03c6fb0c092dce5b989aca80b21648aa5403935a037c3978b72a8031b740fe51338dbe1ccca0088972266500a9ffcecb27fe1a3244dc43b11362264498540391861edc34754018d1a3b2c0ce93ff80b207329fec70b0e1a13729fdc01501fd4fe628782d882a7037c3208152a7ef16dc018488d8dc222329fac05100aa1a3a9f7d3e127dd4c1e26e930709ad4fce3d4831aa7e30b1c1f153ef823216ae9f0826504c607bc2d553eda42224d208dc11b024200c29cdc05327354fae0618134a7d3453490bc931242e24ca9f3c7770875407e80f9021097a40429f2c7170bdd4f8e1168262a77715ac091861e9ff7006421e4fa59f4a4eec22584471ff93e967d2902708a23fea535c4e514d54f8611481eb04c14f7e9a4853ea7bb1b2c39289ad232a25548b78a5b047649f42e1874c93ef229c92a81b309c610644fb5167835a1c948b3923aa7b7185433453d9809203fa8a0c5af0c0d27f68a089fd18b5274e0d889d2a7af0ca426b53d58e2e24ca967c22f08794afe0f792cea53718fc2d7855f253548f631f85af257e48f29e3c735278d4efe0ef855f0a124efa9e9c38b231e0e029e8c6e70cc616a29e7d19b25a9484e39e9212a79b289c475857ea7971b9c331875ca4eb1cac0ee9274a793088c94353c78cc21d6a9e2c6dd010e4b528a0c1df228146360d8918ca78716e438e53c18832140427290f493fb26844fe53bf82224ef69bb824ca6831c9c29e9340a7773e9c2228f9ea28314048a049d38e52274a9dcc907126d27de4fb845aa76f46bc4b953b58e1624c29d9c9f714154ec63598758a7574eac9d993b1215e0d9479d53b3868a0d6c1ac8f3ca7630d341a78f46a7574eac82c8f2d06a641329d5d3ab1e560d7c82753af868a0d741ac90c2a75b0d341a890e2a7570d241a38f2ea563005495853a980ae4e9e3dc82b2a74b076c6a39286a747016490653a18e4e16bc50a88792479162e2cc858b0d8d4e7e3e587c90d8d4e663908684a72f1c9c2e88ec50d0940a6814939708924e629cdc7b506fe0aca298c7490e8e14c2814d035273640a29cec53d24f94636394918ca7371114801539988a63fea9cbd027089a3ff29cac37704053dd619484dc948f0cc43c849f7948e27da505c4e514153c16112873109d608fa74ecf051d3a052c7ba5371a6e216829c9c1ad03f94e4675b81faa71f269c502538d95b24da20ebc08503f107460eb801903a14e2e8e989aea54f4a9c304518d83ba46329c4c017016129d60ed82230da206bc39593010d0a28fc5249195135229d41225387949a267a9c2c247138e1a129c1c95504794d9e9b3899ea703014c07e40a1814200c29bfc3f902b14df630a866aa6f720641e9833ca44f204c913537992aa4c9a9bbd2f90c114dd63848754a6e7031c19e5371809e48329b7c7b91181) (q (ReplayFast.packedGroup 6 0x56ae32380e110561742ad4d19702ad569e64795a5880a0632a95c7410b5e0434317952b048a1a7cad1c9611359568632d93baab3f195c3aa559d8cb620faacdc7a90fe956662d78096ab2f298c0318588ab2b25ac04851bd888e46f2ac9d2350a81564631681112a5d563e3168111049a4be4a97558d815616a2ac5ca3b148956262d78a35149a1a7c780558780a65512ac2c7790f16230aac1c50f05ad557e3b9955e9daf1e2c3c385391dad56060618b7180d604c258acb7101122c52959c05b256555fe234957d80ae0ac2abdc59d0ffd55e61ea918eaaef067421f55758ef61e2441c557385a20b4c03c850eaae3448c8798359210d55be36f8187259653c2ab6c0d3068155ae2b3924caad3204c19f45d385060a1c1c045cf8b9e1bcc2e9556785360e02960c59125810b2e165849488c30674230843caacb1ed41585563902620d2ab0c7a90fea557e3be8834968704343024b3f9686141c2858b3eaabb01ac057555b86fe20eaaacc7750f0a2302aabc7b906f2536a8f9d1f309e955562478440aaa70dec41d47b78f6e0154906555191c624d2aa7c37d107546ae3a391ab018e1c74483833e858b0b141f1554d912e54caaa5c7770f0a20d299ec741267955264fa845caa8f0cbc26e55458f720ac2aa1c7b1118155062b58624aa7f04a4310553d8e8a158c926553b8a0a5342a9cc24502121892a9bc10d26754e8e3d993a28b6f158c2db553580de02caa99c7b9118554c631086250ac619b2a97c849228154b600a80170261290e3738657148554ae2d7810d048a4be4302512da25a3fb433f9124a6531bd499440a18fd61b9c32b85630b4216a402780a0aa5341849d690b4a203434c891834d210d229688088a511463272880cca3114e340a865ce2f1cfa21c474250b9a172432c88084bd220d42e6a9490c3097242e2a94c4c3097643e2a93c5370cea1b1a07ac0ef01ea00c2a92c3c7078624daa91c30f0b2201727aac6ad0d72087a789cf550cfe3c4a82dd0dd20b60d9c875552183ce01f2a8fd0dd21ce19fc7e6457f8b52168c3d6920c885b01ac02480b2812f19c43938960812b10b42bf4001812a000404b533d844e4cf2a8ec1e7013e087aa8dc51927c54ec613182650e1a4ec2a8cc12925b3196496c551791c6237421e55158252216431155138cb61d5c35786b30c3e1c6412f539d8e4e4e72a51c2852945274e45589d2a4f71cbc93d539383ba4e4a4f6c6cd13d928563668a14a9f3204ca7c4ddb850a376aa54c181295151b61a4946ca28f1c848a353ad868a4eb296ac6dd25a94c9e3929326958f1d1c56354ef8f6e53baa88c7c7059150f63e9943ca86f1cd4a1b545990325162a2dc0c728b5509e0269426a61f07c498752fd8da24bf214ac27b0529208e02088228bf30f4c2fc52258d961c8491254f18dbe53c29d4c46f2751543e8c291c30c2654363e8885ea7ef188c310856b27ed4936339924c8c331c740678618983b16bc60e4c778b5e1cb463b537f810e4dfa563c6750a6e1bc446b86c6958b2b14563882b1619029e05387f8958b209c4148ac49f3b04347ce52898a6a14e4944550b8dbe1ccc7654ecd8a721e1c29b87810cb63b3430f55098a6a14e439a86610bdd2aa60718aa8a89f1cd43ac504b8a721e1c3c58675005e00ac1198ed7921e1c72766c12910ba187275dc309055d29c675d8ed714e2412c1748ecca89b513ca2648f18cea14dc47c88f10d8d541e0858f08aa0b0a2ca1783672895133e267871ca68319049a05385a8be0e0a849c1df0e564e120f4c8e303d13b5e75d8ed720be0b7c849550386165372a80c225152953dea7b894716021e42a7fc6e30d1d53f637886750a6e236c0f4c1e90d8d53ee23e843ca2cb2fec8b2923aa71b4e3412353858366088c9c254f986e220e2a7bcaf90f212c460fa86c6961f2bb429e8af4960f2c3c583853d162129ee0638a7a8b6f04742db861ea9eb51ac41a880f125d53ce2af872f0db614f40d7927d142a28fc51a923ca9e31ccc34754ef8d161562a76c51b18bd4bae3f492ea952b1b4454a54eb8f8e20543c85471819a2064a3845d980aa1ecc2ec54e9927a34325a4cc351862228c61b4b43969214045a154e7802a005c09d5395818e4e5244ec89d0f21539640f879094c709f453144938926109a698c06f015d34a66948d30a9c7006c082543f80a650faa70c17704e9537e0638338a9bb1ebca6dc053055d53660b583c9026d535e24294d58f9a0b4aa69c891084d53461139286a99f1ebc18894cd809a0abaa5bc305296d532e2e28bb2a9930244a63c96b137d52ce33f8bf4a9530c5c20a4dfb8f4a52ca6f3d4a90e8e1d0c68489411a21352e196832b1bb637ec16b4d299a52352c1748de69a530bac69454c58fa60b5a33ec03d0cf9530e2ce80b2a983084413954a5a94a0a626edc781059e00c2698cddb1a620bb471654bf8f9a0b5aa5ec06f00d60f9aa5dcc110a7a302a23cc479183152e62838caca8fb51f414c45c78b8e0a62a5bc7cd00de0b5aa5ac805064534a61778d28a96700fc14c54b18fa60b4a27dc4fb01ca52be8dd8a0ca95b01d416854a992761d1c3a194a8a957321c0868b369bef322c49e8c909bc3378471082dd1bed52a64a38d0aa9471f34a5154a780de0b528fcc06f05a1399e3e682d49c6701840484e2583ee02326cac13f00c2) (ReplayFast.packedGroup 6 0x557c16456cf92925b3ab68c06705ae1f342d356cf928e30faa63d4c7052934a6ab982d30f9a34a2b66c0cd0681318636a872518c24c9ab65c51d045a317c8aa86c528e2099ab64d46f0a7d5b1eab2838705555806141960105615b1602696c38f5e0ac219cc0cd06715b0633c867303a95afe2ee8386ad7b089c0ef850104995aeea178389183555f6237957cad73018401a813f01215ade3cc8a632d6b14fc50c89c4ad670c4cb58c217015d5abeb57838b2af20e02b57c0572aca0ac41c38775019a0f541a0536382963ad279ac01702693cb679a8f2c8c3318649b151f18dca47c20ddc23503755ab640d833e9b9737246e5871cad57126413856a99026203c26e56a78c3a18842b58130ad4b2324a7f88c2ad4700f411a80e4ad4311acaa25661817a03a2a30c06507320afa79acf3528c20d641ad8f5ea8c33cd47a8836528c13cd61b3836906ba3d1a796cf352cc23cb41b59460acc30d84b304f35a0c23cd41af9072a007400c7cf867f1ffd5a7e2879342ad3b206c19d51a3835a2a5a0dbd1a3036d4d6e51a919526b5181e2d7862f021e181c93792528337066c0e656998ce65a62b4dd13d2a7a5a6633b88c8a6ff19349bf56978fe602b4521569591c624dab09c29311c60d0440d892eaa27049ca89826d0e121c3430f86c304bd1a462d7862f021a1cbc06f8223048a584c4d689b1145e26243485693921224bab45c4852d155a462bd853ead1f030418f568d8992218ab45c3db2d130bd4168564d827a59343268ce0a8770894a1d5687903a0cf2b42c1af27495a0e0d78a96ad03251c647567f928e32eaa9cc1d90d8654e2b3ec4a115b559ee47188590a4224d2b3cc7ed0fce4532b3bca35232a58fa855c9b1215628ec34c8608966704348ca8a35049613f449a8841166554be316952eaa2709b4a8953998d964e629cec6cd273910b60ae842caa3b1bbca8e556d903a55b26a5c2851a9548f62af923ca8cb1caca324a558ce62952a08c02d28214e8631993a0978f0d4c5e354098c6a5022b3ac1dd23412ec63668bb0a52f1b4494b53018da24c02a79c62d29e55846b0885f0a6230ffc0ac4925a62224d2352c6a5124959ce3f985a6ace3119c44b88c8ac270434b098606acdf0a4c65d566d92124c4ab35c2ff082559a60d89146953718e408686d30c96157c52d8605146a2a6ab33c51b265d59963dc88c8acc70e1cab28380acc30d8c7974b2f965e021c61d565f8f6223227c2c5390a6a17da786cf0d02963e12b2ec6790cee10f2b24c8592c91596e4a38b8aacb3251c68656579282251c6885655927a2e2aa74d4e91a1d55062d89540aca7307c0888c2ea69719540c452c98c9e4d2a76fc6e31dbd467e045919e849728d48ca810d0496092435392c8aca3076c12548398f6a0a6c41c45b78cb216dab27c505195916d62da80d4ac9b19243278b4aac97448c863834b21cd592609486552c8f16c4310564593222872b21c2c72a4148de0868cb298bb1d1491b4703946a465438186ff18b959062a8868eac7f0434599cb330d4e1822b1ec10b26fd507642c941ca0ff089c83f563b8112160aa0ec5b10ca24caa302c9b1232a28ec52d941d0c09507e2d7935b821a3172855c9b1232a28ec52d941ea0ff042c9ad4ef79dee41fc16f90aaac73142411192bcac6f4e7c3fb563580b2168ab19c407031958c6273818cac5f06bc342562d835e3272b15c01b005a0732b14d139020916fe2df80968d2b1a3434a86e123a1589e1a89014833b0674b12c05703a953be02c94eea41f065490752cb8d1e4b2c3465607880e581ab11c289050a1252af9c42b2be5588624b8240ac3f088c0d693a485970b8c6c041f383e60b2ab0ec289050e135aaf6c65f2bd9571e3ee85af2b8d586e28d9154ac3301d416b56178c5a33da92cc7b30f623b2a0ffc1ff24b249c2b0ac051039d584e51e89b504894ef6319855f02224ef2b08c7b3106d583e14d83290705583632a8c4ea61b16bc986477d8efa20dab05c1df04994ef62828849277940f62af903c950b2a14263560980d600c25bdc1db03be2deab03c32907012a3606f853d15192fae5fa8beb0a7a2fc298cd3190be15816379823eac07177c98e55a9ab520922aecc51b2bb158063bc8030abff238c2908930abfb16c432a85f4abf71e6c14c55f98a364f5a3b1c4270ec60a62afbc7a7053157d606e823eabe7144c9eb55f1892e0b52ac5c53d2b164c6aaf7d3f501fd4c6e314931aab5b3504ad64a318b5e28c42e655ed81f2063a3abc6530ead57ae3758756abd3153ca8542cb91c60b2aaf3c1db13a5579630886c6abc72164ad649938d1e264c34655b58a7656d299bc10d0b5e4cdc11f55e18446076c36e91a0abbf26a451e55dd81be311493d55d986524ff2a5cc50b2971562eac595d8abb7262c52455c18b5e5702aecc6cf0e4e1a02aebc8e30a2e4cbaaeac7b30aa5574e2b186590afd5746088933aab9f47dc4b955cd94e2306a935c63f24d5567e373959eab9720742dc51638c5e458aae4d10b0b923d6aae3c55f13cd57161fc8b74ab87195c99555c18c5e1812adfc6b7125d56f63b9885e830f1b7c0c355bb8dce158c32b85a2ab730a9c1c1480b8a6e202aadbc98302ad56d60d294f0ab671b7c9fa956ea6e3195c2b186e726e2290aad8c7b30f521682ad7c7dd192d56b64718521126d))))) (q (q (q (ReplayFast.packedGroup 6 0x922ba1c1b327315d069cf87f8a66f088c06f862f266d5cfea0f899ea8170374a05573d916a22e46a0573b83624e922dcc8170b71546e092951aae731eb447e57378ee61f1c46488fcae6b1bb489e45bd8b7a246a8e9d1d313455cce36085a2ae631c64386865f0a9203dc2f8572f8dda16a2a0cc5df28315cb630a8860ac6f1ebcb1b557d8f7255f29dac8d7276a460ab48c7992d215cae11689090a3a1372b78c7c5100e0e9cb784433a3ca472c8cc87670865163e35d86af0d861ad49cf83170b1e1fe2b94c3150ff15c9e86090a1074a3e3a824d72720920b9c77b572785160bb477b57258a4a04bc49b87170e3618943618266ae47232c108818687730fdc42483b8ae434eacb8fc38103195c7603a83d105a159664a49658ae372b1c5825719827e07eab8bc6690a8a19aab8ac0c501fd5c4e4629034ae23201481c570f8cee10fab86cb5507f23232b85c3f9191d5c262008b4cae0f0634b82c3fd07fe2caa067c0cf02693ace790813f1d655c0e5878ae8ae0346dc07551ad8af651e20f4c74703d1079e0f391acadff0b5c106850ea94b0da43d094a48efb1dcc3be56fdaab24a62452c8a51a1a34044558ca0add31634038856eadc731ec5ff850118f145c636391712a191f263e4939f22f6156437187fe94df1fe43fb88db14dd5b76b6e913fa27e444c4329114adbb445c88e887b22414eb6b6e93af275a42bab6ed05920e60d2c82756cf8456097ab5dc7c7101a53daac9c30b2399551e018923f2a8d49a63959268a9cb18ecb3b54d984d24a42a5bc6f111ae07943a4826b243a1c1c385870d0d8e4c4c8f7825ea89709ac7ff542f8f221fdc48588b708624c82a10c25929b1492e18194bea403086c10586c6a3c3084c025831302ce5572008d573091600428eec7a106d251ca3abc7350ead45fe02581d4898b240427582250989449e3299646a0d3125c834510b80f60b5287ec95913b1433e37488d711f9422639991b92add41f607980fb006141ee0f8907984c2492c1335069ad2a238ca408494a07347742194d0b91ae24d2249c7610ed6124c14c4b8f87a21f3489b4b5f8cea19dc388871329c922ce3d188b2965f595c685893b1a112c5658a8b2f011602145af4b15962a2e3a81bc7ad0ab1408e2e085790a7d400e33f8caa9fff1bac3ae4fb18f42010c7d88a569fd71ea448e48b38cfe12c490088b29fb31e1441b4fcf8cfe12c490088ae9f87162c3ff4fbd8d66122c033476393aa46bc4f787629f7753a44a4893f1a153ed681988672061019e03382d700f21b1a7d8c9bf0cfe564a52bc45714ad3e7e0bd841483430f241e581a09f2f165cb744d8b991e322c4a28c8c852f362c14b4b39829217fc59c4f2b803e005c05941a191e61f2418c82c90341239e81082dd2011188e795862311ce114c2228fd89e573cac7cb9077089e41927cbc44708aa41a2795cfb11f6611247de48e78c463f5c2268fe48c47115c228844b21f9122600f8017015d068624488f3063212cc47983190ffe165c2ce82170426239c24488f30f920c6425681a128421ddc3fb41a18d82188c2f987c90d7a1adc35888dd0a3624a43ae81a08e731ce4a1749c198365aeca828739a8960dac1aa8f2a83431fdc3ba87af0f5611c4349844103421ce401393c291cf122447986b1063212cc10982171f9e239c2ce875d2d9d239e24488f306323f3c2cb84b313823f3c2ce94b707ce031c1438049091223cc3e483191f861dd43bb877911ce5b8c256851b0322110c19f8343063201244e094b707ce3f3c7e187ab0f5e1e4c054821703ee15c406380ff0b763e7c7da80471f2d3ed614c89bf246a14fc81b903910d6408a7cfcf9f1f6a3ffc80196da9f6b3ee47dd8fb49f3f3e7c7ff4fcf91e60c643ff4f9f808a3e7a7cbc0431f2d3f0e47987c90fed3e5e7e782dd1f852706024848911e61f2418c817322fe12cc25681f70426110cb7f834306f25bf43ff87f711ce15c42ce85970f261eac28d84710882009c0c891e1221627047cb907b210e3ee433f8fb7808a5b6a7cbcfb71f2e010c0238fe89f2f0a644db89bf239648d429f8f970ffa449a7dbcfcb219a5c0c86949c19f6e3fac14c89bf138248d44ae853f20f2219c8675079922e5b727f5cfb720f23eee43390892e023eea7dbcfeb20f201147db88691f7541e683e886920f13fae02180471fce21a47f5510bae0a442c7eed7070086011c7ee57079f660114836510ba2160a6483b8fb32e0241b2885c9bf246a14fc888886922155c167f19073221e448cb81c0432e0319fcb6d56ff82e61052b7ec893113211c2a5bc48d296d45fe0b9804922fd5bee10e859f016d06e60cb81b88b3323ec2cc87fe884b224421254c78076531c04856f981821ff4b7bc11513022762b7ac01f002e0b5419582aeade71e6c14b56f1857e002419156efa832505c2d156ed8e36099ab75c26d27955ba63d687faadcf198c96156e584de4872902c6db24095b8e377880b0062027c2d156e18452097a4f3c86d13cd56de08696772b6d29060d88a4125f9507e51a91950446507a518c72f030e542c0d2853b146208e2a89c65b2a255b7e0f38269023e097ab6ec35108192b0e0cb867f112206e456188b0adb706e4b228542836b065c0da56d98aca169ab6bc6ed0dd219b2b6ac021004e04d2a74d4e91a0d5b3eb678c32ada7) (q (ReplayFast.packedGroup 6 0x235c49889350e16210493196e7270e2bd204bc901012e2ad69318af4955f076ca954a9d844e2bc4bec810d155e2ab40ed863b269a26c451d898922a62a72557d7d9044e0074017802b004a2abc58681db269a498c55a89ad161213ac39881af27055f6657686e90e6a5f645534a9d95d2157c043860910ea0562352c9b5153a26c451d88450a0e1a9430457d98cc21d5299ec72d0ce214f4366933d2f2f28b451f85cb12261a02984c7870f161e3c3c0877929ed355639a921c968704f439e85bb0b5e1cbc93d80df01fe267c6aa8a4c8d3f1cf44b0869f168518ae3159308a4c714d400e802f29e25e5ca854eb784463adc931577791b65ddabebc6e3117a1a4abcac29325be5e52beac8bd2f671b94bd957778e861ba4a9356c586225b12bbad7752eed5f4e46d874903e2549a4e1c6cd1156270aa01c22328064d1a387c7130e1e1b1abe5d7cb1a1d57d627395f4afa333f44248c90af9f022c94657cd821a260c92951658e4a4592be5c9431a215f263d88790af8f0f1489b57c5a3ce3b42be1c7970af612c29c3cc7717b24e1c5bf4c778abe14f463b53878ce21cb42d7873d035e53cc6058cbf04464e1c56056718f7259c2be0c25907aa2dc2bdfc36d1d755ef618696a0af77177c07f484d900e2132bdcc6530eb5478e36691e327393a3e0a08e8ea7f75a8447e4bbd81864fec9f54bbb97762ef45dfc53d177d3cd60ea80151e69173651985cca7cf4f9c15857b79d820b8c82357b58e3217babd9c1c90d255ec645e8186af5f3b6407257ad879a1042bd2ca2d0ba150260f2826104be0494294513b80a244ec0e753778abe2114086937726991bf6a0489530dfa4d32b9fc2232e7e48e28efc6db23bd4c0e2919550a40b043431a855f03b64c0c90253378e5a16bc317941f01be4cdc51697a4af57196c7ff53a7a8264e9a923c72b248d5ea63759436af4f096409b569fa4165a7a04ac6cd0a7a18a42af8094abb706bc043939d2bb650e2bccc22302165e62bd2c9170ba14ca6994891aaf47006cb15956eaf43470ca8587ad0b221fe28a3c1b3228d5e7e11193271142091a751cea303f54aa602592a8af3b030c897579b8e4a088c98a925ea79b4f3451c533bab1e18b4353933aad2300ecb48579987f2037cad45797917a0732bcac025005e07d4a93469b91561a6a937c0870abe043c31a815924de1822bc9c6cd0d095e461228a5b2f1f1a743a6578d8cbe17d29b2c8d71a164d94498578b88024352bc4d0911f060e94857578791fa50d453857858d8e5e0e8f78266af0326cc47e508fa116424425e908eaeff0f74a58455580b21552b42c2230da25a12bbcc6d727255db639884f1234526864d08c5a9407280c4fd8476adef088c94949ed811606bc4f656db8f5623043bf87faad07021494656278e565a0a9d9c72f266d4e9611193a48d3706c49d992fc88f71a6c23d53098e461d32425c84b0c0d4b064069298a3ff1644b94501d84b6032cb538136a033177c96050178486044a7e7c7ad26113e8e06083ad0bfe5bdc1934eb1878e5282458c17b1d6122be45788b106960d54b13882106865ddc815976d20413ac62ef810295871b1c2469582950f09fc06080611295287633f879f032e2b0c41696da91d70d0c20748b3890a52c2457c8b106960d54b1388212eee408418388212c4e5ddc78f805311620d541a590210f3e0d0c15594dd2aae110c8179035143a3e9c022845f204e2244457857111d63f3a457c8eb1122011433f879f116622bc2bd8a871d6a256c0b981b903ee02da459c045105222ca50ec34300a63ac2458d62710420d0c7fb8a1d0ae2406480b8f1f202a014c1b09011060e22c415584691f4522c602288b0896301142585019ac4e3fdc1a191b1060e5dfa50ed6271fee5dfc18396271fee20841a18a1d2032537478f4a1dac4e3fdc1a18a1d2027015c758c46905552876bbc8eb12c4e3fdc1a191b1202e15ec01d977f10423e8c78f88b1a362405c3cf80532aae0aac80e84430cfe12c450e91ff202a2464458889108be404abbcd7792eff40441b09014aef3589c7fb8343009a20841848f1f02e65de20dec41d008a19fc0de577d80da0834057577b803e03f2bbccf2b01f947ae17f91eaaed70c5447b84b4a9a7065ca6945eb818617aa78fd76b1e463c7c1aa8f28aeef3fdc80083551ff95dd6bba962786ce589abbad01b069a40c275dc04d1d755dce36088fcaee300d42e1969096b7170c0a68b5aaedf5dbc7fb836520295dbe1a9834f1ff95db618391b0aed75dac80d835320615dae1b5835720295da61a49014aecf3c8c1a38f1eac8b0d0c08141bdac8a06f2b02c67f008a46a60cb8891089e46a29adc983130a4d6c4aa9604a6eb1b9c32b937526554d269a48294aecb4c3c38d8106aec74afc36357618abe18d430449e193c228f2bafd75b1c5d5d76435887d1d015d6e70f89191c6949f60d7927caeb3235c62f575783b64a5a0e5c7330dbe22f4a85973903955d560ed822323415d4e47e9751a5d612aab17c72b2c5d5d3e3809396a7ab2164492d3d5124951960d786d128c95d3606f87330dbe49ec4d1919b03f6069484495b31d253b7e45e8edeae97007c07f57498e6a194c2f857478e5606bc11d51638e5e037c8b152dd91ae4b7a942c087250a4b720e1c1c30d193ffe1378ffea3e322f48f857458a1a) (ReplayFast.packedGroup 6 0x5ff438386ad26a60d946ae9803165e1d542f2954eb00706349a983651aba1c4cbfe86b7125e24c41e597bd0822600c70958078eb260160c18754b00705ec4428e10989719dc3398c4ab003085c6dd57fdaffa381abffc67f1b3d5ff6705835903195f86a3082bf2fc235f2bfdc6770cea1ea49aa57f990ea385abfbc80d10bd5fd60c18dbaac0715c42bd857d1c1e580c70857f380c2051404840018ce6015481b90190ae238440a88000afe30144b6057ed82e236eabf0c259071a149abd4c13f029635f46dd852f1c0d5086a108dbaac13012433a867901865822a22c66716ba3842a10c6730cf2083c0e7535386ce0d3470a514b8ce619e4b0a50b58bfe526c4e5898102293cee1a38f5e9cd739ac85a8f3b06aa3d1a85ac36b06ae42ba735cf51216a0d4c8714c7586b60d8c6f44c03a3a255f47654b3d8b9239aa494c7730eea21722adc5c51cdd14be12c816b079250843a28c0313f2183cbd4852f0a4e2424b4986b70ab6511438e875104e9156e12c816b04ea008c12c83c92f5214bc0b58c0313f2149cb4986b7121224a447494210c1e2cf4a9687450ea2194c32b855b0822104c26784cb2fe209c410884a32ade31d259ec025005604c2494cc0304b205ac1e48271082612a4bf08929093a14ba494c259079250843a2861302d609d43a886b704e21bac30786c526a6452c20984110cae194c4fc952d09fa5fb449494450996008c01297f10422128c9658b3d118a188abf8c37b053e207c90857e184b205ac1e48c0313f25ea429796930a4d5ea612c83c902d609c424e8412980705ac12c8271180609640b594210e8a09d4bd486eb0eaa1c243859799125e186c90057998d8224b430e4ca98c8e5e625adc57916b5185e3a286b50c2e1c7263ac8c50c465fba601c259079214bc0b5849d14e52f2e672853d1a052cf65e597e1195231d459e979918055fbe65089431945156e03980770ab65fb2472c85d097e2392463c7ab118d5fb68b0860f0ea95ea638986b70e0e05ac12c827104ea1bac1e4892f13f21d52b9cc65304e94d4e26786c72297452c29351dbaf5209c27a5c73528d5134640383a71b02476c19144cf89a2133a758c2fd1d613c4e7898f4aa66708b49a945538aa64cccb9c57d987fe5f62be0c57b0a81240e06181630c2a01d44814fbd8d8a3ef2b7cc3ad2df1529601f94a496730e8459c41bb807a06eab5bc03b2d6d4e862af93a0a7bf011c9ef4d95806a3652b92c3472e49590e06697c0ac0b1e8cb0240958e4e025204ec09d2c8549f6368927ca1131b7c84450238f3e408ab59c17d2d65482e3d3920aafcb0d2cbf2522786ea489a459c3dd1165534e22794d2af7b2034768541982c65062ac0c15d2b0158be368962eadf70c64b7d44b18f4612c2a6bc30329ad5a361eb968c83e714840f94ecd9d9a025aae5c04d2f79540e1bc9502a87f0dfca1f40d381a6572ab43c0d32d0d4a26944809683ff1b6c0ff523d8e4e48f2ac4c73d2b11548e18c9522a7431b349d04ed78cea3b5aad9c7332b65482e02385429143228493d45318a620b6403c920a8b971c942e557eb8446502abf4cf2d2fcf0e2c0c64979900a02fc50b92351442472c53b8979064a20bc27580eaa7bf1e9c9ef82949d6301bc758548187be5202bf2c393018252d2bf1d7e3276e4772bf1c03f0b8a050c07457e19952191c59e56418e6e5902a27c667289e19aabefc35b03195f763d09476a1b34364830844b1fa5029637780a5043d52361ec948ca4af1ddc92b5725872a201c25e83209de3450c3628ef0ac1f1014b074b0990b25c9237ac52510b204bc492447b89c61064280822703be468c9d286f508f5025e5848096af67227c45197b316a12aa606e8aa8afb71bac13857d981ba055abe9c6c525bd5e4646781dd14955af6765846f0d1d56167968c1aa0f314d400e802f039a56143494b058a3a08b4a7686c520f1025e04b97912d7a2c12bc8c93b1601025e04b8ae0ad7b2bf43c3878111ae5af4b49424984460922ba2c8af20495c6e37685a6ad7b53b442f567382225d12938c7e124e1577639b94feaa57235ca765509a40209caa82d01b201a0e941c78f7902c240929c3c5350a721e1c3bc86612a121cd49c385f0a6db076c111936ca9fb19fc7f153bd90825d829d4c725044618e408690ab2cee5e429c3c0f9106d4e0e06f9746a1170adc1f7908aa67b0c3cabf53158dde07a2985c26d278d4a1e043928c9aab1cbcaee47e388021f8a5a1d4f12752542a586c2272779025e04b8afd1613250c5804af18a46041c0f896ec949f021c52786ed15d1293e29a853700fe021cb398ae892070f7c09a4739831a1a7ea8287388b974c549a34097a6122bc439e80970d3e2a9c585826f15da2c042d7862d104e2acc48082250b96232c57a45cb8e5a19c45278a330b9614f49e58ae88d3f0074015869f157607941358ab32e3608944818b0109d62c245a18aec96131a7c55d86a584d6355234fcb010e8653f456e810d2d7a26c451d89ad044e24043528aed0b5e18bc396869e8d4b24043a194fd15ba0434b5e86750a6e1cd431d86a52e361b149009182812f025c3748abb155a5f4c9318ab315ba2bd40ee81af16022a768e98ac0812f2bc404b8a9c955f18a499e409796021cf411385af155a24043968aaf154e025c4d68243096e4c2c9438b0509fa))) (q (ReplayFast.packedGroup 6 0x519c70780470f4e382c2288299137e48d48dd839d0e221c1c2a186311aba17c411a85c31642193429f46318e221c1c024837d018617bc07f45438c4e383c1a187110d6a1c1c6be861f0a8635741be8e150bde170429f85712889150e0a180bd2d450e761ce8dbb05164d4c000817d07010e76bf68000870b00043d4839d2fda00049a9828b070a05f46dd439d8f5638643d48e15000219cca338e0f0f4e011c18c935306860e742ce80b71e56084c6cf8a570cfe26fc91a88230a8635742dd93d8873b1eac70c87a91c2a1dec000867328ce383c18c935306860a2c1ce8d7d2c120e148f08dbb1b3e085c7d88571016d0e76000867328ce383c3d487ab0e0e1c442f78e151c2217041ce8e1906324d4c1a181431aba36ec10b914b016e367c2b88fb0873b386470a8e0b12322d92000c001103e4d42000c81f23fe3844696937d1afa051c03086b50e22187c0008e07073a0c5453c8039301a2cb459889bf0c62565240fd1ff1c2234b49be8d7d028e018401c88690ae2207ca64980c903f0e7435686b523fe21a42d187ad26a6000470384070e224df430f83151a5a1c4c33b86730d6e0b7c6f787cd29ae528c16a8931002a21849068831103d21a69a980011c0e101c8ff8e111a5a4df46be814700c21ad4388861f073a0d0c38986b72a4a383c2bc94c705be37bca6b91eb12621ea44308e1510d2385aa92c39d0002381c18a87ff11ee38643d2937d1afa34b401c86730f5a40dc8f5972900b237bc3e38d9f05be385c22b8296a6fb000470397fd1a5a0e740008e070d1237bc16f8039301a26dc8f2980b1de947fe0008e07073a0c54696803923fe05bc3448def05be60344db91e53016104a8ffcd2d1afa01841ce80011c0e0c5453c803926a60d0c38a87110d6a1ae49be841326a236ecc0689bf12d647fc70795250ae219b433586250796099cb9c552580721c5438886b50d72024c9ef81f70b7609dc3348267079618928ffc7110d6a16443d691ff0cd61f1c312537d80025fd470353519a5a0004703839d062a5494209439d94f234b401c8e1305da60344df896b073a04f49a885710afa580c0438e111aba3654c048d7d1c2a219433586151c2d4d46709937d1c224d44bfcc86d1c2d4df61ce8d2d0002381c9a9814d1aba0df443d8e14a6a3384c1ce813d1a5a00e4176980d137e25ac53c93511afa01840498dbb03ee09e29a8ce13073a04f469682ed14f24d4c14586b50d5a18549ed866b302a169c2ee8388873b34b401c82ed301a26fc4b591bb0002381c53c935306860e74708886d1c2e4d44048806100c635f46f782fb0fa65f1a9a8cd2d0ae2580c6ae93510b7603a405e8d7d02de4df29a8c5712fea19b21cec57d012201840318d7d1bde0beca40886f1c2d00061ce8e11000221dc70b4001873a384400088891c250006696839d1c22054401c82e9301a26fc4b586730f8e0004bfd8285003637bc03180910ae215e481b8e0e800334b41ce8e1100720ba4c0689bf12d648d41f68a7926a60a2c33986b50d5a38541c290231c1e1eb402a80010ab215fc0fb80f904f236ea1cecd2d00720ba4c0689b913ca0fb49a9828b26a2600c70997f90f8e603c6be8145302237bc142839d2ff60e12c08d35306860e64201580fa6a25fe42b88a790c2a603c33557f99a5a0fb49a898031c2615c4c088e16a6a334b401c82e9301a26fc4b583ed26a60a2cbf98d7d302e35741c2814b0122018c6f793512ff1605e69682e9007260344df896b2fe635f453c8163302a4f6cbfc5815a6a60d0cc0c5803a6a60a2cb019809070929e6696980314f2384cc09c8871c0d603e0b68dba94f3381cc07803905d260344db91e5302a604c70b82cb1bde0c0cc0b866314f235740a58b2a94f300e4174980d136e4794c098e17059637bc18187cd137e25acbf98d7d00ea0a14c0786750cf2030c018805114f2367ac0bce0700720ba4c0689b723ca0b2c6f787cd06064d4c1458d430705604e1748039301a26fc4b597f31afa603c91a935306861f1c30a98171bde018c0488093027a052c0fb8d5d2296367c53c9813288a60662dd85df27be383ac09c6770ce61fc43f985911c1e12c44608e1894f300e4174980d137e48d4c0985911c1e12c453c8e18b0270ba401c980d137e25acbf99812b02f0c0ca4058158ae26052c09cd7d3026179433386152ff1605670398111c2e1f1cc0a8d432ff6566c14484a511ee382470c844d15a560567039813910238521ced35306860c0c48188b31afa38341ce8402b02300e4174980d136e47941658def06061f346a1886b1c290b2e1cd82cab01f1c1c3568754b00734b49a9980305b60c5420282fb1c2637bc0318039301a26fc4b593530e261adc38386ad0eaa21e44368e151c2e0df46ae98092d7202446be97a912625cb2c04c6730ae215ec70785dd2ba9600e6969803301160369a9834322620a443d2879b088638646258e12b0170e341e683c51c2e36046f7580988264d4ca928b2b301235741be8e0b1c2a245c61b58098e261adcbd4813f1c1a24c46be83cd1c2e248c61c58078f8e5feaa92d3530e261adc17682df1c2637bc3449525078e0f0c6be8e171c1a248c4338e1506fa357409f8b58b0071c1c3569806ac0719ccb014c6d8cfe172463657fd82d636eab5bc4b729a54d4e9a98e0aaa9f15ecb5b5353831a) (q (ReplayFast.packedGroup 6 0x38541ce8e071c160d8414e80011bae117c70487130e2a137c0c6829b154238341538009050634b453c8e13186e0b8c6f787cd11662d7a550c4b9199529e6696839d1c0e00046eb87db05de580c5988c3c94af367c004829d1c1600046eb87150e2619cc1bf943f0bb2383c22f846b061a0c3c70484df1c3234b47098b312c0a19fc2bd9631199d25a670580011bae25a40044991a3e629b24b4d43f122e3852434c39d1c0e382c00480011bae50fc70a83611232063433996051c1e4acc07c8b2308022e9a3f5c9152c09150e14d818c87370b2c1cd82e3245500261ce8e071c1635741af829d0002375c004829f854a0632004c6730cf200240e7829e85830594aae429f9c1635746cf8235053a0e7470380011bae19cc2358e19053e383c8e782c128ce164c2a18e12858319cc0008dd71c16367c38a8d5d046a0a7422f8e090e26137c2358e19053e383c95985bb239e22440cb8281007a00241ce8e0706be110c1418d2d029603b44b9896f13de109c21284b908e638343f582c11b751fae1ce8e071aba34b40a58d7d00c202f44a58aa10cbe0622160c6750cf20964138811b0a4d0a7e33f8bde80130e747038e0b1aba0d7c14e84430002375c38a87130d721ab40fb829f1b3e00f411a845f08d6126470484df1c32065c0da8891131a26440ca897512d2109c50784b91afa3834c008d2d043e052c12c96a30a4e00241ed808d05c637ba14fc0011bae11a414ec6790cee1c4c38a829d14ae137a14ece0b0cee19e421f8e09053a383425c829f164234b40008dd700a62d947098b312c0632fa14fc6790002375c33996251aba382c33b8679087e382414e8e0d0972367c11a844717850a7633b8679087e3824705839d1c0e00046eb829f08e61fac6ae835f090a37bc160804d00ae34b46cf82e3046a111c5d5829d17390b066ae839d1c0e00046eb96c716ca0c347098d2d029600d416047eb8002375c9cd8e1500a60e747038b6510fa384a14fc6770cf210fc7048e0b0002375c33987eb1aba014c14f8447089221a46cf8b151c310a7e33b8679087e38243f58d5d164234b40008dd700a6382c1ce8e0716ca384c177829f14f12d9618796c2853f34b41ce8e070002375c9cd8e1506c2384cb018b3118920a7cb4c8ca712323862598c6730d6a1ab42d385a90bbe4aca590ce0b0002375c9cd8b211c2a382c0008dd70ce60c34ae58385240e38646cf8e0f1232400a590c0011bae0c3443447eb873a00046eb80d70fd634b4026830d2d8d1fae06b86770cf210fc7048e0b073a00046eb87eb1bde2c8417a8b3100ae598c8094b318002375c17a839d1c0e382c1af80d71b3e08d45d58b9d2cc60bbc00a94bf1c252cb633986792c492c860008dd705ea21a23f5c035073a381c0a58e0b01ae19dc33c843f1c1200046eb86730fd6111c22488691b3e386402b8b1583a612a49b747eb873a381c171807f0002375c33986b50d5a1fac58a92b3239e45acb5f85a8962b384c3e1839d1c0e0b8c0318e0f0af602444b18dbb23ca5f8253cce1300fe00046eb86b50d5a481c70785a70af6308a3f5c0011bae19cc3d787eb061e312cabf8e0f184a5ffc70c47eb873a00046eb82830cee19d433992b3239e45ac90387eb10620e1a160c39d1c0e0b8c03180011bae19cc16089cb12d602442b8857b239e383a1cec0011bae0c1c1ce4a678ae2473a1cec0011bae1c5438986770cf20e7422f843f14af10f4318c47d09b90e760008dd70c620dec70a8e0b06f235741ce8d2d0e2a1c4c38886730e0e382426f8a5708d211ac6cf8e19046a24645eb96050972383c70692b3239e5ea42fa865f1645295e0008dd70c62382c704886906f638541bc8d5d0e221c1c9038e0f0bee172464c48698002375c22384491b3e55f470c46318002375c318919d00020c1c6eb46318002375c70c8631060e00048098dd68c6300046eb87150e2619cc6cf83072362383c33f86311c265374ac98d5d08be382c70484df046a58145ea84e9176918c66cf80011bae0c1c8d88e0f0cfe0e7469680370ce61ad435c86ad0fb615ec2d38c6b0c6207dc10f88691aba014ca1f82ab1c2a110c22f8a1d1c1121a63398c6b0e221c1c06b88691a2a17c40c1841490d3038c5f446318d6a1ab41ce87db0b4e34b4707857b0e2219cc3838b151b7605dc0c18d5d1c2217c42e18d14873b00046eb804d06121c5438986732d4238641c28d9f073a3aeca1391b10f6a117c7078e151c16382426f867f12325814b188cd6873b00046eb83851b3e013418496a11c321c44339870706f20dec6ae8e0b1c2a246411a8bf50cfe383c95991cf0b2617d21c2c04d0ce619e4234821303a50006000839d1b3d00066dd86311afa010c1c28e13000221a4189817d14ae37bc17087c300ca60344db91e514ce0afa52bc001070a384c75897f890d3000410b86311afa010c1c28e1326a60a2c703838105d601240b8980d136e479440f8def060234c240fc7c328c118c61c28e133026000414593530c620e14709831308260f34bfc463182ce05741c04543911238421c2c39d070a367a1cec001009650821c2c39d00020c641c28e110b3a600405b4385873a0e14000867328ce383c9a9828b0cee150c70383810c6235f40a48b510cfe386447b88c08c630004024839d06326004aae45438c4e4d4c1a180010ce6) (ReplayFast.packedGroup 6 0x313233ecd891cc219f417295cf103d21a611a88691b0612e423a8bcc90d30e5c11a803d06be283c4ba91bb09aa27a427a922f09720b9471f44259c6e396c6d28e4f1c8e36142128df49073206414386770cea1f4c1e98791054e50a2212c19708ea0b9440f91c708491dbe33b86750f8e1da63d787908ec336bc43e8db08cfb391c6d4867d1b11171e11a84f48ab736c42e48daa88470d6c1af8dde873b19dc33a9360856b57ec14c87a51d050a7601f803d1b3501a62e1855a8017108c14e800b06920c741f680d71b4638dc11a80691c7a0ad40c683810506601c4448e3e856b38f406b87110e0e39041c385f5299501a600584431b460a7471b8a7f1c7208d401e8349017e0c741f680d7056a5a8c4b98069236a368c18e839d0b8e197c2dd85dd1c76107472287b10ec238fcb488d3302fe36fa3b0c7c70fea12946a145c7863a0fb42e38e3f300e0a0c1c095748b8f47dc8d784430b8e57ec6ee45c7901a19dc33a82830f6a20e43c887d31be60e3c172881f17360f846c1439d901a0fb433b867516322a7c1c0829b054e601c3c88b171c7e1f4c1728df2856b04f40a08d831b7e0f8412c89f8853b0e7415a800b069202fc2118e431b4638dc6f9829d007a08d44ea89d923ee46ec16596a3141e34cc6df813d1b0610860358008856b108415a800b069202fc221803d1c6e117c2318e591bbe396c14e87a50b8d109e2338e5a8843002c1a480bf0886368c6d9829d08be118c4ea8d9b1b6a46bc6fd42b58016109c3e682b51b6621c46d7432588be366a15ac44314fe0ad425b8325084221c471f43258cee19e43b742b5846a00f41a480bf063a110c38a871309ea0ad45478a09140e283426f842b071a0e541c991af239646ec6c983252d4652b43b0814b0532353c17b8dea884f1c54005831d08861c4c2138769096e137c2158a8f071a0e541c982d900ea364a3b4c44314fe19dc33c8769072a1dbe72195551cc91da611a844314fe00f41a480bf063a0fb406b84211c8638e414e89d923765a8c507814b1b0634cc1ed8ba90d560e02213c00b1b46108e18e83ed01ae117cb9044218cee19e423f844080d30e1c0c6400b80d212f438a80d70e260c7420b84df056a0d241f6800b1b3a0a1421087d30cee19d40c69721054e4d541c3442180d212f438a8713063a105c26f82b507bf21d46d9429f87be0a7a15ac349017e0c741f680d7088608d45d7838105362e7c54783f52d460466a5784f4801701a425e8443071e2a3c221834900d212f405f838f063e27544f791f7001611d423989d913020ad43898715063a105c26f83ed1b5204646d982cb1a46366410b84211aea0f9c213442184b205941384119888601a425e838f069202fc18f89d513de47dc005847301ae046409e814b0282348c6ba8d99042e46fa005c4210846002c3b482c2823312f41c7831f13b226043898715063a105c26f83ed0cee19d408c8d7500ca044c121852b0a4e06341c082a715be350208cc7130e2a0c7420b84df097a0fb433a867907c2310c5648b350a4e0e04152811880d301a4145839d863a0fb406b838107391db64438d8e8ed71f4c1ee82d88ecf19dc33a93568d570bdca53452d84b209ca1c8c2590a5901a61a480bf07221aac0348807053a27544ec91bb069202fc18e827f07da035c221867308d60bd46d28e5b007a065c3b38e49256646c42dd838701d217740a78e4a8ecf22444f785330f4625648d287bf152101a603484c305ea391c4598e588ec71db419146ab872201a426184b71bc61aaca6b88871bc91aae6f18485069202fc1c683dd07b637ac6bc829d028227644c085610a56090c089805f249619be4388de48ac31c4cadf43918722377a249c2e51bc90e4603484c3096e0d2405f844308d636946fa8e5b032e0e3c1c88473092e126c21289571392275ca5a829d28da395472c87672a220af41728e4e872337d41c78e47069202fc18e83ed0722210414e89d513b247dc4c082cb1a6e370c026830d042e0b041f38d85084f149c0a08065202d0e46141831d07da035c72c839d070e0a86c0388871c9d0786153818c80d30d2405f806903c2377c2358da51bea396c1c794d324360c7a0f0c349017e110c01f81e1032e3692034c069069202fc2218da5007a065c0f08dde853f1f4cb10913683c3124c3b1832480d336941a480bf04fe00f40cb806913e6255c4eb8325063e1db41c6839112b2017cb4484851c8d01a60cb803d082e0d2405f831d04fe035c22194d3084e29b43b7876b11a20c944ea801300be0a7c17a810901ae0c74239805f0542078414283490e2a1c4c33a86790d6e52fc16883db126e1384034811b0256158469b866f199915860a58561165119be28195cb1cd115860a582ef164a2cfc730406980be0ad433786730d5a016c152804d2da2306c62b8c5918a61cfc04186cd0ac201a4355429f850a1c5438886750cf2035414f803085430a1438a87110cea19e43e9824105ae0354150439d8692063214ec395293d0026026830d2d6100060008dd7053a11a44348d9f00120a74705839d1c0e00046eb87150e2619cc4b4829b031a0d842748e150bb2383c22f846b09be386452bc67f198925a64b4886994f200046eb829d073a381c7058a571c2a0d84235818d0536386422f8e091b3e19cc6818869035e60045c54a7994ae)))) (q (q (ReplayFast.packedGroup 6 0xb5c037876706561db411a84f989f2377a195c6770cf20ca419590448edb2eb45db850b17211d9e6f182e91a790ad60058001054248cc06b83ed0656126c15a835f031913e61748d3686570a1c33b8675065a5f241c542b58cee19cc6ef82eb2322393a150c1b505b6002c000828701ae1c44339870705420e5c15a84f90d561d9c19596f523621ee42fb8e551cb639241b18c6c89f30ad469b82b508d6002c00082a1072e06d416d82ef007a035c72a8e5b1c9e117c5c784251c6e36147248281032e02f403085330cfe252c50b8822856b002c00082a1036a0b6c08c84f908d608d41af8397050e19dc33a81e10f225bd43b38d4f1a9a354415a8919065a44dc5e083a11a411d9e33a8679009a52622fcc9191d0513e61cb82db05de11ac11a835f007a035c27c8e8308be2e3c2128e451b2e39cc1408197017a018450785331db113e606b8325171e109411a867308be13e47208e3b123252ca27cc235007a0a040cb87eb06be39bc6c68919017a01845078ab71db1109638886730e0e4acc8e785910be90c961928e80872f0a1c33b867510261ed43c842a1836a0b6c08c800b000219cc3e682a105de3a042358e831c9e0d7c11a832506ea46c45da867f1cd90c964358e7c85431f340da82db0232002c00082a11a9e352469b835f046a11ac6a882b506ea21946a642b58ce646c45da867f1a7d0a863e6877305b60464005800107da0134157837521961f3414fc1192eb906d616d8119001600042218db3036a0a7c3b987cd1b5e0bbc691804d055e0dd44328db0853f110c0058001036a0a2c08c8db305b60a1c33b8675053e348c17783251b5e11ac6d18b8f0f5e36d46d28d750f220d7c1d088131b6224640c68331065a535c64084b91b510a7e14380d70e2a1c4c38886750cf21adc35c8707009a1aac037803107a20f3c19a832b2dea24dc1338da923621ed46d8855b0bee0d8c62a8bfd0a0e31ba0dac2db050e19dc33a8673053a366c1ad82eb05d236bc6918b8f0f9a519c6ba8dab017a05043d38299137e46ec074855b032b204c93241198016000408c81951b3606d416d82dd05d2367469187d303770f4ca5341b58016000408c829d032a366c1ad81b51aea0a1c1f680d708861c4c35b8291137227942fc8d9d0fa60f4c0dd84f9065e0e2c3b388e508e25a3449841b5823206540058001050e0fb4a3880d70716601c0da41958232002c0008195053e0a1c1f6947101ae0a841c5429f801600041438119032a51c4a4683ed01ae0e2c14f9807096e0d0c1ec829d046a0ad421283971771109621287730232002c000828707da51c406b948d0716601c14e8343096e0a7c15a8493088613d450491af28fe378c2648471113e1db2249c2dd09251db61a184430cee19cc5d0947f094a23046f644258016000414383ed28e2046406b838b300e0f6406687671ace11c430a968d1cbe222473042b588860ad46ea82910eda26f215ac2db2902207a0cac119001600040ca835f046a10943b782db056a35e46bd82e90fa60f4ca538d20856b046414e800b00020fb406b8443017a05045078973235e0ad41c581bb1baa529470042b585b60a1cc0382b50ece1f4c40fcdd505d637fa15ac44308e20ad46ea847f28791dbe212835f02320a74005800108861dbc507897312ea46bc26a947f1baa13e425b84f48edf110c6bc8d7b052213e44de84b70edb135427a442586be04640058001050e0fb406b84250016000408c829d06be0a1c3b7844305ba0a444dc89e50bf21db23b7c35f07da035c6bc8a0f12e647dc2128de50cfb0b9440f4425b00e5f9a0cac119053a06542128ddf0686110c16e8291137227946c285f9873248ba212c19502320a74005800107da035c21244f98fa60f4c431801f292e0b52212c34310320a1c22186770cea377c6fa838b0fa60f4cc0387910ece393c15a87b308e2396c4df8e4908fe48d4be182d3060234da0ddc7d307a64dec2fc801f2be1065608c97df1bbd0466005800110320a1c3b7845f08d604641eb8761032a38dc72d8da51c9e37d41408197007a0b943e181bb1b0a02f41cc806528c227148e2894f29a62af425b829b285106ee01e828710321dbc72786750ce619e40669471291a0a9425b803129a6017c03589f31a6e48d44b5814b2f8602445338e48832b04640058001084a065414388190ede06d64438dae832b0d7c1eb846b08be0a1c40c876f046a06540da818d06ea0a6c0dd82e51cfa363c48c8399178106ee5cd8ba7073224646c841b59b2e3a0c1cc82e517520a6c5cd4195846a0a1c40c876f088651c4a468375053612dc0ca8e871d060b9448b8ba6832b08d40ca8e3f1c820b94a414195846a00f41af80d70e2219cc383819729a627cc0ca895b140e06d40dd84f903ee19fc48c8dcf1cde096495991cf2f1a09c2212c35f02321d84005800107ae11ac22f84431c0a36746f98235084a51c4a468375096e3804a698919241d109611a835f084a12dc33e476185ea22ca33ec03d1c0a37cc6bd94d3141e13ee8dd89f2884b08d401e835f088620e4a1488631c0a35ec1ba80bb0282380448c84fa823311ac22f800b00020a1c40c876f08861c5438986b70d72136ca468839092a10941af867d1bf236746f98d7b007a08d425c8119141d19f61af87130e2a136c33e88690ec2368c1ba84b908ea) (q (ReplayFast.packedGroup 6 0x1a7c0f884ff1975280eb73826d19ca2c3460b49ef93ca328c27181ad03ee1c2c0e889ef2dce280c1368d0319ca305c7ef81db0cc24a5c6784a038e1607dc0e88ca309c606b48c189c893df328c0fb81d1044a138c0d68aff1602340c5ab89c90e562a5444f928d219e021cb3c8ce493cb189c65184e3138206b40fb870b1a124b4c8e181d1139323144528fe49383328c4e0892b0e3627240ec81db04ce305a4e0c9c103b227268b389091995270648489c11392459466549c98c6e33ea4e0c9c1124e242430d870f139227948b381db13de049c60b49ef8c9225245b086ed16cd27963248cd10dda252466c49c982122fec8b28a5b168e4654093928f18112706084890512121c2c4e488590c2a193c5fd916514ca2b945718c811316319c1fc97d902ae063406b80df1382334a4e4c8410c9e1b5c0d6890917f6459452d8a5f19aa28d48cd86090d4e07f24e0c833255d26f600c80b290e31414654469f8e161ba43aa918311ae241c38987471a163e2c12a86152a1a1b1a298c13f1d910e5e287853083e7127c46b8909120a241c38d87130e161d1c0f985230a42121413982710dd25ddc3aa96e70e1e05fc0c181790cb619841cb869f10e207343b488fd0ede29c2438c015002e15bc1a0939f2abe0e1cbc3469f8d3e005400b856f06824e7caaf838711fa50d44e0469f839a4b2c3b4855311fa1dbcb52946310e10e5e01080270032068c2b7834103a2300c9cf955f2cc61a7cae641f38e261d1c24a84f5072e09cc0f9827093431bc446b8905120e1c4c3a388fd04162b1c3b448f191ae241448487130e8e1284105920111e210ec68590f50fa2112c83582830f7245324c8cac1271e13124bac32514050a7614e90a092d35cf4aa8495b89fa5542472c6df132523463e8856e83e707cc471870b092a12d416686e90e1e55443aa96e70c2215ba27ac71b03e213d41334871a70a5612434c8e30e1613d48a796d5096a1ba438795510c221d5227ac8e309e9219637289929073432487b4823835a3f5c2618fc8903f00bc00e8535039a53fa401c68d1d96433c29a87ad2e4658ac9b247eb83ca09ac13047bf920a241cba890ce8ee35b9c13841ff81161f840ff45c7920a24242e3476fa40e1ee4b52476991ee4e7c31182830ed11d9e02b96c28cdf0e941d690a48437086c10884a11325171e250843a872f004410d839704e513d624a94812aa112e69d5818c89271ed49f9442787064eb40c643dfac2220ea1cbc0110dd212d21c8c6e311ae1c6c38587470fa25e02192c3b3074e3e24b6690b6857b2684502429f9da60b9c870429d85da411a0dac6792e1d06564138bb280d301a459e8e78823309640b6827481770f541c8400b853e0e5c1f680d72fce04641ef8443036a0a7c14e8397064a0a444de84d50232002c25b85c7084d002e221800b000204640da8397053e0a741928291136e47944de84d5137227940ca8813137e46ec8c7834101760af40a096a3084f21d472c42bd823221d46c94195831a19dc33c838d065248bc44388751b263a0472c83d107aa065411a8e031cca1efc27a82bd097211cc2208e428847085c05b4325853e0c921cbc29f001600041a18c7508460a7c08c835b0cdd0a7e24981b50232002c00087150e2619cc35a86b70d5a1d9c14f834306be1dbc8d88da51c9e1ed41cb8e49055e1f6400b804d14b255a469b96d9079e15ec26d8c3b0cfe109a14fc767092606d408c800b00020fb460d83752196124c14f476785361d9c0c6876f86be1db61b18e548ecf124c08c800b00021ad435b839705ea1f622adcdb11d0e19fc737449381ae124c21281b502321d9c3b7855b046a1db47378673061e2e9433f846b1d0d1dbe08c81b509261d9c1af80d70e0e1c4421285f70ede08d46d9886b1b611dbe5d1829b17651d9e72a886b1cb1124e00582a1a44e00020dac00b0002124c150839f036a0b74192c11910ea37aa150c1b505ba04641508767036a0b9408c845f08d60c9406b87070e2210942fb876f1b6239047438e6f046a1faa3b7c76f10d636ca3b7c2350ede21ac744476f92322fc43b6c5c910d639c23b3c1b505ca09f408c80d71b4a395472c8e4f08be11ac40187c5084a38dc72d8e4911221e7433f85330ee248d4411449386be0d8c72a835f068606d417182db0016000415a849308471ea48fa42b5a88234da0dac1b5056a0d7c6fa42b5836a0ad4700811910d6380a15ac2b5001600041cfc37503190ad60da81191c060b6c00580010ce637541ad82eb05d237fc69594671bfa21ac7008813056a16ec63942b5888637546ce803d0f4e0a644df92350ce614fc20e85711c0a23dcb6d42a19bd621ac6f44195850e19dc33a8194836b0a840da8119001600042218423056a1dcc3e684f9046a0cac01e82db0e261adc1cf91f9079e24dc3b3866f8cde37aa3b3c6b905b65c7438a91f9079e099c33b867905d6363c7308a0f0eda25cc6a591af009e0a643d38e6c89f3377c1758e4e873f11cc27c847f090a37741cf8de289f311cc175847f090a38fc730839f89722642195c32b05d60ba46a4432b9a4e0bbc6f242b5854206d416d8119056a529c16984f9046a0cac242876686570e7c1958dea873f0ba46a7832b873e2ee215ac2a108461c5406b81b505b60464005800107da1c4c35b86b907a20f3c49b8267056a) (ReplayFast.packedGroup 6 0x4a4c5c281d1035a27224f2c73d027a10a413087bf09d6089439888ff0c5e49ec2d7899f2b1229344208dc104e24c0c25749758dc621a23dfc7bf121232523dfc9750852098448487bf140633144f7890913ca2df4378822309e2235c38587552dca189c5a289c324d232fc4cf86571666330a501c261085225d43df890913ca2df43788ae115be13c446b8905120e1c4c385874710d21e444f791832dca2d145018cbf2402084410b84a92e4623dc3e887d70ad21dbc6148d0b198629c43f0810d14e63e3a501c8d70e261d1c2b2920093df251c66349e584462424bb68a8909fa267c4d1919513c64bf466286e312122b8456f88d7120a1c2c68588691a82319c63d936d19851efe2fe8261085213c44ba88d7120a241c484871b0e2e1c4c3858adf15c2301c66391830dd248641368b7d168a1efc49585230a4a095c12c9161195a31ec8c68cc510d21e442b48cc3138321240878f9290d3188445c88fc8f7f24244ba870b230609b45a2921916fa1ba43aa8261085213c446b871b0e261d1c68587bf03e2127c363826718521f443088869010a1004b7483cd1da51efe685890915c22b7c385918304da2d1490c8b7d0dd21d54130842909e2235c48289070e361d1c656843b09561efc8c692eb198a0e44b9e88b913661c3c63d8a070fa60954661810f0d3e3e2423a8f7c92eb098448486d592863322214c261057a10a45b485c70da9256e3c880670f72425c17090648dab2f14130890917a210a45b4870b0daa24ac2508bcf27822e4c4a3921917c11b562148b690de2235c5e2826112122f4427289070e1612845e7841921f6219c43a894710da43e486a8be121ee518c41b837b243a23dc34dc2110c4510a60fb895b085224245e2826117a2139448286d5087612ac5e784190d362f7c5358b93124e2ac44838ab3120a4bac87b871b0e261c2c3a390cf04da22e458f89751dba021c5ec915323d251424bac313110e435236ac95b178a09844848bd109ca10a40fb88ff0e16127c5d084f50dd21d5431386d5172609c43a082272dce196c330817f17b22f745ed86db0fc2022c2af872d0b5e160c69a92948dab07dc4ad8429093e13d438586e90eaa2e845588bc504c21c6c136852303e24c0c58f8267010a21a430a8a410daa2f7a27ac909120e1c6c13982790a4607c427a907b04ce453c0af96cd02d60064b63972092b710a4130870b2306249e4a38be08e7719248cf46d58dc6215404b88d7120a1c6c38587471a8226cc507868c8c7304249bf45fd928e0982214c261057b250c5f141b183622f7a130cbe51946242466584e3057a10a4482890711fe4c0c21d8cbb083243ec13084fd0a4a13644ba8c8e84c3328c4848429057a241431c81e50e361c2c1308d0b0da90af631c84291946305c2fe8909199623fc68584a109fa0af465d45fd8bfa328c31c8d090e16487448489050dab084466584e313dd17f62fe8c168c431eb43d58eca8c131b4c324979a8bfb088c392873b0c7210a4651890512121c5c47f870b1996138c3048cbb124e13f42508d0d0daa48c46818865034a4c9c630979f133e189c3509195149a09242fe81090c4233ea493c8ff194624246658609197610a4aa846398852328c4848b8b0c72249c3928ccb182e138ca1291a312b632ea493c63919462e2c0d684291212332c68484e3124e3e9c46581d0924f242466581ad182e11ec65d81db09c61c2c13889271a1a342c37496e709fa14843aa8ce52346323c330865b0e5e2c3468d49279212332c0d6847b19761b744ad93a48c732e2c2148ca3121218e46658d0909c64c0c49389091996241448387130e8e10ec65d841921f612bc46b8d0b0dd2149412b8c8f064a0e5c84b49278e361c2c8c1930f095d18e648487250c72255491d8cca8c73265cbbc93031975182628082bd857a47ea102c20529fd10a65018429124e24ac4208ca3120a242438d87130e161d1c6658d091716138c11287251382305c0f292ab04ce09a40848b57141a343436a92311a061b9443289e50d8e069467d855d047a18e4aef8608941b2c0457f8927120a241c389870b0e8e1bc436387d123de186c3c8967918d233ec47e8d030c72227c8a349c19946242466584e308522e2c5018d09125624144e084a12cb1280e214892b19462414484870b19962e2c2719219243a305c4e084a1042227be4328d03036627224e0cccb087632ec20c850121e910a64848ccb138210a468449e58e361c4ca9e97848a9f249c4958841120a1c5c389870b0e8e264c50692590a9e17dc06b93f5047207344cf8199229228d4363810925ad10a60fb892719462414385874713de1b7c8e18a0311ca28343b99259085229b44f294370a9e299a536d1c30cb633ea4f2c1ad124e33c4397923b1346466c67d86570c221c3c0ec940116ce477c68b44298e1627bc36f81f7140624144728a0d24b21dcc4f289271082328c47f87470bf6283c2148a5919e2299e36f87170e261c2c8a985f727ea0734010819926852966112872f2b12267c91d4a0f8ee61c4c38593ff1d9600840cc854b26852836385941120f2249c48288c3229a4ffc3e881990e1d280e4f78ca309c607dc5014a078cae319c32997a294071c2c49586df100622e440f88cb124e241438d874715fe5cf44d98c67191e1f4467d870f03b2280c5ab8271021e))) (q (ReplayFast.packedGroup 6 0x227c87d841f90ce246a166c70b24321bc416642478de21c2c3aa86272432089447f91fb2cfa107c4cf84a111ae1c4c385874715ba3014123824b03b21a7465986c7252615a465a89752299105e20b870b230613ac398890511fe0694225844f1342246c4788867110224ac83a90e5060e1dba20fc8ff23f61c2c90c86f109d6089493d82cd894230146588249286e48da06dc70b230613ac1128731120a23fc4aa8a01143e2b0411f940b09b2131c0d280d7031a105c933831d1342246c478882110ce21e449583870712447418a876e81b3086c0f986f103ee10a413087bf09d6089439888ff0e162b5456882cd24325b942508c011676324c2808c5b03be26b44d889551402287c51d8ac1047e49eca0584c7098a036c06c8c99083e454ca1b8c97193604345869761100e210c19189d5131e46940dc88251152246a14ec29d1d9107ce34f81f319262b4c56b8b770436235c21482610f7e13ac11287310e1611648c186e90eaa116c64e897508ba433c27a82710306198464c94f5104e446c44390e289eb235c483871b03e2148c133930312d2543a22ec1f315a624144838ad70e16086c46b84590852098439887bf044a13ac5bb845b193a25d43c886e90eaa460c34f8c930e261d1cb3c9365273e325c291852103b230041388c71161a196c64d445b95a62b5c4828907035e2a5444f90cf2cf24bac64b97cf184111660f982cd8bfa327a0f9c26103e60b344a38b86859b07cc34f821b11ae10a413087bf09d6089438581ad15120b344d189e325fa25d40e88cb508ba3e9a166c4290f7e0984275869f03e606b422c870b044a086c22d88d70bfa32dc166845d893e13d2166c2251512267c8ca8905120e1e440d684eb0e62242438d871711fe37046e28fa7261e2934abb8c132eda076c122953b09fa322c6a082cd20661254300953919ed116e57c881f0dae4a4c57a445985120a1c56d962b1f923e9c7eb84c304e6148c7ed41f38436098436484290f7e089438591831512268c4f192fd156a116c0d689f508b21ba434f88d709d61cc43898747251a11740f986c715b645343e885651a1632bc27e80872eda2d041368c0488bb086c13086c908521efc112870b23062a244d189e325fa2ad422d899f232a1ba43aa869f03b2468436d845d229a161c65791532dce195c6588b4119661a5c65a4587a30607c424382711a165b9c42a8c0b2a76320a22ecae715b65b9c0f8827088b7098421487bf04361b240d682250e16460c54489a313ea11644f192fd0dd21a7c46b84eb0e621c4c3a3877310d2518c0e88cb51fc64a3424f81f312263ef4618845d05be3f0222cc70b0dd21d5446b84eb0e261d1c1448417229e2644010802f033e13f43638d0b0fa2184422d8459229a15bc44f828b28c61fb42c387bc8d93086c38586e90eaa1a7c46b842904c21efc2758225120a241c47f87130e8e2ab45558b79100621a43648791229e067c8c2939f072211f468548038e6207445c286710366270c9348da716fe267c8a98657149a2e042d78b828d93086c374870b0eaa460c46b842904c21efc27582250e6223fc43486c916da09c43a096e70306198432d8b7f170253d45c188270b5e438c729896110ea28dc98d46c98d3e2de410d870b230607c40f9469f8436242421482610f7e13ac482870b08e610ec34f84190d9229ac4018b6d138207445c281b31fad2706385918304da2c4c5558aad0dd2235c482890710d21e444f28b83138209642928f89021e2dd24e0caab155a342c87a8d4109fe2dd2401c6e9083213ac11281ad15123f5c4c889a303a213f44fa89c110051b263df869f120a11cc10d88d7085209841128907128e2be457b8b87035a2a24b3a84ab13461b2497589f511fa270644f8a0a8d3f098434f8705928e327a34fcad315ae2ddc239821b11ae10a413087bf09d6089448289070dd21a7c64e8a95113e5d4a34fc21b0dd21c2c3aa918315a62b5c46b842904c21efc27582250e62241448388690f221c1459d827113ca326c4e08d0b1a8231c427f810f0d3d270649582590a4a270463849e591ae15a4633918504ae342a34bc42904c21efc275822524f6269451989a32336267c06f870b0dd2235c43487550c4e1cc448288ff0e7a458c51885af0a765a9452681a50d2e07f2382c8ff04da198432d8c0129ea326464d874118b6209c2d789b51ca61c124e4c1b3035a2e12492c01725d1184e18e80d7069e58ccb904325996e322c20c90fb064a425a2a7d6df2559086e10d826112865964683421b885209843df84eb044a1c2c2a786eb24325b9490e87552fde184c32e89250436250c60a8a6b1971086e3858905043524964a18ce313863402309c71312862d5460a8cef14d64cdc4388cb919f232340f488590a42184c492454fafde10a413087bf09d6089438589c90eaa1d64313854f0cb650dc32b8271141a1bd454489432e1a26945aa8ce319de262404394388a9f1c2c2a791532dce0984503894316aa279467c454f8e16098421487bf044a13ac4e487550c4e1d6447f8a030cc209c450681ad1512268c8cd89e325fa250c5aa8ce319f234048ef854f03ba4c0c65c4a038c4e199c1368183140628364a18b88940713ac11287311512267c5038a0319f257846074a07928633ba501c73d044a16bc52c8a4d10ea38724e4c6c90dbe) (q (ReplayFast.packedGroup 6 0xe947df44e18a3a08b42704c098c5e302268dc0491e5603fa68ac38315ba0e1a66cc3832b0e0e1a54ac3831529335e43f90de99ab517c2134c758efe31d2669c859012e3502668d14d2625333e06c810684bf1c5412f4cb7a14221e48514ca78e1a097a64ac9bb0e264e7a645d40d0ff1320637688fc98eb1e1442f4c6f824e583258ac633162931b6330929e98d7126c2934c6982224cea5a3c521168d10a642c84290e2e4c4a630c8592ccd31762928c59a4321c343f54c578e7a1b749e286350abe265451a94072f21047e08f807c8ee31dc497f498f87f2263a62ac26d22861acc8e04c538c5a45022d2c6e70cba1692626c51b0cb62164a8a86c1265d3126136951a8b4b16a42d286c10a8e3504b334c43a9da1ac494f4c419a02250c6814c3fae6248fa61ed59125f24db261dc6dd010e490a3a9d7650a4607c4471865d0ea6041c981871b2f061c3a4cecb1501162674515450b8a16234c8de9402984b50541c14c23802a5d2a60dc50d1951302606f872f0b5e507cbd24c038cae1d725fec50919512f5e46b8bcda8c653d25e1c9a32336075a2c1c64d0abe5d8451c8a3d144e262c2c1888702b12f0643790e0976f49740ad4bb5ad3a4c4a5d9c01706812ebe25380d8814f02a40534bad809202c25d5c2252be92ea606c93129747044481e4b9f8c4a025a5cec791106656e25cdc42b121241a25c8c2931f7503c6078927e96cf251c6814b61afa6450a30cc9090c312d1e24d894c967f0ffc06e8f508c3308b43a4851d25be18648aa4b3d8c9a042cb1e9197251d1a5658c869492d325a461f4b2996522cf4838836b1e652cf61b383691eb92ca67b6908506ca446a592c38b07024964ab14b2181a6133a58cd1d12d792c5e246848b2d3d208639986df266a18844104b158db6022c9384b0d81a61c7234ad4131806551434a421f8dd609ac0f2821e8c2f1cd462e40cf80ee1ad438e8617019d2be69a4920a95cb2b7c57f84eb15612b8ea7885df23852b8621e862295bb014cb6149c9ac5a2dda0d8c9c903622da256dcc95194613ac5e24ad59e2e3f8c1ab8fc895a32e34b2a8b8695931c3426f4abd957a2b241ac835b1ec52b26a2a90e6957b41dc831835f1e6d2aee00a801f02092ade86283a11f012ad65508ab5069a0d648084ab59ff20d1c7fb4aa19ffa40541a29020953f14dc29c861d012d2a560c68a93a75a2a4c54a834706c2415a54ad06106aa4132549d3ad275e0d9ca944a6794ce0632217c42f24592a46063833e951f1abcbb94a858dba587a53fc8071f4529e611181db23a65d1a536c02929c5271eb1789c7279118f639e95988b9718f42e54a679cd6299c53683491e7529b653390c306be3d0a533c36106c60d2c79e4a618732423223dc1ad08f52966010801503a916ae09585aa8b9f18fc29e85ce943f22bc80d4a0fa74e3b2a21ac80d086928369cf87fa9417009c00c80fc940b005ca114a03844e2a1462d4a018f724d624ffc53d0c7a48924fac43b08721e14013833e93d70fb40a881451e1927963b989ea93c724940cd93c293870ca40c649c190aa2384b3349a783b61b5c2e549a191de162a449c905112624da4ccc50f294d2646430892926e1263e424860692d31f7461e49618b4e199a4adc8a9186d253646b80d91261246e38b892b0c4923c645092609153251c619489dadaa3cd2434c1af133247f2417c98313124654530978f04890cee3cf87bf129a20ba118c33d2d0e0cec118871c90870da4bf14825adc6209427f8509180d2096b278c048c331adc30c4821aa16462c0c3481f8a3a4cca401c3d900d618540b481348f7f1e7c020853e826b033409a476f8f6a0dec75d85dd06f6473c8d8830b0b511da63cd82ed22611b2601a95968d3f23f434bc4a52d3118060d993dc8bfb5a0464545c7850e5a3444e45898dc61b1a2c3c7c7101a2174496892b292a1eb42c3807301960aa4a3545878f5a45ec36387f50dc61564aea952d04b60aa22a5c7af06161fe227ac6c700e701cc91044d98f5e0c2c3fb44c7991a250c64744c58dda168a22ec09710be4fa442d445b80c6298c2be80370b11116645f868c8853196ca9f44179dc23b3c2618edc872f542caf4854b0ccd0e4648289071a824fb2192d031122640d2166ceed12263ba210dc015254907ce282962681b706b4b4140d981b6086c0f980d909420986b3f8cb681b3036c06c821b03e6242421482610f7e13ac482847308760b3437888d703ca1064239871b128e0c949558d0b21ea099c13484ff16a6322c25483cd2f1630ca192c90712121c4c3a3892b0a4a0e5c19242cd84c21efc06c80db14d6251c6094247aafa1dba06dc0d9043607cc21482610f7e036c13087bf043607cc06c82cd0de21c2c3aa86272306486446b8909085213ac1128905120e1c4c3a384fd0942342c21d82472cfa301456e92010422082c3b48611072232cc65a8b33133e49a2123c4fd1a161c2c8c192190de2235c48289070e261d1c535841909fe2ae455d8bff10aa12a4108820b0ed22fe44d0895b21ed036e166870b243213ac48480db048e26b41c6907f0942171c602852718810b3638596e524322c9c53584a11681091e3859183243213ac1128731120a242447f80db135a091c50289ff134e2a4c560926924f6069420b82cd08e629ac21d8c1115722aec5ff89a12e7a) (ReplayFast.packedGroup 6 0x4aae76c90dd23531ebcabf8fcd008a1e7c0298add2d42117c87391a921a94a966c786af286d22a64548ba6a54700d404852978a42554294ac7d926bd329e1358ca69b4f3ce46d390a2a527002c6b1528d97c62f844a28be480e703341ea8072a4ff4acc2c891c2a4fb3a4c77485c91dc549ce9398e9302823a82533cbe517c624e45f34387870e299a076c14b01d949ce0a2814b1e15183e3a283d50c1e133cb6650a7acf2079e05980b70de2079a84bc46b01b13f0617782e321413bb616d96c30f5e3f0477196a12afe117c1668eed1d56581476e4fc185b65b0c3d782e32146427401d879f2d4255fc22f90a71f82425c8d4c67f122646a2938ce5b1c9219fc6d25269a3965bc2933c1451d6937de6fb8c8ea3231f3447d9190956f2adc1ca83931f2549963ff89770ae23ec4873525d86ba446a925c1711ff91636037804902ea1632921d2431d820bbc838524385d60ba4773523daf6e0ba416e8ec8a46f05c48105233842e40c2918c3cf29ad2e7e29b8b9ea45f15c42bc8fcf221d48b60a881451f19242e143890b2d59488691090e310ce4392915d0911102428a910c88110ea448290dc04902e65df290bc181079a104a907c3c11d66459cb9687cf25bd48361b683c110322c22182d6fb060947fe1e0881923f51e9e3d3804705be018c2bc96b5292547f60308147022947ee1b79372a3eb0c5c3e683bb294d0c162ce91c52af602dc47981e683771f1c18281baa34b01ac8d251f38b3a468a8f5c3e104b256028f4c7d310321d941e9938505b20a4c42e51d988ba0f5c42f51d387ba11728e4c21704f1471e2c891d095871234363459b8b3a46822c6d77d016616342cd8ac2a38b01240ba94c29d771ed41bd8ebaa3830b848dfc433136e0a528dec0412e0214fa076c04106c617243df91b701d946b60a685c328f146960b480b2a3471f1c18892a2a3430604336519f8f2a17248d6519191e6019a8c6c0bd027e03928c5cb2707f22ffa8b3c615264930ce5a9840118654596024955ca2c3201c4bf897d23ee4764a49832305b645461a18414a29f2ee48a5c3f9163d300e3738c02994f07946534b9996262dfc0448b6e972f2e5ca55810b02222d3a5cbcb27181e043c5ff4b95972e2e5429e8b98a28f334c1e585d2801b003438e50cba19634228a1cbe311462f7a5e6c8d72dae2f32898d7091859442e6068827182d20ae6798507198106560ca818d10562fc20cac82903292fde11395a287070e0c9c28a69aada29a25f6cbf7104e2fb2865c82719d93f663bb8fd89037206c48750b78e5e1cc4678507f99de338ca798cf8a0f752ec6065079915e3eaa811c0870db6289c8cd9022a0d722bc818506986b63ff2832c3431c261b7c39991c3119631b40bc818311bd41860718f5e91bf0d0c46f5057905220ac678504d993214f464b504981ba038c5a648df9e5a4eac92c91c890cb237c94746e58dca21943464e158ce63852629c84518a541169b18f22a06b40d4595808b169540d604380851855211e4238845190d408e96d91dea03b33bc32e8ce2a037209c6775019a0660e9c80a40f18b6219549dd80f0a02f07140524ff79da604fc7c14a1d808a287252ac1030e6e29527edd58b279a4c6a7ebd16f0a763cd22aad2d10aaa087a092c26d0a4a04949d84fc784da2d82653cca724313ef698694f09f474aa484449258dbe1ccc9fa80ff124a56ca7bac62f2e7d3dc602a97ba9edb2a7c9fb4f4b8f325f02421c0bd10853d0e0b793da9e831ae47de4f3b8c5e507a270c90909c11da601c87688f7f17243df446788ce553279bc1652c853cd6395927c9e6700ec8114ef980ea5a2a6f7c6e51bdd3b6602a90189d670f340b789f89d3b16ecba64e8f8c764dda3e4c7730f913a06368973a9cd71ea4b5d4e658d9a48f2730c6dd2f21390e3a397949c7f1c6480e4e3d80fe412270ec7312fd5386674e8eb3028a3a3a70bc7330dbe0e2c1c180c72bdd219644b88649c2b44e4af74e13a2d62d0a708c6df18d9383e29283909c1b22fcaf446218c421fd2078c0f10311382e4d68a372c7d382663682709c0f40541c790089c07102c0c64e018a6e14e45cf43918722485a6ffc4872e8137f639996e49bf709bcace4df991ae1ba4a318f4a9be71b8c47e4def838e59026f6c4d7259e13726f5c5630989379606f8e929bc728d4ae041c38dc622f40e14dd7a26a334a631c8d922ea242c6314dd58ce649648f44dc58c3e025a6e0d1e7106d36fe32095da8237025c08d4dbb8e7a4c8a152c121023603d415296069b4f172484e4bb7a22641bc170909e97572edc5d54d9f90ee3d022a3cd790be617d42a392ee9b27191c36680890fc214f4a1c92730b09363e3298fa89b131014ab3450f8a1e442a079c0f301f64afc98b4d838e6a0e242fb85f50cba473a6bec22d0a323dd2634c93109fa31a26bdc7e10b092a363668a8c9af320cca474d5d84d64a426a5c55f0c5228525cdc26d2ec910ae29188e303e2588c2158b9b2bf245425d1c6331745352696f8d2d11c2359a6a0ca5d0c552e6e0f88b9b0a29274639591fd13a249f2584c33d002e0aba2d5d1490879041e08384ae84cb149413293e1012e16aa132c525161204bc36282649a7b3e9c815867f206934ce7c18ef9215d34b628e91549a5724d449986c52dd9349e96f851d0d8a4bb2690cf711f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c283a51be93f3e7e78f7d07463e027e7c3af075242327c5cec11dd20d447674f339f16426c1d290ba96bb447486083ad1f1d22a65ae8f332286428a39cc7f10a5e22a22e2c5c5222a1ce47af4f3396ba49f4173911b0b923d725cac6b12e650cc653e82d105a60cc4b49877328850a765ca829c9c4b44741d98f8e976b59b45da4e17a0e20d448604e09894e23225cacb9505c20b9c7604beb9d9e1ff47504bbb9d9e3bac1d68ea0972b41c477382df21411626339858896bb443477182e7213922a680c90088fe322a43f890a507464312454d0bb22120e9c84d482b8ac21d1caa889350d6255ca3f8c3b10756423239cc5c3221d0da679c8369208d0e261c487388f43445483783691eb519be79c81431ef91716ae485c50b823d62328c651214a42341d68f7c8ca3194433783a71f25194686283b31f0106561a8908c819322a48719361032a48843d786510192454c3f840c99152438c9b088a921c619440ca8a6724421e8441580c9204205e466b482b8f42065445490e31e8e4ab49558bf081931ebc3e38e1f1c42014ca2d80ff0056030c064882b229a44e439992b321ba2e545ae87f323512e5695990dd0f5e21648ab8bbb26e24822415c05301fe030c06497150f8e387c710882b22f2335c3a8902096bb199c5ae90de90571ebc8ab87f1861e48223d0c19525d248820cac6511152438c5339221084e5fa40ca928926c21cd48a980c710321f1c3d086e9253e50dc3ac916710b6217c46b952b07ae0cfc4a6893101f6129c38d92bf1c111e868a290e712262f920cac8a921c64d844159221084e2064bf486510f8e1fc437488d7032a1e8442f83d7276a24c449cc1790e161d523d0cbeb032b1fc491087c7105622a48718651032a0d0c82c87a12fd2109c063881901fe385c00a80190066012402a91e91da6437484882df00c651dc4df923512d63ccc86f91671f0624e4333885f0fda4d4249cc8a921ba3b4c46b86510dd2387c710922110b21844add8cd517761b1c96e8293172a07d40858e248fe348843e3882b084e206432888a921c6299c3f88beb012e217c1eb83910f561eb4a8590dd1272198c66b4beb8ca222a4871865b19ad1fc691087c71152438c328819506865fa421380c71032416453380ff1c2e014402a8fcd21ba499443f90df1272195c3f891d8927345149a98bea905722a487193611152438c32881952442109c40c97e90f8e12fc42d934307ae0ca47e790db21ba24e432d951321be470c5ca85c1105524e6bf48fcf21ba438c49c81951c2e2fac955c91311ee439a49cc939104e2f925f9c8190f8e1ebc9a8885e97df0f5c1c84bed92762e2a49ccbef17e624e45f846519152438c9b09221251a2cbc45490e30ca221fc86f8bed25961ebc9a892aaa5972164213935926a21fb43354bed90b21fcc335830f26b1194691087c726fa2fb491088a921c621fc86f865125574aac1c346518f8e1ebc3fc859121ba1e7c2b888191ace4b2c58491670ca23d1c1a18f83255a02f48de4bed965e4a344548e1f21c6388491084272fd233546b3975910fe437c30684cf0bc62fb49c7c94717c94df6187928d24422cbc4548cd525ba12a49bdc27320414dde42794f699db33c44a38ceca33f02f409f919ea6e717248de52e9861e4ba29b8c2f92f114dbe35894eca6c70b7c769536190f243827fbcff71e8d4d560cb8012a6a7244c87352cf828e3e0a5d9d54517663362776c21904121b1a533c283050e109a454d2db26764b3c533922126aa4d4c97e88a90cc648243d784272fd20f5c0bc93b49153299c967933b24424d5442c935325fa025c9ac82830f5e47cc9a8920907220e1c2c883dd00a63bb4454535990a22164a9584272fd24d4406387ed067e03e4332535394ce4cec9aa9353244123d647a86c6a6ab48843e392cf26aa4bf449386631917196c6455355a4421f1c9678a670fe6220497e89270dd231b432d8d67084e0e1c17c91d102f2058c88788cb07262eea493c92717c94d2647b85c6a59f4b6c9aa914f24424cec42c809710a22154533970726920a0c3d793510f223454967935788be44d29a4d3552e0e453c910933b10b2025c53388d7084e5fa414383d707b24d444a689310fda1c2c38d934923061ba425382710eaa45240798666a6ab4b6c8a792212676299c9a9c7ef26a20c3c213535190b2025c14383d726c94d2633592fca68720641ec915f10b54cee5f2893b17cd3356213881919a9452e3e384bea287172479c4a67a442299c8a192e925b5450e533830f25b5299e910842714ce5fa21facbb917420fd458f4a67a51a0a1c44092db25fa1f1c76c8a67229621641eb809707221eac891950b22862f928a5d28d098e359c32d914aa66f4cdc16e82e520e14cde82382eb21414cd63bf87cf094a5cda999cb55265f250c5ab532798665a041fb932587f22caa991c77f2e6d4c6e85f838f213d4c5e149948ca61f596468389431a114c365ac92ff92762d5a97ec88125df222c88a52e98f5e480a96dc881110e446a96bc6ed061a5b62969c7492ec54b46835818ca59f344c66c52cb86e6514a95fd2bf04cd4abe95882d49f1304dc96f948c94c346d4258439387263e041c78f7c87270e4c5304f739ef63e242258f72a45b48b477281491d41499e9338f769a63013469852ad8b92171486e91c721bd) (q (ReplayFast.packedGroup 6 0x4432308c0bd027e5ae407485710b7619b21d7c4a9261d02b616d8e4f1ca23e3c7ae8e25108640bc09f83af222609e413a8ee7220a02b40f282190cd6184436387cf125a12fa3f2c2630fca4f821d1c9cd07463cf40a690be939b440c0a68f568fcb1f940618a5125fa098c16d89cd20e649949b894190c2a3d0cbd6910f0cd616ec1a1922aa3330e8c2979106939b098c97e87e510f2030c4e68a5186f24e024e6c2db1c2e41c4932937128323d0c30a923722191f9697e8263238e3e4416d90c322361f0c8cc89c514321f9418483791dd2040c2dd9691221e22c493247e585b6430c88d87c32332273452889cb130227144dc83a500ca41cc84e9265278615c43f288e9261d4f0e86180c10cd619b42fd85df022e443c12193c30529471e131830725fa098c16d93e910f2385c8608f8f238e41c29f4c2db27d21f0c1898f8b1d9e5c4475053e986263b9a9f0c30707114f6e1898ee8a6c7051c59b536182ee402297ec31504c54bd60b59030a5b7060c81852ada20e14bc818524b82ee40c2924c7c70c2a359a91bc5bb0cd648ae2b893dea38f10cc4db97dca36f4b7498751a59e4604fc7bb50d5a1aa3d6c09f8f8ca1ab05340a38f0aa0c35becbbe939e84c7098c4ad4cd7a5fa335c871439387265e2216ed0d508ea436a131c2632456098c16e8e21a5b64d8487142dd9c420b740268de720c24c3c4408e550d0640c40bf92fca0c3388416e826321c621fc43390df23e6439216ece2104c65fa46f0804920c20b746ef930f24961a0a830d7e90092387c83092370d0723cc47d977d0d06079a830d0e32af6335a07ec34301f938867108263245538861318da71c420a7e14f82e505c63b9a710d1b71c4246947a390e3261e23dc873891320c221fc43390df21ca197c97451a5a1c61ebc533805315ba4c3cb5084a70936439c597937b04c2244c15b8b011c1e323a710d1b7234a0e1c81087af2afe3f3470f8e2114ce4c3c13c88fb11e623dc25384a10416439c90382612a4e4e7c59790dd0d260adc66893510cfe32228d2d1a5236f0b8c4408ee8a34b014cb508add21c63b4c8738913261e129c5c5808516ad429e8db80e8a0c34ab46784fb596ae02246724f858e1a5ed26d3d23d26c64162059c04d23e6167433580b3234a550265bc6250cd5171675a8f23029a40b2131c263214e2cbc98788d70b8a369c65b805b23620db42038f8527f617f47da87bb050614d402d88d71f0a4fec9b28425240e1d1c8ec920922f6129c93e825704e53ed632f816f25d219427c2c6e30dda473a65bcda70b8a4c3c59790a704c617cc454865f02de4c4c48d840f06da4ba465b85fc9b4f17149878b2f214e0a0c13184150826246c385890501b23e1415386e119a63ed248dc8d726260f2c49848a98e164bd2370c2831c1e1494153894c8b8b2cbc98788d70e8e256c85382630b8a246c0c0816f0dc2249c6769061115206343d7836d080e17f46fa86511e6648242c5848704c20adc6d346e180b6471c95991d10dc24fea830d05720c1246e209866d0cd221642b18935123624ba2e2d30f12b6429c13193db19da17148d89207080e126c2fe8261056e492484f53db965e4c3c46b8283082649948ec87af19a60f2c4828930a75f40bc43c9030a75b06c45bb527da05a21fc81850a784c60e244ad90a708264eb49d781810caa0a7493e87c71acd4ebe9d68b2f261e235c853841312b6098c1c485f3275e4f7420987ad0f8e48246b3859727b645729d7d693125e55b438585f4a75b4c3c853841312b6098c9d793aca5a3060c968527da4fa256a9d6d26523b20e243e38d67165e0e249d68ceca14f2cbc4ad826307120ef41e090a6a7bb0a74846c17d21194f6e0b592d0a777321415b8cb0a6a7060414e50199e723b240a6909e84c7098c1b791ff082a05ec8ec426384c605cc0bb901906f24b444ad5019a032098e20a83790826256c13183c9079a2cbc853cd0b26a5098e20a837904c601244ad93bb255e2cbc3a38413261e4f6c46b83eb126221643898097214d4f6e5978413079614947dac2751f69098e209895b053a098c98788f307920f3449a8b2e84c70a7498788f3165e4f34292894d1262129c38d827904c54f3613a92d0a78709d483553c1853a4eee8e4908ca76301e453753af8306060496853ad8b8a23dc3e38819050e14d43d694f72e5216dc9b2968d22694d4e9a99370a6fb1f4ca1e937d05a94eae20993a7965e0f1c1e18d0aa6fb007c1498862a5d31ebc9044cb7a5d232da9b8d14526b3446c433911ca6a74764abd927ca6871fbc9a18b9f8f1614e46698b9ea6871fa43f7936507963342974d72710f2430c1d28f90a28b21b443c91209dcb451477252d1a0123ad416f8ffca55f2bdc955c94715fd4a261d290c292370f2448d527da14a219c83990a305be3ba2852d0a520ea0b7c7755265a4ca445443c9112a4cb21fc442911aa3b3476488b886722294766439887f224146f63b992aea35316c4a3a51799d9e0e8c77051679ef60b7c7be5145a0de0b7c84f4fcf9dca3a4c0a18ea097d72fac77545778aee44342be8ee29e673f3c7995143817e46f22bbc5770af23b9a337c66f2286050c7c782e11ef5450e79782e11eb9210e88d907110863d7284ec7950f3641ca70bce172235426e0b980b6a11b3ff480482e1205d40660bb92d09beb) (ReplayFast.packedGroup 6 0x2cbc3a3895b11f60364253852d2bda1fe49cf825d26f63ad41719008823302b408b87b5261e2cbc989870b0ac21d1c38d8dc106fe203c46b94f51b0e21342ee811905370a7c4ad829b01b104665978905050604641a7c7e929ed04661f28b2f0b36036408c957f11ee129c76f87f10a4a17f4993834e8fe34dec8228d3d16a10f961f287f10bf90a7e14f8beb2121369e86e85c321bd361e9878117015a2cbc1bd87b50e8e1584989870b0e363702699d0e510da438266bd2931c3d32de43a888722392fae14f8fc11d912a8678b8f590cfe3d8a53ec3491f0115a630e97990ad24d7a509d72101f22a840c64117965e4c3c98981171283129406c48e7a4224a52426c84d10e6222c872484da1be21d488b473984a609d22a5c3130a9519462528ba88c27127c293459f8bca2f32216d76f1e45078e4738ffc822f256c08b97210b36030c0568de103ea08343d480490b1e471454f815d085a55742cf92af165e582401881e3273e3344164459b87260f9c2fe458f80d652f41c985fc8a6308340fa8de11c3e1a0a1a7d091215e0e9c872420da66e4244a2390e083eb369c91e9090822f045c0fa87390bf907d608b83c921390686685930e822f19442fe8651015a0fac4ad81171b0e3df46c28f811f263dec8b3880705c23a847c781a10f52163c0fa87ff05923eec2cf939f252e083425941f59b0a361c47d88f70d8e3e5490d820d090e1e9478584ab069e02fc01f844328f9045e08b829d211a4f0208bc3eb015a1ea4309813d082a0df408b90a51ec2163c0a181f52066085c26c4117815a184c09e84150f520fac43981170b1e166c0fac13d1c9a392cb7d81a10d8e40b4036977d041a121c12b801903e9045e056837d0a62045c16f813f1e5d045e056837d0a621f140328343027a0fac3288ecf17d603048b089db142621344a085fb022e090c9e6494199ee04345978525182521364a38941109a04345978525182d166e2cd859d0baa32da298c5311e71184e4968a7d214a41d486281730c263d8253ec92d080e06344398a7d29524b4253ecee502e6513226cc59d24d9109e3d783839c4a5352153c37329bd02b615384d9015a0a149108e2119ae0e0c17c87af261e4ba432c8b2f012e1d849b24383815a13649108e21084e34cc1818382854f136415397e9015a0bd426c8b2f261e235c1538387015a0e0c84e9693079e121453e438387a64df2153c0ad054e0bd47fb838309b202b421383d323d2031c8be88631ca201bc03d8c230b62349c30f973906d224b27fbc0ad07060a9c26c8ff71a671f4c1e984be956f2adc6994383854e02b417a84d9165e15843a390a7084e4c3c46b9313176a5a4c385871b0705429e05682a709b242741e78ff6854f02b4853948109b20a9ca588b2f15e209d49939020854f02b485387d309b20a141e983dd084e4c3c5978851129a216424d845d298a0a9c42150d5a486416476982ed21c1429e26c9220a13b4c3c6858b2e9f9f416476990dd1f9e531a7fbc2f5084d3f3e86e857b21c10ebe91683af1da53cf617c859d009a54d2728d317048134ee8d28eb48a9743547e744d989b20bec05644d9815a13641dd8d3b0a9538963e68e6700f64ec22a5c0ad09b20eec2a593709a771f4c66ad37d097d19b61dd84128a97399ca6a801f2c262cba26cc0ad0cda0e24179854b09b20f1ca4094b1261e2cbc2508af114df09cc818454b815a19b41c482f309b21f4c1e3948129620b5403d807919aa0d0c69d94910a964c3c59784a115e209cc43c902e8a97152c5378571084a36146b18e490f7e02f409f80350b92429a69dc0ad0cda0e2417984d9078e1f4c16a807900f652c47588d3b1a6e29bc43c8ee694df1ebc5374cd5815a19b41c482f3081e02b45f9d3a7261d26fe70089be94cf51ec9fd44d989b24dc2528cef9105513663368389015a0a143e687af0d12380426c89bf99a22cba336c66d137e05ec93249bf815a26fc4e6c3c705f6104a4dfc66d26e1210e00a977a8cdb02b417f866d078e104c0bd817724f919b68ec817b015a0bfc9d5930e8ccb49cc7fb45e3818e05c49ec45cba0b22be486e4263818e0dcc9c040c98da6172a056c0c9015a5fa4131830f1c41034638e84cf01a2218a064c0ad14ce098c98780c92442388466b83110fd21fbc3f981750cd6109c33687450c1a20642f194f70cee1e2c59793652596133c66a40c9a61e02b406492211c42335c0bc81631086199407c8655031a2cbc5f9906a8ccb098c0568e210fe6488466b866528b60e4c59788590bf9210e0568e21137e098c3f792210f8e299c21380c71032129447b94f70f162cbc06c85c71261032698780ad0192098c9108e2119ae1fcc313866b0c2a210a4dfc8d7165d24b65a9894716ad210e254849f094a09e41b48b5316762c4c5a087250dae475c9c947e587323e321d7d2cf21bd0da69339020815b02b485182630fca0ebc205836903191f960569361075f02b48048279075e098a1b4c30706d102b697e80ad24ca060c9d740ad8fca4bf4131926526e202b4308d20f291902b69b883c108220db41a191ff24ca0b6c2fe80ad22363d7c7c89073213a00fca3989bf237625ac30893da815b4dc41e0841106da0d0c8ff926505b621e47c78f5d20e202f48ee803f137e46ec4b586111dce210c05680e8908716ec2e491a10b26))) (q (ReplayFast.packedGroup 6 0x2d602780ad00e6351440687c70f52029c496930f255e2cbc05a82b910be18549bb878b023a4d9205ac0b50b3a1992053c07312b602b4053816702d250fc0b9829c82d3029c0b3807312b64c3c597804f015a05a4207837b27b905a6406885910aa246c1e584070e161c5c3e4935307bd059e597930f11ae01cc4ad92af015a013c406820d053e1ed4a1f9227069e20dc14d802500d60e4c2fe885507c6451c6899356814f2cbc98788d700e64abc3a380ad009e20343d487c718e63514bde98070cbe1bb405384072fee4ddc2b1915d227a1e2c482816726ca131447b8487055210dc89a40a7809e02b40398d45101a31cc32f92af300e05bcbde87c70f522cbc98788d712b61d1c0b485fd10be4ddc8ae878b26ca029cb9081f51e6e078a053d15d0ac631bc3d49227031e029c0b28e06831f197c0c741698f520ae49a883e3228e0624b9096c511ee4d5a08ec2b911ae20343e38d45300e217c376861b227a161c262825d2a5a5df2039cb2f015a013c98788d700e604741be8ea1094a05a420880d9123505a60b08168823b02b4597930f00e604742cf83d5015a2cbc9878073023a167c49692af009e20343d487c72f7a1fcc1bb820305ba17f4b268e2485bb21641f0845c840702b43d4892d261e4abc597811707264d942fe852504ea32da08ec073015a013c406811d07aa05be4068c7301f25ef208ec5e502ea31ccaad831a80e74c3c056804f00e6047400783cd0bfa05bc101892d06260e8a101c0ad001e2034205816b031a20dc3da842c82df0f34406816f0c2a3d0c42f866b0bba1f1c3e886ed1c9904760398b2f261e235c056804f023a05a42a5892c82d32034204840b107620dc3b994632fee1abc627411d809e2cbc9878073015a04745e685e1255e05a42fe841106e23ccc6fa85d50e8e24ac38e892d0e720c4c69d4169823a216420293430cd64b043f8411d901a10242058e2080e705a41ea80ad009e2cbc10182b9261e235c9578747101a1ea43e398070fe6217c8f793770f1624149b2811d061e5c8403980cd11ea171a08ecb2f015a1ea498792af009e1f1c40682030572217c9bb878b26ca241446b811d061e4d24b9042b990b20b720b4c203165e4c3c46b80ad009e203430a82dd0bfa217c3e3955f0b7617740b4866b1f124b5cb904169a61e127c13082db027a05a418d92271a6642447a390dd21c23b4c15c8799007615ec29f946f25450b7642a83e107b21f24b904203815a013c10182dd2f7a0f5216ec203016a2cbc98788d7255e0b6c056804f101a0d0c1ea8e6b0f8e31cc16e85fd10be0e4c3f285b106ea21342f386e085bb02b4027820307aa2cbc3d48eb5261d080e9878b2f015a013c40682dd0b36172c41b92990f6a124c3f89721095219ac5f588590405172e16e859b015a2cbc9878bcd0bba17542f085bb11ae0b6c027880d068620cc32a85fd07263b3c1ba86e113ea19ac42f86ed266a19ec44385ca93eb4abc42993768dc319dc4828d3d1261195616e859b015a2cbc9878bcd0bba16ec0278bef07c65c8429284a9061a09dc728459b815a2cbc9878bcd0baa17849578747009e1ea43e398070fe619ac42c93770bfa1e2c482839301a24d9216ed30f165e02b4027880d1d92166c0c6883b106e19543b987b510be5c847a7849f094a54ac1eb826113ea221c16e459b8dc205fc764859a9d9f438485083991f1d1b86764930f165e02b4027880d0636124c0c29227106a12a41c98655012e09cc37085fc9d932cbc98780ad009e20343d487c718e6195442f8eb5a6a20c3cb904ea186fa05ec2f2866910b21042728cf77205e40548048eb5205617161d2954e874740642e283a29c9b0c4c2d34bef90b2025c1438bee996f40b465b90209c0f381c9bd4e25a636437a0c7d509031d388641d88370caa56f26e2ca0b046521364268f468fcb222c3f2909e9b0f42f47e4867f218d34f63a3892b01a134ce44390a1071e4302640c80d0f6a20d23f8c8d719011f2640682830f6a11720cfc19f0871171629785c487470e8c8bc459ba05e221c81043d587aa222c44290e087ab437c4439112816b02d43f88d868537083414f804d056107ae1a48f5a83cf1b8c45a88fc831707acb7041178a6e14e46e240b59a663c2a027c117015a489c59780ad022e068402783d5231e2424989930e809f2cbc69e80ad022e204c1438e01009e4c3c989890525d60a6a027ce011a7a2cbc2b08747015a045c409828712b64c3c1068c7303ea235c98987a91da259e43858717229a0ddc3e5862503ce166c3e5818b0be23bb402787c900da02d20f3c1e7009e19ac2f84de1894603626d3c813050e4844a0d96932af1361e7c1814321bd34f60568117165e0dc40d083bd176a4c3a16ec2dd212134ce7a381491eb532de0a48f7697d7007c9c44a67803210e2426d0591b4e3e0c86e803f052a4edcb3047f1829e05047c6459b82fe078a2c7cddf1c3e0d6c6b1452d8f1653da14dccb71a6504661869564822f4c3c05681170f6a0a0c6c38119009a166c597858f0e8e158446b931329ea1c2c38b871b1b820dfc1f283112d8a0a6c0b48a9f0be259e4a3391f101690f9646b830d069f0134533429b8ac21d1c02683110d0504666c3930f015a045c3da859b165e0f943a3856111ae4c4ca7a870b0e36203c6e0811905362cbc4828283069e) (q (ReplayFast.packedGroup 6 0x1386144828709c22b7a526d2af1c1d292e5b38cfe9407140450141c39dde16dc38481c2944b50a45da4a13917a37ca249c4932cf6025a4fac947199526fe9b38e1c927f18cc36e899c91eb16bc62248f38d9a5bda04ac7e1012923c65b68c11181e53cc605460787f2181a476c22318d12196ad78ca088f311e4672484d97b231dc5ef484782160fe47c347279a062f2c6728cfb0e4e571a23ccb5708f22e2a41ec53d0d9a157c7ed482b8a3650123f2c22310c91c0648087e48b9b291438085cc8faf03743eb47e5844a29323ebc3f11e411f5625382708f930fe464445ab8a2a16aa3afc6631ffd1ce649d8ca28dfb24ec67846fb9276340a379cd1f001634ba354cc1719ca481467d466f8cf606bc9d646558b5e2aba2f3c22311e1172e24c8cba8b3f339c49d8ce482731d040ef88cf0272316a2cdc94319f5161e4a18c168a97043411180dd26b65f62298c943127e3442296c22717a1143e2af86d90e82077c46786fd25c1141e0ee92f68a07089c74044f997464be49ae43a39446289451a916f0745124e29083908913305c49d8c1887470e8c301447999f6481460b4437844604349a691972fb110561fc884924dd102e39e840a881f1b6c47e87db24b5102e0ee88d32726265451a86fb1495101e5f68b8c87cb076c8ef43df8446076c1ba43db8d5223b21eacb8912862e2a15ec2bd17c90f463af97ca876b4b9c972407180e246021d1c6f30d0901b636f91b900da02c21c0c3c9082101b6036807123090df64508c5a86ef1b440d781fa86eb1b4492381af1d450d3e06e8baa866356ec67e42dd8446301a167ce291a5e05346af42b9908e5f42154c08b23c50a7e3308b56853b05ec208429b964e2d445898b3b2bce2d5a120c24108f232f20f1cb5903c62c9a120d4b904810976a3893e28483140c602420d835e2a72101c84918ed07d631d824a83c7141c5a241a18292053c745416f829a3c220b3cb5519c6190467740b5915e3ae2056c6c30a1d029e0308a7e80e715f4a648768809f0dd48d84007809e01cc00383c5165e029ca4081a12959001e0278073015a029c05a8167226e001c3b9878103c652049878b2f106e05bc6d3838083c744dc3ea80751cce0d3c987416f82ba4594250815d22ca0a14b04949d03c5059e0278073014e0f6ca40909c816b013c03980a700ea02d4733816f014e013c03980b52902294459740b5809e01cc053948102ce02b405380b5287e013c03983db00ea0a14b0c94bf0ee61e0486a83911be102d603980b5009e029ca408167a52e2cba05ac0ad00e6013c1e897210f6a0f6c05382852c321e041c88b2e80a300640288ae0814f4c3c0278073094a127c1208ba9165d01ce0278073014e02d40b382fd08250686242882a82cf02d40538073009e0684a5391f90fa61f5c0b38d8b1f762adc2b0961309124c547954167809e02d405381a1294e1f543eb87d300de399c8fc807309420d3c05b92a109121bb4b909613090a37c46fb83b502ce06120d0c04f060202d698781a1009e01cc9d580b48343013c17d80b5261d029e0278bf3014d06162458ac282cf13e470f40a7814e4c3a08ec7b506fe20f2053c04f00e6029c08e80b5165e059c03787470ac24a5c68588d7079e0d3cb9081e32541059e03783d3298a12849508d312e4104760278301016b01cc0568b2f125a0ebc2cf8664814f02b4053804f0f9a0b243d48285137e1f3416487a90ff21bb4142880d300e52541ee845d0a5a45d47a0913c814f0c0c0274073815a02d403980a7023a0df4207411d80e6029c02783c702f605dc81688732065029e0568073014e4e540b380a7015a02d4039943f009e20343e9885f294e04740b7d0d512b5059e55b85fc814f02d40398b2f014e3804987804f014e02b4a1f8d0b2626256c1e7816721aa01bc024817128f6284c5eb4167850a1f343d496790ff1029e056943f02de4c3c02780a7093653140b3895a823b1d143e982851e820472039c073016a013c0568185165e06841e1840f0bfa0dc41bd81f512b61214a6b91f916ba0bb45dd41f5a0ea3dec1d6904e830b01cc05a804f030a17f455b8b2f10564c3c5da84850661061603980b5009e02b459781a1079e1494b90930f0f6a4a5c2b087471c020a14668931323220b3c1f280d9291606120f1c06f0de25bfa0b4c81306ea1ed4584416780de4352039c04f0fa602b440680b500e60f1c42e83c72962238c4598931261e126c06c4073809e02d40b480ad101a5c843da816703c601cc59741e38fa6217ca53934a82cf05a40b3418f88be12aa0b4c7d307a633520b3cc812e4104761648d45300e23cc47d913c816b013c17d80b481e33b04755844b1db900ee01d8f4a816b2cbc05a8651261d02d6597874705b604f40278285015a20343e9830305ea0c0498788d7094a12a424f80a710be0b6494e80150042009402f807b00f203c42c4883b2a9620d463292b1068610f43d886231f9e221c886904d1939029e1ee894c80e71f4c142885923a5013e597804f015a01cc957930f12b6029c49680b502ce104c20a837d06f6216442a891b079a19bc04b8905176e35e45e640b5814e4abc0398b2f015a013c40687a90f8e02d420988590796117205ac04f015a5ef44068c730f8e1ea4053807312b64c3c9578b2f016a50fc2cf80fb06ee14c410182dd264d) (ReplayFast.packedGroup 6 0xa240118aff118613c4398894d2cfa13f495e8a6b135a2b7c4aa851b047a2b3409881a502163dca016cad3050600b400d8289039a3e9407882708a6b2bdc29c8af715a60a1c144856b0a6a153c27e84d715bd15ae13781228a9f2b4c55884e3050e00b400d82891556073441185348a732ae4078cad3005a006c091826b039a2ac4141801b0512008c136826b15462aac0d6853922a62b9c058808701e23a942228ea88a730a0c00d802905122bac07f80df1e223c542228f168a6f2c0c49d8afe8a6b2ac45698aab2eda2bfa25cc0ff0711048e4658283005a006c14481d50246188a194c2870506174c25c41238f1a1dec46441178ee65032081c70b27c9025e2b581232a4100be2dd80e1105a20ec0818f5e805705ec1c4401d960200744a18afc803b00740159387261100ae984801d012e1e1c3bc865b0dd23b3408b8a9f106a235cbd592cd1c86057c0b5948d070d00962df89ac803b00ac5568aa7003a2acc0d28535035e06b457a97d715ad0076012801d00560ca405787870f161e3c3c08779157e021401743298056025c00e8025065202c437687f31902195c98443298f0e1e2c3c787810ef2293c017d4f70056025c29a801d005e498cadd81cf15d23ab43268b0f0ca63aba119ca1f20d500ae119802b1a621bc404b87870ef22a9c5598b0109e24c243ab8aed106a4d12119c02b1a621bc429a87870f161e3c3c08779154e2acc56b97d529ee2c0404b85350f0e1de43ab8aed106a037c32388271ed23d9c32b9702805734ec13a80970a721e1c29b802b0f02009411981310c4a21741058ac6846734c469987870ef234f43a888351a620074017802b004a08cc5b983890952129cb0042339a620e1c69e8d330f1e08cc5cf854f0652063456288bf1ea22aa4559454f812e1d148254233812e1d143c38675005e00ac30a860f1a16153c19482331dad153e04b86570a6a00740c6854f158a22fc5a190eb21e243a44918b069a7b34cc3c38779022e2a7c1ec83cd106a0e1a699c0970a6a14e4ba44d318de2025c00e802b01fe34cc6988d3b84d64c22699c01d00561bc407f80970eae4c22698d43704e922fe1ff8aa68a9f0a340c642698bca4a7a12dc7352f71033e134854f04b64fba065c8bf072d01de06780cb00ee04c2694cc211a522e821edc69d07b5291e1438a469a53138c61445e99c7a3bdc2f48ec2943f5d141a38a1e9a3f347c1ac83672049347e7fc8361200134761a990b095273c8479183591e35046e08d83e8851b3cb41468a929a331ebc77f4a0fa2d6283a39bc73724b110b6bb7943308592dce1e083bf1c0116fe8b789552e8e16fc79a49ed84462dcc9e441298c7e1f844f6411b8252046a68bc2232c15339eba7946488ef1e7c9b9438ba8264fd41c54449889211da66ac7e11a2d29a6534834097ef1d045fb94d0996f3ecc836867f20ed320629b85350b4131be39881b311565e4a5d9cbb32709319637689dc978706bc5e1974693c30adca9789e107712f363268bcc98c7484c4ca4a6794ce4f9a62fc0871bc9313e48b8f02918f495c46342a58252025c152450f821a143a622d21118bd22663bb843c8d0b1b44342446191321182168c2d305a21dfc010843c98771b740ed928f035a351a612d1f91a512fce36b93a497db5874aa349bd804226f25e6c40126d5297652f919b14ba255452d9195044606bc0ed928f2e325d1a5cfc779173d293668e85b71a3102e605c965893eb10041fc8c1e817302e43a589f525ba595a4ffc1b313fd02260448d7a8a9f0794134854e93eb129c4a249ab856e42a2377c4a71a19047e05492830dde079413489ab094607140df849904be047a405cc250715047e018880b023d1d26134940884bf1d24a56825f2ae5277646c92b8820f1ac446e8992817302e4b2b80d9020e02e4b2b874b11ae4b7c4a2c00715b613c4315c4e31995151632c8dea81731d2c987874b017209e4b2b8b612eca1d2c00387252cb62b4449692c9094a256a260ccc909d6343205cc0b92cb10ede68184eb1989070e67884eb198102e6b2b89450e96126c46b92dd0dae001c39292af13ea08942758b012cfe2f345b38673117a1b8c2528a1312b61cec67280b90a8a59e43f681c319e24c4c4988a4d19f6190c42084fd0bfa18ac15b83f714b62774ac484c1076d2f363a5849b2cfe077400392dd13ea13ac5e6945719e12f363a5800725ba27d42758bcd0c9218dc67291ed19f52f3624d94492cfd2b4665684eb197525165688b89128a2e2a568c74b000e2b4496e8bbb96fa13ac5c54ad18e962b425dbc53b13a12ed627984e719952eae06e84f3047120f61fb928084bb3bc412e972a8e031cc438044278c5220f217cc2f9084d03160628dc48b1b0f5c69e4301860216325c6c30323212d762bc91ac96131b34935469f8d6e1a7a50ec44f14392b867328d4a814f051c0534ac387b2492255bc0352319235693f91d083cf23540f342f785ee34c20aec15d22c91afe35f8f4093c75b044f14aaf8d6e318a2e3c8190b8d267636d899c92f310046c9469f8d5a1a7a1abc35712f11aee3268c3a819f1aec06746c985ce1b223b7c76f25650cee2e4833a88b70b9c22d48e58e6623921cbc3972e2d04ae097809702552436486934e953b13cc00344f9822213e22a5c63b0a9529fe20493f094a33f4c875867f21e5)))) (q (q (ReplayFast.packedGroup 6 0x40d45cc4b5396a637646f483611bbd2d4e5a9835906ce38ba5a9ce5506ba387a2fcc7130e222d4c2fc8e4e859b0b3448a8c4e9d3f3f7c7f38be71d222f2c29e84f117bd3a465ed84f119e12f9e5ec84f119c926f6699833d2d4d118e6888be71a0a4ce465241a1a2b226f47b6416f82de064c0d084628dcb1d54bed875a88c73a4474f41878422061c23186e49d533b44876416f9d5205ba768c36720b92a4e7688a9306be41a2768ca9320420d947fc4ecfab4e30da73fc0c300ea00c24f5c92309bd06860d089eb032538b65f180b91a0d2d4e73f8e7d0e3918367158e2d0e3906864f581a0819f1f1c067425d8a3a09722dccb5301722c7a1dac60d0b7101c603883b5016101c60358070980f30141498c069d5b251c60b4e639d5a2cba711ce631102388a107c20f04f13b365a88b4b0a7a2d32764c29312893a460a481431d213aa60a38ea882df3c340a8816e85a311fc1684ec780ea4fe2761d5c516253af631f8ce0992b46a416c44878e8e11f42439135192a2b12181c30307053ae633f8a4a8e8b1d14af24eaf906e53b22f0c5e1256d0fa675783e89d6b127c4ad4eaf890a0f9a0e0c1c100610ee615b83b89d5b54ac2fe4d41835e58bc8b48baa8c7b1b2c31e8d409d5327ac786813f1e993a9622a8ada9d47001c5f0cea317c13a2e33087351d1513a65da84e8867b206419e4ea3998e13ac6844ea18f6a3992206c79f08193a567f988811fa93a2e2f985f10f6a16cc48e4589956616226a3c053009a0622274cbd109d22f92202d0db1eae0d2485d43439a8e5caa0c6c405031900be1a1802e9d030d0c8ce4a9186862a42364c3430d910a761a1829c9ccb0d0c92045db8686176a2b5c3430ad539461a1942c87170e2c0c64bb397660632523ca470319151e2a3818c941f0d0c507428d86860a32726d3d70319390e9e9818c95ef2bdc0c64af595ea0632405c80b03192ba6574818c82030d0c0804a258686289212ec34304b90e061a1838095030d0c5404e3d86863b1a421c343108538961a194cc818b0d0c0624e2186863f62709c34325e1242e1a1890a9c1f0d0c89d4a5586862952703c3431c2536266c4818c9b07360c0c64ac5958a0632079c0f3031937061a18dc09afb35f40c642a5854a063268acd150319336666c818c9c030d0cb144a6d868629b255dc343157537de1a1942a94030d0c5004df586864e02118c3430461282e1a18a0a856b0d0c15a4df1868655a26f5c343202537961a197c49b8b0d0c8e645eb868617aa4f8c34313e1369e1a18f9e91630d0c4584d93868645aa6c5c3432f5935ee1a195929af30d0ca1a4d4b86865bf26a3c3432d9534f61a196ac86730d0c19c4d3bad5e0632699c3432d0d34c6b03818c9a3f57640c64d13ac1e063266ad5f3031933461a191aa81eb03d40c64c818686533a633c34329b931161a19452987f0d0ca144bed868651c25cfc34326612e761a194268def0d0c37b4005868600123b2c3430ec927761a191b0906320c40c6437f86fe06321bdc37b03190ace1a182b286e70dcc0c6437986f2063207dc0fb03190db61b6818c86e30dc40c6436f86de0632196c32d03190cce199818c855b0d0c15642af86860aba155c343055510461a1841090770d0c41d41058686041219fc343067d0cf61a1833c906720cc0c640ef81de0632197c32f031924a64659215030d10161c38389080a5512469d1530dd21d0c32b959f18064dd48af85630e0e04bc12a96ef125226444ee946b0fe612fc20983868e7f1cfc4698b2583ba45cc8ef402f827a00bc0c648df91be2c940c640f981f20632017c4f3005d15d679d8c09276604344c1836124a515ce4518abc82b715d42b9815a96e746dc5974b43856e428258ed6cf00612c6ea8f8d87069653f48874aa19e420d847944a51954229441af83611ece3dbc33f8f1894a329441b58f12961f2c6c20c8b1c960f47949344aa1aa3e2a841b18fe3221e19fc8914b01a22a41bc1ae90de95fb347c8188ffd06ba4082067c8190f21007600e80ce948f00745234547803a151a57bc01d20f92bd600e8b9c95db0074622411f803a047a574c01d17d9239e00e88e68ad300742b44adf803a506a485c01d12152b5e00e92be95a700746684ac7803a383a562c01d1af103ce00e80f2955f007455745a5803a169255fc01d187d2ace00e91748b8f00742e34391803a0e42558c01d26c92ab600e973c95530074a174aa7803a59e254fc01d2b5903d600e80f4814300740504a4f803a3a5250fc01d29d526ce00e92ea9247007491f48c3803a319a45fc01d1a25217600e89b2906f00749084823803a45323d0c01d22ed1e4600e879080630074018478f90da3b9a3c5c7df19a91e2641394688f0f1e1c842834d21a11e1e1b3835520a9153e3d0854f06ce0dac79847818f0241c492e90e08f031e041ac836721dd1e06842836120bd1df61a38ebc8ef341dc843836120c51d5e2778be48d9306341c494591e5919d600e86c725a609548b646239c4e461c6d0400d836a0032307c3792361174e1bc82f329b515ae00e877d106e1e244068cd08a9f42041b28f688a7315ec364453785fe0e0a29ac04b2c6904c6457903a82470074016975281e3235c46d8528805b4aac29b828305122bdc5698535005a03c4091869b15622ae41118aa315a61e3414180290ef6) (q (ReplayFast.packedGroup 6 0x2a633980e31a0613cc6b1409f8176572c05d804d0232174c06a8b2d041e02ecb6285c504ce02a404f800901d90ac66da8d73046a396a133c6ad01765b1435b88fd061a12d2076c87d1b9d02ee35686b50b4e1ebcb4c8b2d01763d5435686b50b4e19cc383830f09561d64076889917bd03b67648b2e817702ec35686b50b4e1ebc2d18b2d0ba60ac205dc6ad0d6a169c59680d501660a0c18780bb073e601c076420f8ce6368470f8d5f0c4638d422a8235179103b662587130ce631ccb699313041e118c07686230df503b607688751d11083e38a87130cee19e4b5494fb09bd03b633b86730cf210fc231873910ea1bec133867f1b6502ee35686b50b4e2d9400a8c4b061e1ebc59680d50ba615c414187130e2219dc33986790d6e1ae41c3820f01320acc21f83eb114a1f9c9898791065a113c73384ab092a02ec31282b91b6635c47388e851a9e03b472c444f8e2a12842948e23104a087c3a487a687d736d46a88e731ae63a1c72d80ed846a03b2159c6770f5e02641878a470fce12b4aeb83d085630acca918dc484cf39cc6d5844f1c75035633986792c4a174c05982830e2a1c4c33b86790d6a1adc35c86ad01aa169c2d187af1af60c2c1b6837b0562000400a801708ee060c209851f1896099c13a8657026619a426e8391087e0fac1e384950482391c6d48ea51cd10fae5af87cd07d519a638986b707962d7c49787e707a1099e38a87110d72087c334812f2a620f2c133451f8306104c38a871304e235f449b851f095524de33b8679087e1adc35c86890a5e125425544778ae2355c6e78dc71b86366405f823508ed035602696c50612035435b86ad27f612d206ac04d06120ac43b98715173a0db438885d3050619e404f803101aa5f1c35a86ad2d8a168490b8713030219dc35b86b9082629cc0958ae9126e10fc24a82411c8e36a471c844715b5174e35a86ad2fe2174ca818379173a169a2e9c0530d6a1ab42e98b650b4d174e18685d28bf309e46e78dbd10fa37322e9d6c52736561c107939b2b0e171415080530ce61adc35693fb1149083e3398da11c3e38bcbad8623041d171638387150ce6393c6d78e831cda17e422a9002854321f4743420f9c6a115465540b38166171432f87110d6a1c1c356820f0bee1ed415085a7061a3892150c5d3037a0a82107c0b30b8a197c2f2820f18ce0c2c4b4420f8b8a1794059865f0d6a1ab42d3820f12d3098c1a5420f861245420e7c001037b06f46b183471abd06f61a983491c3d02ce0598b2d0e221c1c0e785f70ce619dc059965f037a171432e86731b8e374c75c8d9881671c4438381cf0bee0a0c33b8ac50b8a197432f85710d6a1ab498784a70fce02cc2d341bd8e221c1c0e785f7050619dc56285c50cba197c35a86ad037a083c2d387e7261d06f62e2865f0cba09e40fb82750e221c1c0e785f706f619dc2dd87130ce619e44b4965f037a29dc8a78bc51afa10fc5a58c3397ca13945e84b4b9b4a396c2278e3694ef02e46848c9f267233fa0decda11c4e38d470f8d5f08aa08d40de49698bde09e23d3cc330172453a0e7c5c50cba0a0c33c86b50d5a014c57b81cf013e169c5b285ef894e4c3a0e7c37300020dfc2e2865d0cbe16ec2b886730cf209e4b0a80b31b9e371c6e18d991a4a1e7c01b853f246a29dc48b840c816709e46e385bb050619cc33c804d0166073c6e68d990f32011429f8a17239617bc3d3837f04c60de4b048dcf000236f4bf28d768f4f371c2dd87110e0e17dc6ab839f1b86000411a91428bdf0d3400745c58e221ad438386ad0bde17c42d185a119020dfa007c6730d6a1ab46ab8dc306d60d4c1af8dcf000236f43da876f2f7e003c6928d77027e17142e9c30b22a117166928dc70d6a1ab46e685a70af62d2a1a6c6732c8a16ec1a6805304c634745cf80010bb21ed46bb8dc71b860d1c6de95031d76174c6e68d250b8a36e21a6cdb712d20d346e1800106b21e9c6de434d869a370a4b4c9691a3b098c4578dce8f4f59142f286730bb216ec38a87130e221c1c9ca80c707820e341dd8a811a4a372c6e38db71ba21e9c6dc4a7f94fe163a266c4cd1a3937a67a28f53068e3d826acc405099a3d2265bc3f12a0d29fe6af83591ab112fe1e084be8efb437c1b2905c83d742fc0f590de89031df475f419f91f61b1c240819e899b0d7c1a38f3e899713342658594868b0d1465b49699b9e36dc1b38dc29133371c6cc867f1ba51e2e35c86b50cf237a21a6c34d1b6d1e1e3c38e168c6b022c16642ad8bb6550a155c2ab055a006444c45cf8bca5912012c223004a4f22289d39d1d8a173a162c513058901b6399806c81131934044410791ae041a287c6350a1d014602980508eaf1e2c4b444eda8be2a52090c12114fd120e276875688c318cc81e428582be5e72023c0472bed033e1428e7e81330a1c06740978132025a182c48308c105d60ba830480a3110c02840d187ae0342370c8dd0dc12abe18c90608d070c6434140b3862202ca2b4c56915bd1af635e8aae933b18cc4ce4ee58f9e4c8a76fd5d525664c74bf44ac98e162b22146ce0705193b7639994f12b6655bc8e88f2d0715320e641808716e93b5e63d810f19850d2e000834b068e0d54717434b9c3e0d2c72a4ed189e613b465140718b621cd40384d41914635026f4c07d0061313e89c8df49733) (ReplayFast.packedGroup 6 0x3c8e78cf11a06332c5e59271097a38ea007c00b060e02ca005c06901da027c00589dd061a0c3c59880ab0151002e034809f08d6117c007867325660a0c38a8713001617642ef837301f2000426f975f009e39547208e79097a2d140a881491a9a58246c8404f910639ec48c8e4a8017027c2a1846b08be03b4007867300d24acc2dd8cd7023224640058da11c5e357c70d803d009e08d400080bf097a03ac27d94d28017027c23580ed0232003c66b891900d2150c22f867325660a0c33b800b1aa635bc6b085dd009e2b1400084bd29a6255c4eb97251ae21f1c1858d6c813f19cc03492b30d6a1ab4903830d00b62d942d4865d0f7619dc46486b7013d04063e48b5081db01a402d86730cf211a40ea40b380d2277402d867325661eec14187150e2219e435a87070d5a1dbc30781bd06da5e342128593082602cc1e383c516be16d46ed40b38e2a02cc1e685b50f1502ce35a86b7059502ae03492270175027e47e930e81375c2c5ab400f80d2016c38a8713001e16445b2830f08be277407681bd0002137c04d8e1b013e387a04dc67300d24acc007830f13ba016c5b2846908be1c5438980ed09be026c07c830f041d026e03489dd01da00042c881bd0ce6519c02d92b30f760a0c33b8707084a151c66b86f3300e1f3404d813d0156002c6ad839b1ae102ae70d8da11abe38c44038bc68137335c04d8da11abe0b3c11a8b228137002c04f8d60801f01a433992b30d6a1ab404d8d9313ba128c18680b3166216a4007865d04f1026e03486730156164c0de830d240e0e14080809b1c5639dc00588831ada176473e409b8ce601a4959830d00b6164c0b182c1037a0a0c38a8679054217641cf85b50062026c8a991c88617002c4448d6a85430a8443e88891cf10a86714887b1c5d06f633992b30e221ad438386ad0ede0de42fa41638ce61ad43568dc91b9a222443d8dbd0ede373a080c707042e129caf5930e815701a43dd867325661ad43568b310b52197c32e80ab240e55fc2f782791b3234946ab8dc3046a2e9c591808516d502ae034867325661ad435685a90cba197c2ee8307261e12a42fc40a9815202ac66b40ed86e60e7c21240bb8ce600041a585d9037902ce35a86ad0cbe563204fc4bd199501a604f846900d102ae6b783611abd02a6054876d1c3d02a61af836b1c5d01a604f846b015602a4034830b000238d404f8e5b068e0dfc74385431ce614cc6da804500a602cc6a8845f0002396c38a87130cf2137c72284bd032e02ec6cb80cf1c0a0b8c61440bb84fe0304bf2806121f902ce05580a91ce601a418580011c6a396c1a3837f1d0e1e7c6da80450ae20a0cb048d972fca27548da853f0b8239ec2ce82a11d0502ae03480b30d6a1ab4a8183790b4e05ccb2240a980d20c2c05985710152188c6d08e2709620114510896d01760d2cb22943f027a040416d80ab02c634bc7198d7e8177387c339837f017638ba054c0690616000404f8283015239241a3837f0a8639bc48c80ed0642083e5ab8401186d02a603485710676369493884b1008a28844b680a9020205e46e14101850619e435a86ad0b461684640820e815319cc5a8830b00a6027c059857101520d2c08083f107f61ed4a1f89f11b0a3224bf984a307ce0bdc69b40a9813e19cc2a180a8867701a4185800100a6027c141834706fe150c076855b0cfe2464190833b2c1235d4bf289db12ba10342e0887d1b5a16746d7433b8cf2348c5ab81451aea033c6ce82e3186d0c8633c86b50d5a083c2d1817911310c2e059945a81db01a404f82830ce619e41bf854301da083c0548b5085971f645af420f813603d2076c6730d6a1ab42d180a916a205e46e780bb9232340a054c401186101a604f80b30ae20a0c33b86790d6a1adc35c86ad00d2169c05480ed0de6335c08c820f1aa635a46af80bb0962601ca2e8a171ae200048f291cb072a201c1659725037a0c846ad8d6112a212dc220848f1ac9083e66b86730016368411a8bde823335cc0058e3481db02cc33980a919d61ab435a80690b4e1ebc0768e731ae6396c2e481191d0d03b605486730d5a1ad403485a3016633ac076955301aa0db4000847703062d4406f8bde81db554c05dc6731ade0d5c68140a98d5a1ad403485a70f5e027c059857101da02ec2b880b3013e1ab435a80690b4e1ebc2d180a90c4603b418592710886046406a855b06da0d5c0008477100a02fc0c1833b082636ac69f838d046a52d459189d7027e13546c684f70a5e12ec72e40ed8152188c9388d7302320354076855a823353e41bd8353000102a61f6820e80d3027c0348ebb01520464311820f841e002c6b940a9813e01a475d8cd701661c5438986730562083c67580a9073e52241db420f8c46002c05d4069813e02cc339820f05620acc1ab8d0319e202ec3398d030016188c06f806903022d5a1abc67304ce24649388cea856735bc72a82351b61083e0598673041e33ac5fa82671caa2454743426784ce172473989191c91099e6b189191ae5083e059809f01aa15c42ad80ed0176027c05992710ab615c406a80ed12322fc403485c90b3a21e473640eda4e239cc6b980410f7e1e7c2e4800b06ae188c1b6800081ab03b408c92710ab603541b58d72823319cc5ef40ed8ce60ac406a80a919d50356938855b06d602ee6a9867f1ad1))) (q (ReplayFast.packedGroup 6 0x26ec39987090036003c3748c6d17ae00a446b817d04de060c0b5817704da02a43f6816325b20e24959957f01e6067c5c08b6d16ea23b45c1419f833e33acb428c0c833f04a46088c0f221618b48964129ad0a322461e8cf481e72e4c5ed8b6917722f740ed85af022218b497d40a99db602a45ec8be516d218d45d040a981522e145c08b8b0f122dfa054c0831862337c31a8d0281075a146068c0b02522fe2028c025001e1ba4c029182804b006c867800f0dd231b45eb802911ae1d1c02889352d264c4c2b084fd0e1623fc5538baf01b2460c3aa81cb04da05e432d97e90f5e1fe49cf81d9010602a401280ed99ca32fc66f820d16fd02a667d8cc31706083467a4025804a2e145be8b81171619545b640258e7a26746168bf9004a30c2041cbd916d22e844ce8bdc80a3006c867800f0dd231b45eb802900a22a541c392e90f5e020cb7596e71562126c22f8ac91bae149a028d0cf0f8e006c00786e918da2f5c01488d700a24ba43d78aa702c62ac2028c6e9001e31b45eb97e900a24ed449c925080a3433c00d86e9001e31b45eb97e9018e01443f680d7103200a43e397a10fb613f449583d72d1a06dc42f851d05265eac32d84ab259a1d5423882850e121c7c0d2861f0aba02a46068c0b18222db45fc8129172502a60548ceb170229e45ed40a98152076c4f68bd917be0aa45d040a9970a2dfc31f8a1480a31f1c46b8ab11046171a014c8d7094a0c3c18a87e90fde03644a697e9152a03b4569400fa19e006c46b86e90e8e003c0148051094a0c3c3f487ef093e2ac44118ad3023226cc0798677226a10e40cf8021004e15bc2e394370151046640c880d152903cea95801b219e01443f487ef15a62ac418780290dd226cc42f9135286e1324054cbd715290146014800f219e1ba405494b7094e12845d7894d262626ec0db84fd24123514974952b0eea1ddcbf48a9510be3114a1b880b00a22f146388c99167632a460040a98052003c86788d70dd202a49289313137606dc9048d4525d254ac14987750eee5fa454a885f0246031c2649437225e11c2054c029001e433c00d86e90e161c4c38d8909120e460c3aa80a90dd21c2c8c1890712121c6c3898029001e433c00d8747125606f40ea80f3023107563a38bd70f5237046a18487273e095c29341bd8e16460c2928270836f494498992091a8a4ba43ba8a9507ae13b20b4c25704e1046627685270f5e37fa079c7470a4a095c276939f0f5e2b4a054cd0b1a8a4ba4bf48a9509da0f6466880c710b2199c07d8ad704e100a600790cf11ae1ba418a80a928c61eb4014870b0e2e1c6c5d791830826454413886e90eaa006c29286f51a16199c1e685f7229203ca054d0cf062a003c00d88d70dd22ac4b94841313761f2c292870b0e1e460c1058270801f433c00d8aa70fe600a446b90cf0fda1f9c00d8aa715622b4c0b187f3116613f4374915317ae1d1c54a83870106014c00780a90936117c34191831806375c5648bbd023205a40dacb57166e2c7c275839282d30da4a438401203d058e1eb8d670b8e03343c140a9a19e006c55387f30fda2ac401487e715a622cc27e97a10dd2454c5eb88d70e8e03b454a88d50106014cabf800f0936129c22f8683226a375cadd87912f4e205c13897150e3a4b743a880a902332d146148c7b198232b46618ed713c102a6054809b07ea04047619131104e13ac0d78fe28153423c08c83af0152191c85984bd21ad04665a08b2b056e2cda076c0c70b8d00a648d841280371ba414182870036454c5eb8389152a00a40bb93ca80370a1c14186e900360ca454a802b84d22f5a00dc28705061ba4076801b04da31b43ae8bd70055006e37492dd15ca52dc01494370036008c0588287051213845738aab15462bbc20a8087159a149420b40ed805a1ba408c8029286e03b2014c2870506006c0148bd7097103b625380ec82331ba40168ae715fe0a1c141801b0ef6235c6368bd70aae072c575838915e6209c31f853d02f64492076caa315de2ae4555920515cd03ae71b8ddf0896369204fc09f17c9035614984aa81672d142758b56815713942788bd08153070c5ed409f97ba21345ed4083ab0e2b74867404f80d600c2022c72d2f2d00ce019830706f2394422f8053055e1dd4027943f0bd601142748e54808b00cc1bc830700a60abc3ba8e5108be013c54880011bd6555ca818673001e473c1aa92711cb638dc6d28e4f1b0a065c7248a1d007607dc84d8d36807714cc022803b150e285a027c7150e26137c26d83bd23f500ce01986730cf201a4b12804e80d31ee4b4c404f8e221c1c339800f239e0c1c01980690bee1c5438986770cf2013c06a81b5087a0db431840698dee0dea019c3070ce6003c8e787150e26110c234845f08d6013c1bd80690002137c01982b1010639249388d631c6e369415a87a31862038c0cb8cdf01163eda041c67306a6139c6b48a571aa501a63da837b055e005c38a871302d237c41de84da80671ed415780330e2a19cc00791cf0e2609fc18e84df00d239249388d631c6e369415a853317d22e9405f81970106022c0db40698ce60d4c6b48d531ae6358433f8068809f1c1c38a8673001e473c38987110bee03541b6800109be013c04f826706ae396c1588e45097a2f4a04fc6731caa0acc720855b00d312f45ea404f8ce6) (q (ReplayFast.packedGroup 6 0xf5c08c97e9018e0d0428e809b0ce6020c14d83f9190503be2b0802b152a0094389925107ae03bc18d832b264a307a077c0250e2649442b0802b152a0f5c08c97e9018e0d0428e918301a3085c13840838ce6009408087290e26494427e85610cee1ba43aa800f113e006c8c58ec303b61b445208201132a265c8ca916f2ca21a045cb8657118622ec826402b813e020c374802a813f1ba4a1b8bd68107027c37480f30eaa020c3a380ef2e3e2f5c2ea819f094e2ebc068894c833f1ba400d800f013e020c077971f17ae454c47b88d728c600940cf86e901e61d5400d800f013e020c077971f17ae17548a988f72306235ca318025094a068c0dbcac704e1068e01281a31a165d648be886317d60c6a0d1c58d1751067e3a380b7033e29c458b8c25079e0e420cfcb6f18562cac6178415240a307c5638bf881a3034498940ef81de03ce3858df9262503be007846b01060e7c04f86e9004a460c3aa80ef116a504c5eb824722a617742ea84a92bba03cc13841938f1e3baa094d0dd1da64384aa7909081e7460c00d88d70dd21d1c33a80d90436234498240efa3061ba43aa800f2b9611ac04f808311ae518c012801b0e8e2f5cb2f9153106217543bf89050e3a2b4c42f845d04a60f84a958493025215bc00a9565095203cc07780ed03b6077460240f3804a03ca094d52b004a235c37487470d8e48040ec80ef01e70a6c6008b77192e481464d40ef8536199407686a913a6139466240ed97162db45bc8a6b16f9027e2b086e9001e006c01288d728c61c1c8c19807013e2f5a054cbc516ee327493a8c92813f1ba4383875522a65a6434f846d094e49b45cc86f281071ba446b94630ad500a653f858f06be0d946ec402580521ba46368bd7004a003c3a38733238622f4b7396e50106196c06c90651dba0e1c989838b1032278a014c6e918da2f5c012800f00524b7413681252a26460c385931318ea045c464846b00a3046427640298dd231b45eb802500520144bf48a9501061c2c92883d72625020e374918302f21d52028c029001e006c3dc839100a20f5c84b931280a3003c3748c6d17ae00941c3846b001e561c25480830cc6036498988410052006c00787b9072213f43748c6d08520142041c0290036003c3dc839101b24c4c420958709fa1ba463692b308524b340b8919300a3027c0148b4708521ba463680830152077c0ed8b7880531ba46368bd7004a003c00d805100525eac32d87550e121c2c38695a12626214c42788bf03a203b429384ed2ce203cc1c38053140203bc0188a4f034503ce27682a7291a30fc0c4830d176503b600d80290dd2196c3aa870b2626214c007884f117e1c24ad0871f0e0e4b34bd58c6d17ae009444f88d70e8e0a4c16c88f709564a742a980f32ce2572c564945b0312186c36381d901da2f145b492f717bd03cebf48a950bc60c6a076c0292f56006c374865b0eaa1c2c9898853001e213c45f81d100a213f46368bd701523044885907b0cde3fa2054d347135a45bc054938b1a065db464e40a9970a2dfc5bb8c6f171500a6028800f11ae00a425085272d2631d408b8e0880530144014890918d60362041c8f1181900a601486e918da2f5c012800f113e4c4c63a81171192020c6068b6d181e304488588f10b5e18b40d786d1272e198c7f680d708de5fa2041c05109fa1ba4636800f113e020c67589c71701020e111805109fa235c0948b7518d22e0a028c6e918da2f5c012800f24a25d644a6890708d613b2014c6e918da235c01480510ea900a63748c6d11ae00a48c180518e1603ca014c6e918da2f5c012800f0ea205e4bf4838701a611ac007966501b21b8498940258dd231b45eb800f0dd200a48e192cd0eaa05f40b5817704da1c2438592512626246c01292d918ea045c46488f7093611ac25293d10a4e0e244758565148d009637480290eaa1c2c92884fd12364c4c38492cd04da05ac0be8fff238631b4007889f0036235c2a988f7004a014423587b9060e55fcb3284ab18ea145c30f855d01062f140548bd917ca02ac2bb40a9978a02560d88e9e810702540c980a901da076c0418c1081db2e145b78b81033e2dfa054c0ed01522e145b78b81033f2ddc3f08bb0815349dc0458c30804b235c8e186e918da1d5438593131082494427e8707259a09b47ff8747266a1f4442986c703b2009404a809e80a34b340bb8389103223dc27e86e90eaa1c34384826d02d605f47ff91c318da227c6b388bf2b42187c0e886c300ba014445988eb095611f40e881a300620cbc0548bc5174217a40b1c87f110a446c84284511fe102a604a85e91a522dbc61895011851025604a8083170218fc5bf409599d618fc66f40519c06153c4428b288053003c32d818323061c2c989891b18ea232c08b88c90e0e4ed4331817b0c4e235c374874708d60e246b387d10d8e07642528025801e31d408b88c9094e126c47b884109fa22cc3748c6d013e003c44f86e918da00940148ceb185a336c67481af03fd00a6007889f025223c496e8051035e00a466e82a9185d01466188c8919be32d41db87e1168500a62d7873d0ce258bca798a3f19ca1c0465f4025970a2dbc5c08b7f012a2e0a007c01b0dd2433c0078c6d17ae00a401280510e164c4c4dd891b01521d749e58c8a815301443859313004a494427e891b219e) (ReplayFast.packedGroup 6 0x4344c18691179a4072098c63b0c9a3372079c0f3125904062dc80f3a5fe2d64005933281df1cbc06f8f751e7606945168fbc81db1ce465240eba97a02ba070d049163e03845ed40c5974213cc61b409f9a1a13cc5f140998f321e5c3ca9128812b332460a85011971006e005801b22a6026433085e50bbe0a748a8838d012a0d0c62e85250ea6282c71e84e907221dd43bb8a7b088202d417d809e816b002c257409f941616ec7069615013d025600d87350132179414e866122a2175c3299153012a47fc1e580b5121213a46f080c4813f0b6c1838313062a3f742388f8b0f0e227c04f906d2a9e411a062c27120d502d63a389312bfe1ac435b88dd289e1c7413880c50143128c6f6409581320a74b0d801b0cc2454417d84e901320a7404a801b0cc20e342ef85e522a216ec18380a08153446caa7910e8143454405480a106260c547c587872a9e21e488740a9a0e6219c83a409f813e231497184430f0e0284b7987c3136e479453182bf1f16017c5d640a1832a428a04fd10106a2431a04cc01b0e6a4a7c3ad86b10d661bac0bb82710822149449a89311b165bb200dc00b0036470c41d809f0d5e1ac437386eb013247fcb228abb02ee05cc0b0875b0e121c2c30f89310796503c83584e905261dac4579645027a383c05a90790262403481f950508b5026600d809f0d6224bc38580990eb5027e3ae809982ee591204ac0c7077a24cc8aa8d3c80d313cc3ab402b9e123c2c1a38f06803705ecb22400f9a06332c2818c168017002c012800f113e006c04c841300562504989884f10a622fc24f84a9012a01a40544095801e006c46b873312ea020e45a88c280d3009400580990826127c00d802b0dd22504989884f001e214c45f925111ae0254034965d112e12443a24069812a00940058099082612a400d802b0dd22504989884f001e214c45f81d111ae0c1c034874501063e9204ac8d7013200ac374800b004a104c189800f11ee290ca1b855309520c1c00d89412626213c42988bf013e07440b180948133002c012800f0036246c38580d9230622ec56380ee80d303ac0348da308a23772034c447088a366a015c6e9004a002c2098941262631d408b92510822003c46b8747013214bc05080ed194e01a412b802b0e0e1cd439980f30d8e4cd446488d11ace150c611838881db184c20940a1801e0094005841312824c4c08b8c7501324b740b440999196129446440698dd2003c46b874724a24c4c12b8253022e1a5c8b8402b804a09c40058413001e006c3a387f3094a253406c808304a64c4c08b8c750d3e2324632873310b900669e7898680170094007801b0dd200ac00587070e161cd49898069116e22ec66988c308d6235c3a397e9152a046427680c71846359c96e829301fe1f4400c84a7162101a6005870b2626494439987350e0e00ac012800f11ae1ba43a38ee500d24accae580991af2561caa28cd9002e0f5c4318d6725ba0a4c08095bb02de03b40cf81a281331ba446b800f00d2572c00587330e6a4acc015870b26263b949288707004a1d1c050838707ae359c080915f013205bc0cf8b5682df05bc3a88e188347305c65d8c8f19e22ff45ab419f96762d34766882709e2443a04cc02b00161c2c989873301420e1c92883d7004a1cd403492b3001e453c04c92dd01d905a6254827082030f5c30d80cd09e903b68a78be517722e4c58f8bdb0c8e209c42389f921d902665e28387291a23dcae58c331da602647a340a180161ccc015800f00d259943c296710f721c2c98986e91dca494439a871f0e1a009444f801b01ae014c13180ff09be030c50295cb0ec2127c25480ed10be04043c1816917b22f945ef80a117b6209c9a04169814205a40d889c882d33a9c6908c8281db035c27e8525036e02a40b480ed036227b48858faa82d330cc1b48b0f204d040604d914f020219bc7618685149226a40508ac107f231ea050c1b5168901a6015800b0e164c4c39986e91dca494439a8025001e5fa454a8119018e1edc9ec912f18465a341eb84ed1ace4b7414995bb05b223dc538831b00d2026c0cf8c2680d330ac5d08c21186223cc5fc400b8056003c00d86e90eaa002c03497e9152a031c0b480a102322a54bf48747116e22ec4618cd3037902860d183b5014106f627697591642175c26741a382d200ac0348a952fd2002c37487550bae02820cfd0d910f23f4482f845121c105a60158069152a5fa40639183004a235c49a96932626241c1a0852501df1f5406c4069801e11ac5d4800f0dd2235c235800b0eaa460c01280690e8a082c0414069804a002c034802b001e03bc1c3801b23061ee42359587095206dc374800f08d600ac012800b00d203bc1c387b90e8e31d446480d91c2903be23580d3014316344a64069801e11ac3dc800b230600ac012801b0e8e01a41c3881917de31d442f88c9048e1f4425480830b11026687190e11f06467c86e408382d22532034c00f08d61ba43aa9183004a1d1cac385d70952253406c871d04a609c2005c02b001e006c33b856100d21eac1ce80992d3204641a5854300164ba2034c00f010611ac03440838e261c54388802b0106183443c8e2e81071ba42b0802b152a1c4c928811907ae5fa40638341052619dc33c801b01de50f48be84a5014212a4a1b802500561c4c9288561152a))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc97988db132e28dc65d860303ba067a0c3c6db010e157c2c0840f1456236c4af8cbb03ba477a078c2431251003639983d1117a03b407892192dca4c34006893b182e063467884a1030e32ea0c6c22312760f443749153286e167c67d8e8f03be128465d400d8e6603c4b72930d24320f4400680d3117a03b444f91c30c4e1ba46888c190e6213c4111819319e637bca1b8cfd021a152c0cd823d047e069406b94f10bba0634430813705723e4a0c6c9c30319066e086899f135253943818a99083d064e39880df104e49ec4d289a914662a6499440f187a222f407691c30c4e1ccc20381ad01e2344439884f1032633f40cd91532dce33cc98680df0b5e209c623419b81e20f4445e80ed1a22101c465859f0db6066c13697551831066e1e8859f01e2064c67e88bd01da34442788407035a0034069802d116a22e446591c30e6619ec374930d04e2199c20a9205010e08b42dd8c910d7a14640368ee11d5614443458a111dc646d49058ec1141e091c4e1849f260d064e1e888bd01da03c468884f1080e470c39986e92b3e196ca1b859f261a24947d18c5f19e503c61e888bd01da101c0d6800d01a600b48e1873311961ba43a1893b01e2064c67d959f0cb650dc2cf930d04e23a444928fa3010e08b406f8dd51d1a3a64345886710f23bcc74d87c710b9064e1e888bd01e23b4449d8407001a034c07688b52386189c46587330dd221140cd859f0db6157c2058cbb032631b4136818302da05e47488c1711be30f434a8c8f13860b120c9c4070db64c3413880870326160a0cdc3d1117a03c4768893b001a034c07688b52386189c39991532dce1dc485b8e91261a037c2d7819318a628dc51e8a2f131617444408156832704240878c8f0a3216ac72640f192760f4445e80ed080e06b48e186270e6603c467d88450326454cb7390b719e24c3406f85af0472267c4d189a5146a466c519914103ae1744ad5810f186e220443c8ecf0fe643820c9c93b07a203c467d8845117a03b420381ad001a034c8e1862711961ba42cf86db0abe102c65d819318da4c3413880870a2a04242c1419399f6199c85b8cf104da4a6c60b9379146d03c61e88407117a470c39986e92b3e196ca1b859f261a24947d18c5f19e1034e666893b199500361e888bd01da1ccc37484b703364c34271800d2b3e50dc2cf80d3080e24947d180871d26037c06dc6fd19e5034e1e88733117a22d490c84a1096e03b4120852b087643d420c8cbb127632f2006c3d1117a03b427184b70e66003490c80d311ee0f4425082410a56441443c910681a71ccc006921907a222f407684e3096e066c8e188cb0ce61d0c06d880d01a6199c0788591040a2682078c3d109420904295910910da4412069d1c30e66034c46540db9172470c39988cb106a034e2ee821129fd00361e888bd01da138c25b819b116a22e48e188cb0ce61d0c13880d301b60034406946b10b61f443e785e1049e4612006c3d1116a12dc06d8407261a22f401688b92386232c33986e90e86003455988350f22454c2f0859f00da093c043939f032500361e888b5096e036c45e8733119619cc3a1881123ce0034409824f04a603c441c886d21f64314261910881e30f44203930d238619cc3a188ef134201b42cf8087082d036e407890e81a70f4420388bd01da138c25b819b261a089445a80d3121e20540789153216e036c8a293590fe630dc49d8c3881e3034c1e888b5096e243c40a881b0e3622f40768407035a066c465827109c64c3401691c30e661ba42cf8667010e06c49548beb237201b450d8ae315aa06340788ad683633ba44338eea81a70f4420388bd01da138c25b819b261a00b445a88b9238606c4069859f0cce021c2d98ab30f2201b4774886710f23bac3e38ee681a706b4271889f0e661ba43a19153216e3854069923b0712268c145954883630f4425b819b119609c445e80ed09c600b445a88b923861ccc33987430e3a08ac114824f04a610fc0d88c650f2226840da888710f221b487190b9097e44820dad35921ee206486441b187a212dc0cd88bd2386199c0d8918915c506c61e884b703364c342cf8407010e470c33388bd01da06b4271802d0e661d0c2fb94ef0aa200c40d881b51fc63aac43c80b7062e3f820dac3d1117a03b427184b703360e1c146832d10320ae474a81ad1d8643920d8c8bd005a22d445c85890ada1e420cdc8b5117a470c39988cb0ce61ba43a196e52dce31b432d818302f2237c8e8941329fe066c6ea838710362c320cfc69903f9065606f884518122204adb41878bce49840ef850a82ef33f464882b90c0d05be200930c82d30a0c1438a9482c72e0c3168b8081eb2c04754836106b2420202ec77d1e99009628d961d121210bc4e0874719aa35f468f89c31c9a137421887152c36334c0f0805d2c660a9469883e301ea05e41638163004a235c13986f100cd058ea7686b10eaa4c3a02ec05d29d905865aa863b19f101764848d7d04ea09c4375800b0a363934218961d2c36334c0f0885110b2210468f89c309ba1c6466a842f13821b1436086e50946061c108821702c60fb41e683c700fa248c02e8667158a2bdc6c1405d84ea1b9431381e10a9a017406b81610b364cbcadb858682c75c8454a8af52a2217644b041618c4e2d545f18cf9182a32e461a967703be) (q (ReplayFast.packedGroup 6 0x31545c59279182d061e5f28ca30016343409d91c31a06495451f8a3502aa33ec0d988a5118a18b45708fef19ca1d7c0e8416f8016343409d91c31a06055467d8be5194606cc45288c522323f940e8863b16ae2c2c3168cf08277002c68680d917ca1d0c09d81550cb6194c32b8d0316ae33c467288210e661b7c0c380df0fba38547ae413b801603646518be519f604ec68188c5114a06cc0b78b8b03a2488c7f282930c5505be0058d0d17ca495451f919522de06cc313816f182e088c0c68b570496382c9a684fd10825a540ef8cba831b19843318cf1274233920b7c6eb24aa28fc51a86271aba332c27189f71cb632ec0f48c510ea615744208f0119e104ee0058d0d0e66063490c800b1a1a04ec6658ca3182e27f40c98cba8277063409d816f19f5064e0c68c171bfa2d5c06c819519f604ec0c98cca832b19cc36f818d03d215744718c171bfa2d5c5f282230c4e0364a9b419397ca194caf18cf110e2323a0c6c18711d2328c5f28b8b035a1b742578ccf182e3adc0c690b70ca633ea0c6c6dd035a3adc61d90b7021a0a7a0c3d1c311d2328c5f2848309c6332c09d8cfb02de2e2c1498cbb2266207c60b8a8509fa14247268c8e82df2f946ae8c171bfa2d5c0778cf10cba3394287966e82ab14c43678ca3114e2f9409d943b199504ee5f2800b0526488c5c586eb1aba20aca1b97ab034503be31780ee81e33b442418bc481db0c3c6e240db88fe0bd415540d3aa564c3a056c00d165d00be29d8544801b0f44374800d02aa00bc9868c6d01b6034c3af86632dd6101c24487410446076c05680ed021204ec9e4816f132e0ddc03f8a7901ae038c078416f92aa16fc92389111242344209dc9ad135e25548cd974706ee035c071807f01e358cc0c440ed801a00bc98683d10dd231b406980ed2dd61224111874102aa1d7c20381af01b61cac94787e5135a26c42df8a3b122234446298cfa815b0034017930d07a21ba463680d301da1d7c20396eb0912076c0aa93cb2dce1c1c33180db0e86218415c80f102de01fc53c80d701c606247018bb7098a02b409d416f83b6088c36881af0e564c040fd83df122a26546888cfb191e4654b39413b83b604ecb298a7913a217242e1912b215a3bec1bd82df210504ee7cd8f990b863c3a078c1db04461d0436881af0ae21cac338810902ca539c94787e50afe26b44d789b10aba159c2df8953147604ec37f8911123e182c52640edadce1c249e5937522be54640af816b132210d48a5838681a70f44374802f261a31b406d800d02aa167c06997ab2a26101cbab848881a700340aa83d10dd200bc9868c6d01b614f431f86cd0e56034c6888cfd104e31dc2d7855f13cd034e29e863f127633ec94d855f108a28e460e8a2710f22c22017c00d02aa19c41e886e901da101c0d786d102de24ec069859f0c9a021c01780db286e33ec2af88450e7e32ec46d849f081e30dc44f83a31629034e0b7893b15fe00340aa80ed080e1b440d7813d07a2454c06d864701be063467d8195108a12240c3889f01e258bca32933f1102415c51f8a450442089429d884b146a26240698c8f1e0250e428c8d7d0aba01fc042890d112a5c6c4d98c36830f24ec67d85af035e1cac0c381f901be191c4cb899b145e26242e888812871061e49d807f010a30dc3f98a8f2e5e061cb8d418d87a2300c469827082df00340aa80ed080e1b440d7813d0e560f443748d1102de09c424487590eba29d411181db0e6a189c44f89152722036c0bb832527663e9c03f859f27460cc20b7c00d02aa03b420386d1035e1cac33883d10dd205bc06d9153286e167c0988cfd010e1cf42af818d081e227cb179301148a07745148cbd162a127c61c418d919a236c5928cbc82df3444006815501da101c0d7813d0e560f4432380df104e00bc078859f122a234c11c88f519f903b61e8800d02aa129c07641558df63412076c0ed027a1cac0d9818d0b3e454c0b7819b02aa3164653883b20ae59141c08b3e82df06342cf915301b6191c0d9893b115613c4413816f0912088c0c9416fa2a6036c06f86470e5604f400683d1194e234c0848cfd0b5e4e5c2e886991bc628b20aac0ed031a167c8a980db01be191c0d9872b027a00341e88d110336316465388d30952042467d8c3718a605bc51e898b02aa01fc10f8a732f3a227428c8d3a8337066c3848d1122a6036c06f8647027a0f442448223032a08ec67d89a52d2e455c4c48c37021205bc0ab419b9a22454c06d86472432567c244819519f506360d986cd0336036c39a921909125bdc0c68d10833719340bbc0df0e5e2a349ce853d0b9903c606f86d119cd00be06f8dbf1102144a006c73307a21ba40068ecb2386232c01796e718da060c0bc91d111bd00be1e886e90e6600343468ecb0a7606948e1862711964c34078848904d6101c017959f286e167c04381f9132e4bcc06d402f91960f4400680f1091209ac203930d0e661ba4765853b0d1a06948e18627030e344467e802f0b3e199c0439023082a17744d18c91059a2eac56092a9016e344c069402f87a2470c465800d0e661ba4765868d034a4c34078848904d6101c0c38cfd1a222c0c1cb862722a6164467988fd005e037c5188177060a2364559832d09d6034c11687a0830f14ec31386e9127633ec422818719ca454c2c88cf111fa) (ReplayFast.packedGroup 6 0x586c208425d83aa489c12e8a9283ab075478f825d88220f04b0d424f9bea2a0498f94ed049710441279395049504ee1f98b36820f04ec1218271020e099c39a80e104b9099e09d8223020e002c484874704ce1ab436f8c4104f20374142828994f22e2a142c223048609e406e827109e63c8c6fb8fa7035e0f5213ccb1316aa2d5c279921e84cf04ec12182710eb2041a12ed0572c8a20ec794413b82760d0c138413b820e002c484874704ba2c9c5b68c15182e03746a084f318223c8c36f8a54820f09e412e8107153a305a083c107153a2e2a083c26704f24c3c06e810702761cac0d789ed09fa019a09dca9d1a05041e06e89090e8e1b8c52a8f2309e63b4424d8cbb020e04ea133cb1f153a2d5a12bc05d1112416202ed43100ba0d641af8f30849f09d455a40ab81562b6a114cad92ba105be0038be1271e2514078930f020613f40b789a7094e2eea0b7c00717c24e3c4a3894501724c3c0818b2f0c86193c31b8ced16ae33ecb248c6a81e34e3c05c8eac804f001c5978027121213a2013d30f165e235c0038103125e08a41eb802711d61294078402784524c3c59788d7125e040c1eb8c452fd2009c4ee8deb14a23bf45254027a61e08a40818b2f11ae24bc1eb8a2509924c8419e8027188a2064957816f136637ca114c00709d208a49878b2f11ae24bc0038103049a145c130824f2efe256c84583ef056e0d5484a424f965e4c3c96e8229095209cc1194229a61e2cbc003891b11d60c1c274838925ba5384bba416fafd24c3c59788d7000e12946c9816f14a208a464e424d9cc64c3a125c27515f9013e02480c3009d05ce0b991508207040c987424990322bb2123c0ad267502ae055862b17c901ce01c807284830c1c475423fa1be2f0487242398e2e570a11ac6b1265908ae7e98fcd06ce3eba114c4ef1a05089e183915084431ec40ec42118e6a1d6a0ecc8131239065633186610aad040e0338b2e81132a9c3f840678442251c0818d0b24a2241400592af01120654bac8221128e332c38d87130e16210446b8747044e019c4ba86e3155a230c2fe8cfb22e2141431b811103b242ac12641958f56287a033c22116ce022444f894700ce2e2c9148be480cf08844a38b67032a3394376925100160224bac8ccb120a1c4c46b8d0b0e8e128425384a91136098410296651dca256c20c850100ce426487f82e120cd065604497590442251c665800b255e19240ca84a1094e12a444d8261040a256c20c85010fc243fa0cac721113e5d644a38ccb00162e2c5459669191e081445d839081135d6411089471996002c95788d704562d9c39080890fe223f467286f10c922e2c0ad8c17044e076c9c6888f0a02022c75a8cba82b7251c05940898442002c957822b16ce251c0ca9251120a342c40a97590fb6287c55389b30f5a08440448103982e02ce05c8be48113002c003894719ca1924005895b0d96332c47f822926d233b452f8a651152040c513898b271e035c07c866b016621644fa808902b658ea115d2510e16235c4ba8ab11be508a69b48a5b232a1c8c005822718b618f465d8cfb094221645c58a8b0bf9088600597591d45086e27289ee832b49444828d0b2eb22534108800b000e2f844a3800b000e2f84572938f0172065446b8c17199639ac5098b670d96086c56281c30936129c3218b7b23aa2e2a10dc72510a6215467d85fd0c6e14140888ad90c0a0922108c00b000e5d6427442058e0a328a0ffc857254907f687383631ec507ee22690f883f307e454a83871c1e4acc58d8361068e433433f8fca83f3592c1b0834721a507a60158f7f06a63e0a0ebc1d703d20d7c1a9901083d35da481041d7aece3c820eac1d5206240941af8f2883ab07541b58aa083ab40841b18f22833b11940ce41d3800249c41a38622839710142668d58838f21ec44490e2837b06f4ab841c188aa115c83941bd8ef20d9c1ae90e6836f0d0443193b8836b06cc62041b18422469a0d6c6431d7900ce0198c4e833f0e9429c419b862645420cac195044a0b720cac52d1725064ead28976831b1dfc3bb8e030fed061e0e381c0812f304c3218c0c806316dc2b18659005a14d40e68097006105be02b8b651be623f410a81d2823347cc3e3811910b505569dd8c2c8277323c684864f1a122f9405c8c170a12269c2538b8a820f34243278be50172305c111872515fe041c67d810d275221044228d11027632ec0ef824515364654b2c8ce514b6586c46b9313154e4da44a28a131a0504ee0838cfb17ca342405c8c17275221146888841252d041e083813b1975041e6848be50e4a041c672864b14b6465405c8c170446498495e8c5b1a2213f4a028cca827759ec5974107965e158c684864f17ca02e460b82230e4a2164a0e8cf101be041c3128109105e055c2008c370ca25962083c13b1716158c1c68be51a1202e460b8711262a32ec083899f232a316c6658e632cb1041e384941d19e22f9468480b9182e088c91c927b034a055465181b309c6340c665810718c1055668489490ddd04ee684864f17ca02e460b89a717f613f452d9195251e04249ea8b2e8267328c5f2800b1a1a04ec8e18d03118a22940d9815519f605bc2718ccb030e2d5c31d8fef03a2281452c8d5d182e04cc7ce418797ca328c0b784e31996002c686813b2386340c0c38cf11616))) (q (ReplayFast.packedGroup 6 0x1ce039912101a721d487140c795a6091a039c1691caa395c06390a300e6034c17c87af07ba03761c8824681a701cc06390a321c6031488d903101a603740c4838722fa196c00340d38fa605c435583d3070d01ce06390a321c641cc54a97e90eca034c88d82eb206203147c8813d02e205e4774911500c201ca069c0c721462a54bf4876501f20f4c83990e3018a3e4409e8e551cae06ec774806105d240c40bc9115245e531c88787ad0605031e81880d30f8e03147c890e30732019409e80c702f205fc7af97e9070e3ba405e881905c603d407e896323ca25ec15d81150bf6217c1eb910708ea43e422f80ec81fb034c06381792fd23d7c0bf8ee9006a438c17180c501fa3e4207ac0c702f23d7c0bf8ee9006a438c17180c51f225fa40698399027a03d407ed7f30ae20c3c97440f78322073207ac96b13d2100a070c443038206c47f140d3a062446c0708ee921c605fc06940e1a1c603147c8867d139626044b582e50732019409e807f206203747af81892fd202f4b5c85391b2a044c2b8910f03ee090c8e8866114dd03760bc80d391124452062c0c525ea031e97790e2818b05b481840bb85de0ba488d8c6720e502d68e892b3046a4932050d5cb08d253f4891409da386001a03bc17d206101a617182ef21462e3c88d405d80160ffc9994033803600a4034817102f2057c3a789090d6224bc149803326de1bac36f86e70d5e1ab41f6800b0e8e02d402e80f72302045c2ac8e651f0a522454a405d98820fb476f8e0100ba351c2798359068e120482990510af23392034c9090d6224bc019972b0052035c00d800b0dd61b7c62086e707da4f1c76f805d09e60a2460b405d9c1e29b455d83ed00ba2a540fc805308ce27aa02ec2ad101a361c08e8344806700a400286b1188a5a4a002c01b189a00a406383ed001653b43588c6d1076516c082800520ae0154a788c41006603d47ff8163035e3f8c1ac8fb8806720ec0bc8afc80571d540bc875880530fb400d802906be0d1c01580332e4220ec75086611b3e37a2019c02b0036489c40983ed10763fac3308f4f11120172015c0291da213cc1f68329070e5fa41fe83f3018a00cc647402987da0ca40058029070e5fa405d802b00d2415c7af406987da5fa41c380e307da0ca41fe83f3185a3214019c2a3066e3aba015c01b0e6a198474585f50f7634cc40e8eae80530fb4005801b12121d1c01580e306b60d2401980292e4220ec3308ea1217e21dc86240299026489c01482310e6a1ccc2ed8cf119de33acaa185728067242428d883b0066198440992271fd6095c838402b87da006c484802b0a3620ec3308f5b0066204c9138feb11123d3a019c83b06525c8426e8ea11d1608bc02d811a80570fb400d802b2e4220ec3308ea103d621dc7b0402b9ac624243a3881304621cd441d401b92121d1c1a180d30016006c019809d005601dc03497e90052204c11887350e6603841568f6301fa3d1a034c077020e0d0c069801b00660274015800b244e02ec24c80dd01423d7c4148069197503767a390e301ba20a45ab40fd8016310404d88a32e19028606e813a80ef0274019801b01a6002c03b97e9014202ee70388a5118a07f489140a18066006c03b97e9020e0d0c069809d00560cdc194800b1d5e0a8c3dd87b92e0a439c7a380dd16ae5ecc5aa4077820e0d0c069801b0066027401583370dd6002c4848747244e20ec11081d91fd600a439b8abd00ee134c2f08c4280ef22942388213094643545a4402b865224241c397210f6a00ac28d8e2109ba135c54f822f08be10f2015d721070e01dc09b8b97005629f40f4407790763a8439a8d8f00ee449a04ec0330036034c1a18107121213cc7688b57182e126406e822319760274647806902160fc42848cb70fae0e1cb9081cf039656a4bd387b50c4e399471f8617034502761a184f3182e041c76884991976077c5ab882b19f618ec21b4069982e088c5ab80dd191e042c1f88509196e1f5c7a495a92f4e033431389bc8067041c8a884a31da2034c099803301420a1c8a8800b020e104419a83c1077e599c36088dd013a01a445288c51052448a034c6eb030e1ccc4c940338142006c069800b00663b4441d822103b257a403440a1a2a2006c0838909044e0e242088e210a3612740504069914a3d8c06e80f28067454425181068037034c00d87471212034c00581070dd62954b228735188200cc05d80690d6e2d4ca76939480d31d1c484810701a6002c05d80c701fa01547098a810dd62954b228735188200cc71e8843033a074c0de89e52ab223141188499094653b416b970511ba0e342dd800b11821eac2d2878100d204a20e9c8a509465c14115867f20b506760ea80c71c262a043a3890901a6002c08386eb14aa591439a8c41006638f471085951a96204c9ca84d31fd6169434d847110ca3b44452911e81771bac52a96450e6a31040198269152900ce71e88430066098c6fa805313d644e40ce84670176074a0eac0d32c8a1cd408389090e8e57ac2e781d703aa098c6fa834b2271075e3a3810701a61bac4848a55001645442518ed1114a5c4a0eac10701a6591439a95eb0b9e2bf2069c1d5068609d40eb80d30822092c131823283af0754b22834304ea0d3408389090e8e17b46fb9139049d07561a1827503aa097421681d71d42) (q (ReplayFast.packedGroup 6 0x365408981f70486012e1389030807f5fa401e83890022167418b957b08260ef418b8011016e129c4a68246807b0e24bf490730022446c01e82db05c219b4851403d807a443c88d90731ebe0e24bf48011007e3ba409f80610af65ae4a63896323ca526c85183bb082100fe1c497e9002200fc17e866c807f41cc88d8f5f007e5fa400890a3293627144dc819b258d00f688d97e9002200f477485930626108c818403da0e65fa400882ed007a258c4b291e51372526c3b490a305f6454201ec0111ebe04fc552907305da01843cd803f2fd202446ca857103ee00f47f1804b21460bec5cc404b807e02f413d949b052e27140d3894e807b41cc1768f5f1b2a07dc09f8061007e0044552879b017a09ec02c803d2146526c14b89c5088603dc4a7403d87125fa400882fb0cd9004e42096dd007a3ba40088f911ebe44540a18aa50bfe0a1c01f80bd04f6210418b91f5214601941d9811512fe25f48da801312e201cc88785f30b862d8c90580e7034206ac0258fe280e70274a33403d9f2244542ff8f5f028602f4420886f223600f47c88f5f222a050c008910f0be62d6c2e1915916c500f688a8e551cae1eb401e82db05be428c1dd87cd29aa399c35f848d002a02748bd9036807b3e4472a8e57007a428c17f83bb070500ee17d90a28023004488d80732062060c4429114802f1d74003401180e6395472b801700761dcc00890a305fe0b4c16a807b030a23ec3ff86e7000d004603980c51f2204147af801120e600fc00b803b0f261eb488780771dd20b7c08e85790b865b24b5c407780f201dc8904079818a01cc00b818100760c5c0be8117000e457c96687fe80ef01cc0c0805790e6445200bc073002e03147c8810500220e2403983bb21460f0489090731ebe02f409e82df00ed00ee0828011071201cc72a8e570a6e428c02b82db1c0601e4890914b0f8e1b246b385b700761fd203cc0c51f2204147af80bd00e604f403b405780e6005c0628f911cae395403985372146004483981051ebe02f409e82df00ae448403bc03d0239015e00881050712452c901803b8016001a008ce551cae015c00887af05f202d4851401180ae00ec7f180732236036c0628f9100ee3ba400881051ebe01cc3dd910f0af65ae44b28a192ee2047202bc079020a3d7c03b8ee9006a03147c8806100763f8c02b8011017a01cc09e838d2c66102408a82af13ba25fc3d7910f12ce446c2bd809080f301cc0628f910bf601e489085ff023901e601d8fe300e601e408b80db816a428c179957e816b01cc06e803b1fc6015c0398307055d01e603b8ee900763f8c02b81051ebe01cc0628f91027a58cc20483c1078e277415790c32146443c3d7819f223500f603283b3216900ee03980e505e600ec01e81811d625b7201ec07301ca0bcc01d911b020a3d7c01e8011018a3e4405e813d1cae3ba406d9031030623ac88a886f0afa4484b5c94a112ca01e403d8971143203a4bb885bb016a443a06dcee900e6039417991b30076446c86180c51f22036cb1940e580e60474851807301ca03e406ece0301b903e6039824101cb189c00881051ebe01ccb19840913ba443c2f985c3185901de03b807281bb004403980c51f2223ac60f836d251100460398011002f01dc774401185b603147c881051ebe02f40398061006a004488d87af01ba430c1b691b3241a27746bd82af21464484887801700ae09f43e285331fc63a0422f912321f21e8c0cb8891258a256440089f32d6e0cfa06ec01122361ebc0828f5f006a03147c8806105b602f409e803b21460e9499e8fe301ba19ec07291230cfe443c90392b308be16ec87c819713ba09fc09440e588d623dc46340dd8022446c3d782db0076428c99e8fe300e6037407c80e511ee0634a9940e58076428c3d7933d1fc603e4903910f00e658cc0628f91074a31c40828f5f006a018405e813d22461e8c08d81a901ca2d744b99115236a166420e85410d262efa08dc53304fe03147c881051ebe02f44a58959142e27642a087fd0ae24ba489040f980e658cc0628f91074a04147af813d1ca6110c22f90f9159e065c13f803500c202f44a5894f12b225bc4c6897d13b203a455b81b9022a044c191831f0b5e08dc40484c317ed0376008911b0f5e0b6c99e8fe304fe04147af8035018a3e4403080bd00e627746bd8e81221e110c22f91230a6643e40cb894b131a285c0dc808b096100ee3d7828300e6395472b838307860372008c1051ebe00d416d80c51f2202f403982e7214646cc86180f901b658cc08390f90076481c638910f0a661e642bd80110a82285c8e58a8708360c7a008d207221e14cc0399633018a3e448d990c301f231c472b8e550022041c87c827f020a3d7c01a8061017a04f433d811b1fc608548de957e8237065c0d997ae807701cc0628f912366430c06d9633020e43e407c827f020a3d7c01a8061017a04f4234846b1fc6448c0cb803b221e046c33d92b30b7604a6074897312de004c8e58762823701ccb1980c51f22046c08ed2db2229046e86180f91cae15f4437912111665284a5884d7217201e42468c7d2ad631fa01dc67f0075041e22f82d081b727747408deb221e448c7f1867f0076065c87c845f01b50416925807281fb526c85140f9875a0e941d49121214622cc88340f58016091a076cc6706e5) (ReplayFast.packedGroup 6 0xe4839803b05be1f1c18a915108260f3401e8f91224600dc343403b806a3ba4008803920e640c4009912123fe430c00a90a3223600ecb2280351dd200548518013224200442dd84111b160e347c880a9028e177c88a403b85ce1da44db91e50866298c8cc8f9080730c1c0234035a062005485180110336001c0248011006a0c4cb5982170846007c10392c2806f41cc07081fa806b0de48398013224247fc86180111caa395c01a8f91062600dc7958f71221e01cc8df40378b3a164c88d91c1221d00d603583cd0c2a4faa00ac013224200444e6401380ae034c009801506da004411340158026430c1838015002200dc7748035165500de0099031002245444038015006e428c3e2903908423e4201bc0131082004479e9145223500d6009801122a20de47af8035027e428c7c883c5011900d600a801306f2134405f8f5e802b00e47c8801305b6005401a803b1ebe00dc0a19115206200fc021826b10da136488d40438022472201fc035206200440684037a0620b6c0088015006a454401c8f9100260db486187fd13b226041d6803b1ebe02f414188411caa395c01b8113048609d413886eb0412451488d87af2c6e4e7c063403780723e44009801505b6004401a915106da430c1d68b37206201344208e551cae017c03280af2146082410c83c32b0655449864035802a004c01f803506da430a01ac013002a0b6c01c8f91006e00fc7748f5f006a04fc030801101820eb43fe96f913aa27642fd85ff12ce46ec4c091152cc2044c2dd82430cce15c404781f7009500fe16d801122a100de0088046802b00e47c882db002600448718015007e3ba4030814505de02ec552911b06e634543d7933d2186117c7f1827f01821ff487c803700e900fe009801500a6438c01c8f9105b60a0c4208011007e0bdc05b90a305ca446c076859d01d644540d08b38807f004c00a801104c6087416d801100260054029977d21c600e44208e551cae430c01f911b05ca428c037899907d2560a01fc2131fc6087416d801100260054029977d2d42448c01c8f911caa395c3d78c67155e1a0c3fe8f97141a2754887857114c1005600a8ee900723e448718f5f0282004408080d12061005601c8f9121c63d7c0a0838707420b6c00988410022018417782e3006a446c85187af0f9a48c4b7a933d007e0abc4858015297e5a54986403f9fc60b6c01c8f911ebe02f400982831082004459b89c3065a1e4401f845f08fe299a01fd10700222a9487c8281032e253c4be81130486078c449913480730b6c00980391dd2010c01f90e300d20e1a01fc01300723ba40218f5f05b6004403b86892146454401f836d2186201c05f83a7064627548da84130f5e4cf47f1803d0ff2448c2b884b1000e443c8a988d4807f004400991511dd21a248518063007e3d7c3bf808d071a0efc1e490c3220e201c05f832313aa47dc161847308ea43e422f8ffb16c901de01c8ee90026010c7af803505b6004488d82e721460f148d997c71df2041c8618773220e43e426b90b904fe201c05f957f07562cd41938acb1fc6020403ad35513a9010e16d80110086438c023d15106f1010e02980c305b6004472a8e5705de0b8c88d90a30f5e2b7403a94bf019e1f3499e848d091607b424d87fb0b1645ec7c280fe807705cc1bc403980260b6c008804d24665572009d073002600e401d82db00863ba403580472fd20e241df808c808f0b6c72a8e57238a446c170807a80870bb417482df00ed00ee069804700f200ea01fc7c50f8200fa01dc047002200ec77a911a8077010c77490730ed226dc8f28013008e0044209803b14c60ec4956408d8022104a03cc0110821011e839838d00863ba400983c5214636044e289b900720efc1c4804710da446c18a8da6808700e400990730022395472b91e10626066c7f1804308260f141df90a321860e245838175136e4b1c88d40398026210401c8ee9011a0c4c03c96dc811b445443b90e280f3004403596fb00f20e2402496b3002d01e60358011019a0efc09a8b71000e4dd4a2580b680ef438c01fd11b0d12428a01cd13f00ee00fc8719115002641cc34490a305be00e404690c280730b7c01c8b0700f226dc0fb947705221e94221976b2245023618a911500220dbc7af814d165501de01f90e300ee004418a915080f30e9c6c089cb12d6018c049864d011901de88a886f2235004e00980d2808f1da414a911b1db2443a01fc8772229004e0098f9120e6395472b803f1dd2011c1b790c30ffa27548fb8873222a01e403b807b8602428a03cc2db05fa03f203bce551cae526c039c2e102ea446a023c03f1dd200440cd403f80263e448398011007e4544b2282db0b76011c18a88b12236443cb488a1723ca526c01d40479f22210400891152c8e051c2ff8b4e807f0dbc86180c1075a1ff44ea89d9235e26043b4911b007e0a548878ed9222a17fc8fe403f86de430c3fe89d5235e1da488d83ad0072004416f90a30f9a00fc14c80470f4a443c8918ed9007a4d8c88a403f85be428c16d87cd0d7e430c72a8e57088600fc246848508fe43e485c844d014e448c88a88f71f8500fe5c684ac807b23dc0c940139f2241cc7af97e90712004c01e803f1dd204fc00880732cd6428c1d98b3680e7018409f80bd00220e341dd90a305be526c4e5896b1302)))) (q (q (ReplayFast.packedGroup 6 0x1c0098c131a1213c410288b7117a230c5258cf70222345c4d689b122de277cb1783b9170e12a44ad4013965e235c01c816f2d2624241268261124e040c27e92af01e21c944a382232c72465452d801526d208a40094015928e00e4130816f049a249c078860919ca1bb459788d72d2654ac44f92af002a189c3278637125a33ec42980352d36325401b8199006100e6597829302dd003e4938b2f000e003c1024037924e2cbc00a8007040a02ac2788b73049a0a4c6848c1704c21824b1c8ce5135a22348b797431495009e696851d04925caa00ac007165e4c3c67680270c8e24b401b8205007200540d68643253a342406a821a8073009c01c8cec806f009c3138ced261e2cbc9578037002200d401cc6432c2d00460088b2e806f0054017cb2f0206001c13989270a3a02e45f04027965e040c27e8015124e00bc28e80271a122e2c4d38c16804f00540818b2f124e00bc28e8273261e00dc5eb8007122e13c481d8205094a009a01bcb2f020605bc28e930f0de22cbc47c8273002100d645d88b711864c4c38b8568805b1b247014027802a256c3138b2f261e2f5c46b810309fa249c01782930a3a0934b4982612efe09cc01682b7201a009c88590cb134e2e2a017c10309fa001c5dd8be1134e03c2016c95b165e040c0b782930a3a0934130977f04e620f2013c007122e251c6098027122a2cbc98792af1d66060c8218f79117622dc08888c319ed009e496827702160fe481d90251d663de200ad30f002a129c1024015924e2cbc003800f89e2003c684401399f6020c5b3400f8886001c055938f261e019c28e84fd004e12a400a8007005a003c078826112b60934a6082230c120adc92f8be7111a292c0d98012805b1c944a3930f2a56019c28e84b7004e12a422180d9262622cc27e88d7002a001c00794c1042e082c01680f104c233b41268b670446077c32180c9045219cc5f3973519f500b613a844301b206cc0168c0717f22ffc04b82b707ee3f140c18fbe805b06cc46b8223005a31e46588c690c8627fc6599225005e32ba016c22303664af430081550025005601384a1093a252400a4027801e056c13940158886001c5f184ad09c62e446644013935a26bc8b789fb08924e62007c007001e13c49c7400f888600b4987801111ee003c5b381e71172235c0099693118609345b08909020613f467d8637182e4e3c11187250451003e9878011113e110c00784a1002a0982007c0110e42227cb2d867b020613f4003850704c2145cbb2821b001d0056102810309fa2cbc003801316c2249c2788d09182e1b2c84940138156001a008c16f261e004c254895b0942098425382050022001c081851b049a535c15b900f08a611547fa87671f41004e987801111f6040c27e92af002a009c102801317ae33b401a8d091716332c32187232576296c8ca94d1182e148c29284ab061e0c543f787e900a22b4a009c027040a0044081801302de00d614984ab061e0c5481484c91529004e013801102064c3c95787a90ad620c4009816f0f5223ec46b874712125a4c14989bb1a8a601c0919729061e4c8426484cb2e41009e987801111f64abc252802717ae1ea42b5883102de24244dd8aa8804f00d400a816f004e4c3c24d8261094a256c221801111d2001c08184b70a36093427b94d7056e28248068a830f3a22b4448900707ee21fc22f84c9200a402c1c4817b082500d6987849b04c212944ad80110e8e374c01a4015a61e00440038747122a374c00a84a50936256c1308035971a403c15b824d02dd0056003820509e2249a009c7f30fce02242558ac508fa4c82008d30f11ae1fc46f988fd0de20044252849b04c2256c5258013128e1c84672873b1715004e0038ce11a121f8448a904080234c3c46b88fd0de237cc08184fd000e02ac0e88b61124e292c10280110cde3eb2008c007122a115460b8d0917e62e2a004c01101e6001c00a800921c6004c8908011006a3ba40a2814b1f223d7c30a94191206428c01b85bb0cba00e45cf803b06e6430c1c780a901ea346201dc00921c600d4774814b1ebe00440a28f910026448400a8615006e00e45cf85bb1206428c1719419221e41cc54a93df158615ec88d403980a603ec5f68a94806f030c07f8bbd00a60f6454a4035802a00240088035009200e43298657006d00e600a800921c6004c89088872236046400583192af500deb228d1b061a202a01ac0150012438c00991211ebe0e1c0a088031f2100560038013224200248719115029e3d7c0a48f9102a23ba481891eb02d2013c02480111416505c2dd8401038e193488d801504a21fac50d815d0b2e0c4488793df20e500560619581290a0f649458a950b2e468a004c009002a3ba2004c013224200247c883cd006a3d7c008814d222a104c30893e0802b00247c8801322420f34189808c801300dc01a8f5f002a428c00991210022050c032813f222a40c4774803906da0c248f990c30826446c1d283cb0f86085c21195cb001215c42c980990042443c020803b142e47948e582c32d1e11cc0c790b88077572c89184b10a823f8c33d80a122fd00e6009912100220e241e08313082500de01a8013224200448a880371dd20c241c483c1082100de01a8f5f00264484008813f1b163e4201ac0351dd240c4009912123fe430c00a90a30022) (q (ReplayFast.packedGroup 6 0x30545fe8cb8801304f40018c8d001233bc39a92452e1a487401a884924de2e22004cbe30006263c6464003802a00245aa800319922f8c11283d1002600a460a801719f22164b3d92a519720df4677401797c600540048b550052305400b80031992343448083d1002617ec9d9810d19de454c0b08035240a2e240158983133e2f34782801101ae127465c8a6b1406328418e8d88805707d459988e3012900a65f18d0d002a00245aa8003199208941e8801300321bd48a98cf919de18bc2d7901b1aa9005e686801500122d540018cc917c608941e88013002e305400c86f522a633e4677862f0b5e20b46aa40179a1a00540048b5517c60f440018cc9137e387465c899f2cf6238c67c8161166500565f1800309810026686801300122e241378017006a004c5858cef04de00acbd58cf880132f8c398800319920f440048521197213f40098125182a589c23d8a971a0232840d286df0e661a3c8e18459032a016c33080148013000c5f18afb00260f442608d0d199200a41378b89072200cc00489132a023404708901a8067004c1e88125182a076c0018be31a1a33243d987b12a16083468040298026000c5f18d0d0982005c01a80290cc2196c6778cf900572f8c3988003199224041128013007e232c680402987a2000c5f184c1002e00d40148cef2c9233e4319902c805318fc816401780261b9c33180168027000c5f180058982001a001c00f00062f8c1e8851b0026006c0198029000a4ff401540239e765f32001c3d100262f8c57d801b001e31246268c151a1a027c67c82231052002441d8e210e6a19845858b8903b6000c31980350dce008c70f80390b4a08fc03f8e6506ea496468040399076270428d87471bca3fac1648abf10260482011d245138205f420482c90b49000e33089c121be40b40be840900060044164808b0b4a00d2009c9090a36270c26e822f27fa3934a76800f0d62004ca8b401f893a1f8c0084019801e002c15e800f001600d400f8d0d0046040400c86f518ba33ec5c586bb144628ac51a895f278a32ec578930302124ef200cc01f006a003c01181010c9a002c68686d90fba0064112809b191e00e41358b8b082a021c67d8041286e194c35780711daa4604297828e8083021c85b8cf101be36fca1c8d03130a261c4aa8a27047656d42c24039803e323c01a800f0046026c080800b1a1a1f7409987472eca232c65d8c41007233ec12d8cf11b7e2f2c5c586eb03ca486465385550e0e128c76380110ffe26aa01cc849021e109c62b8cf10d4a2e2a011c00b1a1a09b4a89930b024a232c67d8cf1191e31044248426803f008c007800b003e310400c84eb044a0f5490f800f0016007c620802307aa06bc00c84eb0e62089401a8039250e0402011c00f0016007c620801909d61cc44808225006a1bac13580172432329c39a8555140e14f401f8943203633e400486152ac24444436910c8043128c008401f801e1ccc90c800f001600d4465826d0202007c04383d4803f003c36f8041286e470c465826d0202189c399801909d61cc40058043069e0f540228d391a6a3b4c0118047003e008429283c71a5500862dd91c30cf6104cb3582db05e63b9c760802115f2177477140478ce613ac39882250e8e0424297825504a205644c189850e0225542d6823d15121c740d297ef120e116441b8ac722e22b7a011c94315f5007e007800b0dbe50dc00f8023119609b40808035008e1dcc5638943098e105467c40478dbe1ccc3108ac500423b9a011c7770efe1e343c287f5158e15bc42f88e6803f003c36f943723861d4c46587330ce6002c00c802303de007c8c2856d0c423b9c0108833158a17544118ac718ea4c12010c8790011007e0f78021003e12dc3a386c111ba01f4220852f025a09445348416808b003c465826d0e661b7c339800b00da46e446e8a1b0162008c03780451c1a4aa4472404591c21d1c41b8823158e16cc38e82531a56206479984c680870104007801909d6232c136805d0016010c4a1888115f600244198ac68087250cb864041801e232c13681012386189c399801909d61cc44808225001600d41ea86db010e281c93d8e9d133e268c4d486a30d421a9c3808a2723362a6494285bd0b0100fe31485af0ce21b3429e8dbb008900e6a89930b20fd006600c80390202332c7e3803c8073006401a8ccb0072357401ec0b31a1100e61498b8b0072003c01dc00b1a1900e65f2972b027a006c4e18cbb191e4f144cd89890c72349a00cc039007600f400792df02023574005972b0a3a08b401a86c50d6e238c9768109003200fc0208b69179e2ee404392d50dea270c4cd813113124c42020c909006a006c4e18c7919062dd49e28c571336321c4c4861702a6321201fcbe3191a006c4e140198a3a1b14976810911c604046ae800b006a250c5c48cb90db6021c00c937e807b00f47e394d9160a5cac69381271a9100f601c803b998e002c36a403981722f4405c874b25ba4a3201bc74b001d00d60078ce5048e250c0058ce280631b7c39988cb04e2384458c801480230044007402f835e05da008cc371276004200ac6df0e66470c465802b0306237a008c0111871004e01287588023002c61a8943186d003e987800f094e00bc00888bb165e235c01c816f2d2609345b98261124e227c08184fd255e) (ReplayFast.packedGroup 6 0x332c09c86711cea1884620401397ca001c65d8001182e04f40058003002600d428781a319f61cd432986e480272f940038001027a454c0d1400797ca004c00b801b191e263c003401b802e000460b8be50026323c0858223027a04cc67d865709322e2c138928f248a20fc4d68cf11a0625549c140178002305c5f28013191e04cc01a8b3d09322e2a009c0010016004c00b967b19f5005e01a8c17027a000c2fd810d003e11e2009c001182e04f4099801719f6004cb559244802f216411c95e280272f9467885750042335466540018016000c5f28133003215c40098cbb0856332c112849917161b7400086f5092e33ec008863b080202143ef8017216e33c41a780df0b5e50e44c2898712aa28bc52989cf233608ec8b185d105e208047d883da800300640008007a2a633c2000cbe5191e04cc0098cbb0856332c471852300321b9c323898f19f6001c32b8711000200ac8ab4013803204f45f28473002609ac94886a500520074011401397ca2e2c0ee84730016000c00c86e7027a04cc57f915319e200b46818671249e21a493a89d1132a1be4112889f0a763984665855d00362d8496f80270c321d445ca81e12b62004c3de402d8032454c399861917ca2e2c0ee800b003204f40998aff199608948a98cf110d2310439991c32b3e33ec4c78c8f01962b1a014c47300321b9c0998aff04d6079480b84a304ca0044107825f082600a46474005adce198c8a986e70009008609e93b301de008200ecca7015609ac92281c5037e13a457f801d02565e7425184690826390a011c0ab007a09ac0f281c315ca129c10f951d014a000c011941715a202ac01e826b03ca128c00886e71bce037c6ab95831e3a0adc0168c8f1e4a04bc3178cfa805b16743ef8f268047062c58e4021896e0edc05584eb01e600845f0864526d21b2c52d8a5d232a2e2c62d85ca804312dc1db80df0156008400884a314f22eea010c0df09d608945e18b8b01be13ac11284b710e2191c2008c8f004633ec2b18657048e216430e915b0e22042498a95a90a022b42004c0f3096e070c05584eb006a00b41db800912f20082016c0f3096e070c055803509d600b460b802f01be2ed436f873316325ec4ad990890006237c43887dd191e3b3cad28fb50ffe3a5a017c4eb044a12dc0d29239151a268c681919b03920f945dd402d8032091a000c0011cbe12ec725402b867206dc19996cc80530adc84840158e665b9c0184013863212ca004cbe519e22e2c320802e800f238c0f8913c800b00ac8af400380122d540028003182a38b4331801907a1000e00a8cf900063234424801519f2000c646811117c6088c002862700122d540038d070cc600d45d184f9277e28f46648cb9136a59cc01c400784461c9485582450d3a1a9c953874c800b00245aa8be3002600147ff8006800b004c5c48005238634041e8800500122d540018c8d17c62e6c1498c15199213040f940059a1a2f8c683893d000a343a009cd0d00122d5465c80290076004c60a826d107e34041088cef005a00a465c803b00122d5400996eb1829004e5c4801519f2000c6468be3002630f46774013800632345f18b89002a33e49b689b1147632e4088803b08c2004a01dcb89002a33e40018c8d17c6341c71686d7182a18dcbcd402980122d54014826f001d00a60078cb91a1a005467c800916aa2f8c0018afb107e2c2c6808cef005a00ec60a811f194218b4014403b802a33e40018c8d17c6088c0ef85092b1d00b600a8cf9000632341018034805319ec22184f11156231488c401580122d54016865b002a2f8c0148c1504461d047ff8b89006633bc01d89ad12aa16fc92389111a1900ee5f18003191a58e49e4953b1972143466480398526343a019c65b0e6a16c412d929f0d5e187c084815f251e17c47eb89ac805b00540168029182a000c6468be31a0e1b2cbcd8cb9000f001c7dd829309810056007800916aa005401a86592386340200acd01005a00a460a800916aa000c6468be3002a2e246fd8d070da65e6c65c8033000b0a4c002403380122d5400a8b891bf653a200ac02d005230540048b55000632345f180151a1e14344d380331a0d005636d802d005230540018c8d17c600e468387251516005201cc00916aa00ce32d91c2805b00cc016862700122d545f18fff23862e2468081af07a2189c8e180350c7e22144458cef0e6a16c412d929f254a1abc429861f02d6057cafe85f12632566c02c8fd0806700b401a86491a0d00b6007862700122d5437396e727964a7c8af91c3005700ac0b295d280571b9c2b180a30b46016c02a85490a9a4ad42db87092656480ca35802d2fd100a60048b552a2638b2004c009001d0056bcd802880132f8c0568be3000632340048cf9131e33bc00a8c15002f454c00c401597c6000c646800919f2263c6778849002a088c8a98035277e13e40144009800632345f18017182a00246778c1b10e22ff4687802999920a4c65c4009827a00248ed801797c602b400a813d00122f8c00c915319de037c8af80032e1a00648a985630cae1b9c64696ef04b209546b58f651e9a44f420888e3197213fc664803b2e56406c1b88f68802b191c3268cef0027454c01a4009827a000c6468be3119634040048cf904b6300c677803502ce05dc0d781b507a22e2465080190932))) (q (q (ReplayFast.packedGroup 3 0x1d7c0028be5182e2e2c00a8a791a0500165f28c171716001400396851a05001e00080f3002a04ca002cbe519e2038c27e8be51716305c00080f3001604ccb73801527961c2c002893119f6238c61e8cbb191e14040128cca800300248a98be519e2037c85b80090dce004c0008c17000e32ec0ef8223027a1a443238cfb10b2195c2b1915b26560424b7785ad048a3dac4d689b1145e26242e8886b02ad00260098be5000e32ec0008c17044604f40058003006a143c67d801719e220ac6658c5b0012228200bc0130002001c65d8c170016000c01a850f19f621643ee864d0db21cd40ff86531f521abc360855d29da) (ReplayFast.packedGroup 2 0x33ec3938867084d0026bab8d02800f001400c800101e600d400580030266001c65d88cf182e2f945858b8b03b61b6400a8d030ce200cc9278c6319f5001e0028019182e2f9400080f316162e2c0ed80350016000c09980151a0600cc67d8497127e0042002c00101e61b9c636800101e65bac00080f30266)) (q (ReplayFast.packedGroup 1 0x65f280371a1200340078005003200040798133000e37f400a400797ca001401a800719e218fc00c8c170016000c36c800101e6340c0048b8b2f56) (ReplayFast.packedGroup 0 0x2250c00180f5001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41910 : (runProg 6 (evenMask 217) (s41910,get4 s41910 0) p41910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h56 h64 h78 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2681,(R Z7303 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z590 u16 16) u28 28),Z3591,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u56 Z1220 56),(R (R Z5237 u32 32) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2012,Z6386,Z2012,Z2012⟩⟩,⟨⟨Z147,(R u64 (R u56 Z2855 56) 64),Z7475,Z147⟩,⟨(R u49 (R u1 Z850 1) 49),Z3842,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1389 92),(R Z5540 u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2176,Z6678,Z2176,Z2176⟩⟩,⟨⟨Z296,(R u45 Z3115 45),Z7708,Z296⟩,⟨(R u92 Z1023 92),(R (R (R Z4584 u32 32) u96 96) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1584,(R (R Z5776 u32 32) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2310 45),Z6878,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z398,Z3388,Z398,Z398⟩,⟨(R Z1142 u94 94),(R (R Z5013 u32 32) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1859,Z6124,Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z7098 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2734,(R (R Z7334 u16 16) u94 94),(R u65 Z25 65)⟩,⟨Z618,Z3641,Z618,Z618⟩,⟨Z1275,(R (R Z5342 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2046,(R Z6460 u94 94),Z2046,Z2046⟩⟩,⟨⟨Z177,Z2949,(R Z7534 u94 94),Z177⟩,⟨Z923,(R Z3979 u78 78),Z923,Z923⟩,⟨(R u92 Z1449 92),(R (R Z5614 u32 32) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2218 43),(R Z6739 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z332,(R u64 Z3215 64),(R Z7791 u94 94),Z332⟩,⟨Z1064,(R Z4760 u78 78),Z1064,Z1064⟩,⟨Z1616,Z5958,Z1616,Z1616⟩,⟨(R u45 Z2330 45),(R Z6920 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1158,(R (R (R Z5078 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨Z1884,Z6186,Z1884,Z1884⟩,⟨(R u49 Z2529 49),(R Z7174 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2787,(R Z7390 u16 16),(R u1 Z42 1)⟩,⟨(R Z697 u16 16),Z3708,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1306,Z5418,Z1306,Z1306⟩,⟨Z2062,Z6518,Z2062,Z2062⟩⟩,⟨⟨(R u1 Z206 1),(R Z2993 u126 126),(R Z7600 u94 94),(R u1 Z206 1)⟩,⟨Z960,(R (R Z4332 u32 32) u96 96),Z960,Z960⟩,⟨Z1475,(R (R Z5709 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u107 Z2238 107),(R Z6784 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z356,(R u64 (R u56 Z3272 56) 64),Z356,Z356⟩,⟨Z1094,(R (R Z4839 u32 32) u96 96),Z1094,Z1094⟩,⟨Z1755,Z6005,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6965,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z489,Z3496,Z489,Z489⟩,⟨Z1178,(R (R Z5113 u78 78) u126 126),Z1178,Z1178⟩,⟨Z1955,(R (R Z6257 u16 16) u94 94),Z1955,Z1955⟩,⟨(R u49 Z2576 49),(R Z7206 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2837 u120 120),Z7430,(R u1 Z89 1)⟩,⟨Z773,Z3761,Z773,Z773⟩,⟨(R u92 Z1336 92),(R (R Z5467 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2090,Z6610,Z2090,Z2090⟩⟩,⟨⟨Z263,(R u107 Z3042 107),(R Z7655 u94 94),Z263⟩,⟨Z993,(R (R Z4516 u32 32) u96 96),Z993,Z993⟩,⟨Z1518,(R (R Z5756 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z6848 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z382,Z3345,Z382,Z382⟩,⟨Z1110,(R Z4874 u126 126),Z1110,Z1110⟩,⟨(R u43 Z1793 43),Z6058,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2491 49),(R Z7006 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3543,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1194,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1194,Z1194⟩,⟨Z1983,(R Z6316 u94 94),Z1983,Z1983⟩,⟨(R u56 Z2647 56),(R Z7260 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2699 49),(R (R Z7311 u16 16) u94 94),(R u1 Z8 1)⟩,⟨Z596,Z3601,Z596,Z596⟩,⟨Z1233,(R Z5266 u126 126),Z1233,Z1233⟩,⟨Z2021,Z6406,Z2021,Z2021⟩⟩,⟨⟨Z160,(R u56 Z2859 56),Z7486,Z160⟩,⟨(R u113 (R u65 Z876 65) 113),Z3854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1393 92),(R (R Z5545 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2197,Z6702,Z2197,Z2197⟩⟩,⟨⟨Z300,(R u109 Z3147 109),(R Z7773 u94 94),Z300⟩,⟨Z1027,Z4626,Z1027,Z1027⟩,⟨Z1589,(R (R (R Z5781 u32 32) u96 96) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2315 109),Z6889,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z402,Z3395,Z402,Z402⟩,⟨(R Z1146 u94 94),(R (R Z5018 u32 32) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1866,Z6138,Z1866,Z1866⟩,⟨(R u113 Z2517 113),(R Z7119 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z2749 56),(R Z7351 u16 16),(R u65 Z29 65)⟩,⟨(R u109 Z657 109),Z3656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1280,(R (R Z5363 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2050,Z6470,Z2050,Z2050⟩⟩,⟨⟨Z185,Z2963,Z7547,Z185⟩,⟨Z929,Z4020,Z929,Z929⟩,⟨(R u92 Z1459 92),Z5629,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u43 Z2224 43),Z6753,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z336,Z3250,Z7828,Z336⟩,⟨Z1070,Z4788,Z1070,Z1070⟩,⟨(R Z1620 u96 96),Z5972,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u45 Z2335 45),(R Z6928 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z465,Z3458,Z465,Z465⟩,⟨Z1162,(R Z5088 u78 78),Z1162,Z1162⟩,⟨Z1888,Z6202,Z1888,Z1888⟩,⟨(R u113 Z2549 113),(R Z7182 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z2797 56),Z7405,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z3715,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1314,Z5434,Z1314,Z1314⟩,⟨(R u56 Z2066 56),(R Z6574 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z2997 u126 126),Z7607,(R u65 Z227 65)⟩,⟨Z972,Z4378,Z972,Z972⟩,⟨Z1503,(R (R Z5714 u32 32) u96 96),Z1503,Z1503⟩,⟨Z2242,(R Z6797 u94 94),Z2242,Z2242⟩⟩,⟨⟨Z363,(R u64 (R u56 Z3281 56) 64),Z363,Z363⟩,⟨Z1098,Z4858,Z1098,Z1098⟩,⟨Z1770,Z6010,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6974,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z501,Z3503,Z501,Z501⟩,⟨Z1182,(R Z5121 u78 78),Z1182,Z1182⟩,⟨Z1962,(R Z6270 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2603 113),(R Z7218 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨Z113,(R u56 Z2843 56),Z7442,Z113⟩,⟨Z808,Z3767,Z808,Z808⟩,⟨(R u92 Z1347 92),(R (R Z5472 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2099 u120 120),Z6622,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z270,Z3052,Z7663,Z270⟩,⟨Z1001,(R (R Z4556 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1528,(R (R Z5761 u32 32) u96 96),Z1528,Z1528⟩,⟨(R u107 Z2274 107),(R Z6852 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z386,Z3355,Z386,Z386⟩,⟨Z1114,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u107 Z1827 107),Z6074,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),Z7023,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3550,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1198,(R Z5159 u78 78),Z1198,Z1198⟩,⟨Z1987,Z6334,Z1987,Z1987⟩,⟨Z2663,Z7274,Z2663,Z2663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u113 Z2713 113),(R Z7320 u16 16),(R u1 Z16 1)⟩,⟨(R u92 Z603 92),Z3609,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z5271 u32 32) u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2028,Z6426,Z2028,Z2028⟩⟩,⟨⟨Z164,(R u49 Z2902 49),(R Z7503 u94 94),Z164⟩,⟨Z904,Z3868,Z904,Z904⟩,⟨Z1398,(R (R Z5550 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2204,Z6719,Z2204,Z2204⟩⟩,⟨⟨Z320,(R u64 Z3162 64),(R Z7779 u94 94),Z320⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨(R Z1596 u32 32),(R (R (R Z5788 u32 32) u96 96) u126 126),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2322 109),Z6902,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z406,Z3417,Z406,Z406⟩,⟨Z1150,(R Z5058 u78 78),Z1150,Z1150⟩,⟨Z1875,Z6154,Z1875,Z1875⟩,⟨(R u113 Z2521 113),(R Z7141 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2770,(R (R Z7366 u16 16) u94 94),(R u65 Z34 65)⟩,⟨(R u109 Z664 109),Z3674,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1287,(R (R Z5376 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2054,Z6482,Z2054,Z2054⟩⟩,⟨⟨Z189,Z2971,Z7570,Z189⟩,⟨Z933,(R (R (R Z4150 u32 32) u78 78) u96 96),Z933,Z933⟩,⟨(R u92 Z1463 92),(R (R Z5664 u32 32) u96 96),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R u107 Z2229 107),(R Z6766 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z347,(R Z3260 u128 128),Z347,Z347⟩,⟨Z1077,Z4794,Z1077,Z1077⟩,⟨Z1624,Z5984,Z1624,Z1624⟩,⟨(R u45 Z2339 45),Z6940,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z475,Z3464,Z475,Z475⟩,⟨Z1166,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1166,Z1166⟩,⟨(R u109 Z1918 109),Z6218,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2553 113),Z7191,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2828,Z7416,(R u65 Z66 65)⟩,⟨Z752,Z3733,Z752,Z752⟩,⟨Z1324,(R (R Z5454 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2076,(R Z6584 u94 94),Z2076,Z2076⟩⟩,⟨⟨(R u65 Z237 65),(R u43 Z3015 43),Z7623,(R u65 Z237 65)⟩,⟨Z983,(R (R Z4429 u32 32) u96 96),Z983,Z983⟩,⟨Z1507,(R Z5723 u126 126),Z1507,Z1507⟩,⟨(R u43 Z2246 43),Z6812,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z372,Z3320,Z372,Z372⟩,⟨Z1102,(R (R Z4862 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1775,Z6022,Z1775,Z1775⟩,⟨Z2476,Z6978,Z2476,Z2476⟩⟩,⟨⟨(R Z508 u78 78),Z3517,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1186,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1186,Z1186⟩,⟨Z1967,(R Z6282 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2613 113),Z7233,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 Z2847 56),(R Z7456 u94 94),(R u65 Z118 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z3800,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1358 u94 94),(R (R Z5511 u32 32) u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6642,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z277,(R u92 Z3082 92),Z7682,Z277⟩,⟨(R Z1015 u28 28),(R (R Z4564 u32 32) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1538,(R (R (R Z5766 u32 32) u96 96) u126 126),Z1538,Z1538⟩,⟨(R u107 Z2278 107),Z6863,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z390,Z3373,Z390,Z390⟩,⟨Z1125,Z4946,Z1125,Z1125⟩,⟨Z1837,Z6090,Z1837,Z1837⟩,⟨(R u49 Z2505 49),Z7041,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3559,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1204,(R (R Z5170 u78 78) u126 126),Z1204,Z1204⟩,⟨Z1991,Z6356,Z1991,Z1991⟩,⟨Z2670,Z7283,Z2670,Z2670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2720 113),(R Z7327 u16 16),(R u65 Z21 65)⟩,⟨Z609,Z3633,Z609,Z609⟩,⟨Z1255,(R (R Z5276 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2038,Z6442,Z2038,Z2038⟩⟩,⟨⟨Z172,(R u113 Z2934 113),Z7514,Z172⟩,⟨Z908,Z3879,Z908,Z908⟩,⟨(R u92 Z1442 92),(R (R Z5609 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2212 43),Z6727,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z328,Z3176,(R Z7785 u94 94),Z328⟩,⟨(R u92 Z1035 92),(R Z4753 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1612,(R Z5816 u126 126),Z1612,Z1612⟩,⟨(R u109 Z2326 109),Z6913,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1154,(R Z5067 u78 78),Z1154,Z1154⟩,⟨Z1880,(R Z6170 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2525 49),Z7155,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2783 u120 120),(R Z7380 u16 16),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z3683,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1301,(R (R Z5381 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2058,Z6502,Z2058,Z2058⟩⟩,⟨⟨Z193,Z2986,Z7584,Z193⟩,⟨Z953,(R (R Z4214 u32 32) u96 96),Z953,Z953⟩,⟨Z1467,(R (R Z5669 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R Z6775 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z351,(R u64 Z3265 64),Z351,Z351⟩,⟨Z1089,Z4819,Z1089,Z1089⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5995 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6950 u94 94),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z483,Z3489,Z483,Z483⟩,⟨Z1173,(R (R (R Z5105 u32 32) u78 78) u96 96),Z1173,Z1173⟩,⟨Z1939,(R Z6238 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2557 113),Z7198,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2833,(R Z7425 u94 94),(R u65 Z70 65)⟩,⟨Z758,Z3756,Z758,Z758⟩,⟨(R Z1328 u28 28),Z5463,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2082,(R Z6590 u94 94),Z2082,Z2082⟩⟩,⟨⟨Z249,(R u107 Z3033 107),Z7639,Z249⟩,⟨Z988,Z4440,Z988,Z988⟩,⟨(R Z1514 u94 94),(R Z5750 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2250 43),Z6825,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R Z378 u16 16),Z3325,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1106,(R (R Z4867 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1781,Z6042,Z1781,Z1781⟩,⟨(R Z2484 u128 128),(R Z7002 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨Z1190,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1190,Z1190⟩,⟨Z1975,Z6302,Z1975,Z1975⟩,⟨Z2626,Z7246,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u56 Z2851 56) 64),Z7468,(R u65 Z128 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z3817,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1382 u28 28),(R (R Z5522 u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6658,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z289,(R u92 Z3094 92),(R Z7701 u94 94),Z289⟩,⟨Z1019,(R (R Z4572 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1544,(R (R Z5771 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u45 Z2305 45),Z6870,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z394,Z3380,Z394,Z394⟩,⟨Z1133,(R (R Z4992 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1850,Z6110,Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z7064 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3574,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u56 Z1211 56),(R (R Z5198 u32 32) u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1995,Z6370,Z1995,Z1995⟩,⟨(R Z2677 u120 120),(R Z7295 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2682 49),(R Z7305 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z591 u16 16) u28 28),Z3593,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1222 u32 32),Z5244,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2017,Z6390,Z2017,Z2017⟩⟩,⟨⟨Z151,(R u56 Z2856 56),Z7476,Z151⟩,⟨(R u113 (R u65 Z866 65) 113),Z3845,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1390 92),(R (R Z5542 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2177,Z6682,Z2177,Z2177⟩⟩,⟨⟨(R Z297 u78 78),(R u45 Z3121 45),(R Z7770 u94 94),(R Z297 u78 78)⟩,⟨(R u92 Z1024 92),(R (R Z4586 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1585,(R (R (R Z5777 u32 32) u96 96) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2311 45),Z6879,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z399,Z3392,Z399,Z399⟩,⟨(R Z1143 u94 94),(R (R Z5014 u32 32) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1862,Z6126,Z1862,Z1862⟩,⟨(R u113 Z2514 113),(R Z7109 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z2736 56),(R Z7336 u16 16),(R u65 Z26 65)⟩,⟨(R u45 Z622 45),Z3652,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1276,Z5343,Z1276,Z1276⟩,⟨Z2047,Z6462,Z2047,Z2047⟩⟩,⟨⟨Z180,Z2958,(R Z7535 u94 94),Z180⟩,⟨Z924,(R (R Z4010 u32 32) u96 96),Z924,Z924⟩,⟨(R u92 Z1453 92),(R (R (R Z5615 u32 32) u96 96) u126 126),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2221 43),Z6742,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z333,(R u64 Z3220 64),(R Z7792 u94 94),Z333⟩,⟨Z1065,(R (R Z4766 u78 78) u126 126),Z1065,Z1065⟩,⟨Z1617,Z5962,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R (R Z6923 u16 16) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z455,Z3454,Z455,Z455⟩,⟨Z1159,(R Z5080 u78 78),Z1159,Z1159⟩,⟨Z1885,Z6190,Z1885,Z1885⟩,⟨(R u49 Z2530 49),(R Z7175 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z2793 56),(R Z7393 u16 16),(R u1 Z43 1)⟩,⟨Z724,Z3710,Z724,Z724⟩,⟨Z1307,Z5420,Z1307,Z1307⟩,⟨(R u56 Z2063 56),Z6522,(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z2994 u126 126),(R Z7601 u94 94),(R u65 Z221 65)⟩,⟨Z962,Z4338,Z962,Z962⟩,⟨Z1477,(R (R Z5710 u32 32) u96 96),Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z6787,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z357,(R u64 (R u56 Z3275 56) 64),Z357,Z357⟩,⟨Z1095,Z4848,Z1095,Z1095⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6967,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1179,(R Z5116 u78 78),Z1179,Z1179⟩,⟨Z1956,(R (R Z6258 u16 16) u94 94),Z1956,Z1956⟩,⟨(R u49 Z2579 49),Z7208,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2838 u120 120),Z7432,(R u1 Z91 1)⟩,⟨Z774,Z3763,Z774,Z774⟩,⟨(R u92 Z1337 92),(R (R Z5468 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2093,Z6614,Z2093,Z2093⟩⟩,⟨⟨Z267,(R u107 Z3044 107),(R Z7656 u94 94),Z267⟩,⟨Z995,(R Z4546 u126 126),Z995,Z995⟩,⟨Z1525,(R (R Z5758 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u107 Z2271 107),(R Z6849 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z383,Z3351,Z383,Z383⟩,⟨Z1111,Z4876,Z1111,Z1111⟩,⟨(R u107 Z1815 107),(R Z6066 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2492 49),(R Z7007 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3545,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1195,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1195,Z1195⟩,⟨Z1984,Z6318,Z1984,Z1984⟩,⟨Z2648,(R Z7261 u94 94),Z2648,Z2648⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u49 Z2700 49),(R Z7314 u16 16),(R u1 Z9 1)⟩,⟨(R u92 Z597 92),Z3602,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1239,(R (R Z5268 u32 32) u96 96),Z1239,Z1239⟩,⟨Z2022,(R Z6414 u94 94),Z2022,Z2022⟩⟩,⟨⟨Z161,(R u64 (R u56 Z2860 56) 64),Z7489,Z161⟩,⟨Z883,Z3860,Z883,Z883⟩,⟨(R u92 Z1394 92),(R (R Z5546 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2201,Z6713,Z2201,Z2201⟩⟩,⟨⟨Z308,(R u109 Z3150 109),(R Z7776 u94 94),Z308⟩,⟨Z1028,Z4628,Z1028,Z1028⟩,⟨Z1591,(R (R Z5782 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u109 Z2316 109),(R Z6892 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z403,Z3399,Z403,Z403⟩,⟨(R Z1147 u94 94),(R (R (R Z5019 u32 32) u96 96) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1869,Z6140,Z1869,Z1869⟩,⟨(R u113 Z2518 113),(R Z7137 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z2750 56),(R (R Z7363 u16 16) u94 94),(R u65 Z30 65)⟩,⟨(R u109 Z659 109),Z3660,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1281,(R (R Z5373 u32 32) u96 96),Z1281,Z1281⟩,⟨Z2051,Z6474,Z2051,Z2051⟩⟩,⟨⟨Z186,Z2965,Z7552,Z186⟩,⟨Z930,(R (R Z4082 u32 32) u96 96),Z930,Z930⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5641 u126 126),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u43 Z2225 43),(R Z6755 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z340,Z3252,Z7837,Z340⟩,⟨Z1071,(R (R Z4789 u32 32) u96 96),Z1071,Z1071⟩,⟨(R Z1621 u96 96),Z5974,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2336 45),Z6933,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z466,Z3460,Z466,Z466⟩,⟨Z1163,(R Z5089 u78 78),Z1163,Z1163⟩,⟨Z1889,Z6206,Z1889,Z1889⟩,⟨(R u113 Z2550 113),(R Z7184 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2807,Z7406,(R u65 Z63 65)⟩,⟨(R Z749 u16 16),Z3716,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1315,(R Z5441 u126 126),Z1315,Z1315⟩,⟨Z2067,(R Z6578 u94 94),Z2067,Z2067⟩⟩,⟨⟨(R u65 Z231 65),(R Z2998 u126 126),Z7608,(R u65 Z231 65)⟩,⟨Z979,Z4379,Z979,Z979⟩,⟨Z1504,(R (R (R Z5715 u32 32) u96 96) u126 126),Z1504,Z1504⟩,⟨(R u43 Z2243 43),Z6800,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z365,Z3317,Z365,Z365⟩,⟨Z1099,(R (R Z4859 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1771,Z6012,Z1771,Z1771⟩,⟨Z2435,Z6975,Z2435,Z2435⟩⟩,⟨⟨Z505,Z3505,Z505,Z505⟩,⟨Z1183,(R Z5124 u78 78),Z1183,Z1183⟩,⟨Z1964,(R Z6272 u16 16),Z1964,Z1964⟩,⟨(R u113 Z2604 113),Z7223,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z2844 56),(R Z7453 u94 94),(R u65 Z115 65)⟩,⟨Z810,Z3769,Z810,Z810⟩,⟨(R u92 Z1348 92),Z5475,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2100 u120 120),Z6630,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z272,(R u64 Z3063 64),Z7669,Z272⟩,⟨Z1002,(R (R Z4558 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1529,(R (R Z5762 u32 32) u96 96),Z1529,Z1529⟩,⟨(R u107 Z2275 107),(R Z6853 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z387,Z3357,Z387,Z387⟩,⟨Z1115,(R (R Z4919 u78 78) u126 126),Z1115,Z1115⟩,⟨(R u107 Z1828 107),Z6078,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),Z7024,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3553,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1200,(R (R Z5163 u78 78) u126 126),Z1200,Z1200⟩,⟨Z1988,Z6338,Z1988,Z1988⟩,⟨Z2664,Z7275,Z2664,Z2664⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2714 113),(R Z7321 u16 16),(R u1 Z18 1)⟩,⟨(R u92 Z605 92),Z3613,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R Z5272 u32 32) u96 96),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2029,Z6430,Z2029,Z2029⟩⟩,⟨⟨Z165,(R u113 Z2921 113),Z7507,Z165⟩,⟨Z905,Z3873,Z905,Z905⟩,⟨Z1400,(R (R Z5588 u32 32) u96 96),Z1400,Z1400⟩,⟨Z2205,(R Z6722 u94 94),Z2205,Z2205⟩⟩,⟨⟨Z321,(R u64 Z3169 64),(R Z7782 u94 94),Z321⟩,⟨(R u92 Z1032 92),(R (R Z4741 u32 32) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1609,Z5789,Z1609,Z1609⟩,⟨(R u109 Z2323 109),Z6905,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3418,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1151,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1151,Z1151⟩,⟨Z1876,Z6158,Z1876,Z1876⟩,⟨Z2522,(R Z7142 u94 94),Z2522,Z2522⟩⟩⟩,⟨⟨⟨Z35,Z2779,(R (R Z7367 u16 16) u94 94),Z35⟩,⟨(R Z665 u78 78),Z3675,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1292,(R (R Z5377 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u56 Z2055 56),Z6484,(R u56 Z2055 56),(R u56 Z2055 56)⟩⟩,⟨⟨Z190,Z2972,Z7572,Z190⟩,⟨Z934,(R (R (R Z4152 u32 32) u78 78) u96 96),Z934,Z934⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R Z5665 u32 32) u96 96),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u107 Z2230 107),(R Z6767 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z348,(R Z3261 u128 128),Z348,Z348⟩,⟨Z1078,(R (R Z4803 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5986,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z6941,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z478,Z3465,Z478,Z478⟩,⟨Z1167,(R Z5094 u78 78),Z1167,Z1167⟩,⟨(R u109 Z1924 109),Z6222,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2554 113),(R Z7193 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2830,Z7417,(R u65 Z67 65)⟩,⟨Z753,Z3735,Z753,Z753⟩,⟨Z1325,Z5455,Z1325,Z1325⟩,⟨Z2077,(R Z6585 u94 94),Z2077,Z2077⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z3018 43),Z7628,(R u65 Z239 65)⟩,⟨Z984,(R (R Z4430 u32 32) u96 96),Z984,Z984⟩,⟨Z1509,(R Z5730 u126 126),Z1509,Z1509⟩,⟨(R u43 Z2247 43),(R Z6820 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z375 u16 16),Z3321,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1103,(R (R Z4863 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1778,Z6034,Z1778,Z1778⟩,⟨Z2479,Z6979,Z2479,Z2479⟩⟩,⟨⟨Z509,Z3519,Z509,Z509⟩,⟨Z1187,(R Z5140 u78 78),Z1187,Z1187⟩,⟨Z1969,(R Z6286 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z7234,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u56 Z2848 56) 64),(R Z7457 u94 94),(R u65 Z125 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z3810,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1360,Z5515,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6646,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z283,(R u92 Z3087 92),Z7683,Z283⟩,⟨Z1016,(R (R Z4566 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1539,(R (R Z5767 u32 32) u96 96),Z1539,Z1539⟩,⟨(R u45 Z2299 45),Z6864,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨Z1127,(R (R Z4956 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1838,Z6094,Z1838,Z1838⟩,⟨(R u113 Z2506 113),(R Z7044 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3560,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u56 Z1205 56),(R Z5171 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1992,Z6358,Z1992,Z1992⟩,⟨Z2674,Z7287,Z2674,Z2674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2725 113),(R Z7328 u16 16),(R u65 Z22 65)⟩,⟨(R u92 Z610 92),Z3635,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1260,(R (R Z5317 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2041,Z6450,Z2041,Z2041⟩⟩,⟨⟨Z174,(R u113 Z2937 113),(R Z7531 u94 94),Z174⟩,⟨Z920,Z3881,Z920,Z920⟩,⟨(R u92 Z1443 92),(R (R Z5610 u32 32) u96 96),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2213 43),Z6728,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z329,Z3183,(R Z7787 u94 94),Z329⟩,⟨Z1038,(R Z4756 u78 78),Z1038,Z1038⟩,⟨Z1613,(R Z5821 u126 126),Z1613,Z1613⟩,⟨(R u109 Z2327 109),(R Z6917 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3436,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1155,(R Z5074 u78 78),Z1155,Z1155⟩,⟨Z1881,Z6174,Z1881,Z1881⟩,⟨(R u49 Z2526 49),Z7160,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2784 u120 120) u126 126),(R Z7384 u16 16),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z3684,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1302,Z5384,Z1302,Z1302⟩,⟨(R u56 Z2059 56),Z6506,(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z194,Z2987,(R Z7597 u94 94),Z194⟩,⟨Z957,(R (R Z4216 u32 32) u96 96),Z957,Z957⟩,⟨Z1468,(R (R (R Z5670 u32 32) u96 96) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6779,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z352,(R u64 (R u56 Z3266 56) 64),Z352,Z352⟩,⟨Z1090,(R (R Z4828 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1731,(R Z5996 u94 94),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6959,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨Z1175,(R Z5106 u78 78),Z1175,Z1175⟩,⟨Z1943,(R Z6242 u16 16),Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z7199,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2834 u120 120),Z7427,(R u65 Z71 65)⟩,⟨Z764,Z3758,Z764,Z764⟩,⟨(R Z1330 u28 28),(R (R Z5464 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2084,(R Z6594 u94 94),Z2084,Z2084⟩⟩,⟨⟨Z258,(R u107 Z3035 107),(R Z7652 u94 94),Z258⟩,⟨Z989,(R (R Z4474 u32 32) u96 96),Z989,Z989⟩,⟨(R Z1515 u94 94),(R (R Z5753 u32 32) u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),Z6826,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z379 u16 16),Z3326,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1107,Z4868,Z1107,Z1107⟩,⟨Z1782,Z6046,Z1782,Z1782⟩,⟨(R Z2485 u128 128),(R Z7003 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z3525,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1191,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1191,Z1191⟩,⟨Z1979,Z6304,Z1979,Z1979⟩,⟨Z2628,(R Z7257 u94 94),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z2852 56),Z7470,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3823,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1383 u28 28),(R (R Z5532 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,Z6666,Z2155,Z2155⟩⟩,⟨⟨Z292,(R u92 Z3098 92),(R Z7702 u94 94),Z292⟩,⟨(R u92 Z1020 92),(R (R Z4578 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1545 u32 32),(R (R (R Z5772 u32 32) u96 96) u126 126),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u45 Z2306 45),Z6871,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z395,Z3382,Z395,Z395⟩,⟨Z1134,(R Z5000 u126 126),Z1134,Z1134⟩,⟨Z1853,Z6114,Z1853,Z1853⟩,⟨(R u113 Z2510 113),(R Z7073 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3575,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1213,(R (R Z5212 u32 32) u96 96),Z1213,Z1213⟩,⟨Z1996,Z6372,Z1996,Z1996⟩,⟨Z2678,(R Z7296 u16 16),Z2678,Z2678⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u49 Z2688 49),(R Z7308 u16 16),(R u1 Z5 1)⟩,⟨Z592,Z3595,Z592,Z592⟩,⟨Z1228,(R (R Z5248 u32 32) u96 96),Z1228,Z1228⟩,⟨Z2018,Z6394,Z2018,Z2018⟩⟩,⟨⟨Z158,(R u64 (R u56 Z2857 56) 64),Z7479,Z158⟩,⟨(R u113 (R u65 Z872 65) 113),Z3847,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1391 92),(R (R Z5543 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2178,Z6690,Z2178,Z2178⟩⟩,⟨⟨(R Z298 u78 78),(R u109 Z3143 109),(R Z7771 u94 94),(R Z298 u78 78)⟩,⟨Z1025,(R (R Z4588 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1586,(R (R Z5778 u32 32) u96 96),Z1586,Z1586⟩,⟨(R u45 Z2312 45),(R Z6885 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z400,Z3393,Z400,Z400⟩,⟨Z1144,(R (R Z5015 u32 32) u96 96),Z1144,Z1144⟩,⟨Z1863,(R Z6134 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2515 113),Z7112,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z2745 56),(R Z7339 u16 16),(R u65 Z27 65)⟩,⟨(R u45 Z628 45),Z3653,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1278,Z5346,Z1278,Z1278⟩,⟨Z2048,Z6464,Z2048,Z2048⟩⟩,⟨⟨Z182,Z2959,(R Z7536 u94 94),Z182⟩,⟨Z926,(R (R Z4011 u32 32) u96 96),Z926,Z926⟩,⟨(R u92 Z1454 92),(R (R Z5616 u32 32) u96 96),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u43 Z2222 43),Z6749,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z334,Z3237,Z7819,Z334⟩,⟨Z1067,Z4773,Z1067,Z1067⟩,⟨Z1618,(R Z5966 u16 16),Z1618,Z1618⟩,⟨(R u45 Z2333 45),(R Z6926 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z459,Z3455,Z459,Z459⟩,⟨Z1160,(R Z5082 u78 78),Z1160,Z1160⟩,⟨Z1886,(R Z6198 u94 94),Z1886,Z1886⟩,⟨(R u49 Z2531 49),(R Z7177 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2795 56),Z7399,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z3712,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1312,(R (R Z5421 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2064,Z6526,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z225 65),(R Z2995 u126 126),(R Z7602 u94 94),(R u65 Z225 65)⟩,⟨Z967,Z4340,Z967,Z967⟩,⟨Z1489,(R (R Z5711 u32 32) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6788,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z359,(R u64 Z3276 64),Z359,Z359⟩,⟨Z1096,(R (R Z4849 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1768,Z6007,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6968,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z499,Z3500,Z499,Z499⟩,⟨Z1180,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1180,Z1180⟩,⟨Z1959,(R (R Z6259 u16 16) u94 94),Z1959,Z1959⟩,⟨(R u49 Z2588 49),Z7209,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z2841 56),(R Z7435 u94 94),(R u1 Z100 1)⟩,⟨Z775,Z3764,Z775,Z775⟩,⟨Z1341,(R (R Z5470 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2096 u120 120),Z6618,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z268,(R u107 Z3045 107),(R Z7657 u94 94),Z268⟩,⟨Z996,(R Z4548 u126 126),Z996,Z996⟩,⟨Z1526,(R (R (R Z5759 u32 32) u96 96) u126 126),Z1526,Z1526⟩,⟨(R u107 Z2272 107),(R Z6850 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z384,Z3352,Z384,Z384⟩,⟨Z1112,(R Z4881 u126 126),Z1112,Z1112⟩,⟨(R u107 Z1818 107),Z6070,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2493 49),Z7010,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3546,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1196,(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),Z1196,Z1196⟩,⟨Z1985,Z6330,Z1985,Z1985⟩,⟨Z2652,(R Z7263 u94 94),Z2652,Z2652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u113 Z2708 113),(R Z7316 u16 16),(R u1 Z12 1)⟩,⟨(R u92 Z599 92),Z3603,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1248 u96 96),(R (R Z5269 u32 32) u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2025,Z6418,Z2025,Z2025⟩⟩,⟨⟨Z162,Z2893,(R Z7492 u94 94),Z162⟩,⟨Z898,Z3861,Z898,Z898⟩,⟨(R u92 Z1395 92),(R (R Z5548 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2202,Z6714,Z2202,Z2202⟩⟩,⟨⟨Z309,(R u109 Z3151 109),(R Z7777 u94 94),Z309⟩,⟨(R u92 Z1029 92),(R Z4644 u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1592,(R (R (R Z5786 u32 32) u96 96) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2317 109),Z6895,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z404,Z3412,Z404,Z404⟩,⟨Z1148,(R (R Z5020 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1870,Z6142,Z1870,Z1870⟩,⟨(R u113 Z2519 113),(R Z7139 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2754,(R (R Z7364 u16 16) u94 94),(R u65 Z31 65)⟩,⟨(R u109 Z660 109),Z3671,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1283,(R (R Z5374 u32 32) u96 96),Z1283,Z1283⟩,⟨(R u56 Z2052 56),Z6476,(R u56 Z2052 56),(R u56 Z2052 56)⟩⟩,⟨⟨Z187,Z2968,Z7554,Z187⟩,⟨Z931,(R (R Z4084 u32 32) u96 96),Z931,Z931⟩,⟨(R (R u92 Z1461 92) u96 96),(R (R Z5653 u32 32) u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u107 Z2226 107),Z6757,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z343,Z3255,Z7838,Z343⟩,⟨Z1072,Z4792,Z1072,Z1072⟩,⟨(R Z1622 u96 96),Z5978,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u45 Z2337 45),Z6934,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z471,Z3462,Z471,Z471⟩,⟨Z1164,(R Z5090 u78 78),Z1164,Z1164⟩,⟨Z1890,Z6210,Z1890,Z1890⟩,⟨(R u113 Z2551 113),(R Z7186 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2813,Z7411,(R u65 Z64 65)⟩,⟨Z750,Z3719,Z750,Z750⟩,⟨Z1316,Z5443,Z1316,Z1316⟩,⟨(R u56 Z2068 56),(R Z6580 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨(R u65 Z232 65),Z2999,Z7614,(R u65 Z232 65)⟩,⟨Z980,(R (R Z4382 u32 32) u96 96),Z980,Z980⟩,⟨Z1505,(R (R Z5716 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u43 Z2244 43),Z6801,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z366,Z3318,Z366,Z366⟩,⟨Z1100,(R (R Z4860 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨(R Z2457 u16 16),Z6976,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z506 u78 78),Z3506,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1184,(R Z5127 u78 78),Z1184,Z1184⟩,⟨Z1965,(R Z6274 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2605 113),(R Z7229 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R u56 Z2845 56) 64),(R Z7454 u94 94),(R u65 Z116 65)⟩,⟨Z812,Z3773,Z812,Z812⟩,⟨(R u92 Z1349 92),Z5482,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2101 u120 120),Z6634,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z273,(R Z3076 u28 28),Z7674,Z273⟩,⟨Z1005,(R (R Z4560 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1536,(R (R Z5763 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u107 Z2276 107),(R Z6854 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z388,Z3359,Z388,Z388⟩,⟨Z1122,(R (R Z4927 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u107 Z1830 107),Z6082,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2500 49),Z7027,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3555,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1201,(R Z5167 u78 78),Z1201,Z1201⟩,⟨Z1989,Z6342,Z1989,Z1989⟩,⟨Z2668,Z7279,Z2668,Z2668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2718 113),(R (R Z7323 u16 16) u94 94),(R u65 Z19 65)⟩,⟨(R u92 Z607 92),Z3620,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5274 u32 32) u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2032,Z6434,Z2032,Z2032⟩⟩,⟨⟨Z166,(R u113 Z2924 113),Z7508,Z166⟩,⟨Z906,Z3874,Z906,Z906⟩,⟨Z1412,(R (R Z5598 u32 32) u96 96),Z1412,Z1412⟩,⟨Z2206,Z6725,Z2206,Z2206⟩⟩,⟨⟨Z323,(R u64 Z3171 64),(R Z7783 u94 94),Z323⟩,⟨(R u92 Z1033 92),Z4745,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1610,Z5790,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6906,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z411 1),Z3432,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1152,(R Z5064 u78 78),Z1152,Z1152⟩,⟨Z1877,Z6160,Z1877,Z1877⟩,⟨(R u49 Z2523 49),(R Z7143 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2781 u120 120) u126 126),(R (R Z7368 u16 16) u94 94),(R u1 Z36 1)⟩,⟨Z688,Z3680,Z688,Z688⟩,⟨Z1293,(R (R Z5379 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2056,Z6486,Z2056,Z2056⟩⟩,⟨⟨Z191,Z2975,Z7574,Z191⟩,⟨Z936,(R Z4160 u78 78),Z936,Z936⟩,⟨(R (R u92 Z1465 92) u96 96),(R (R Z5666 u32 32) u96 96),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u107 Z2232 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z349,(R Z3262 u128 128),Z349,Z349⟩,⟨Z1082,Z4815,Z1082,Z1082⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5993 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),Z6942,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z480,Z3467,Z480,Z480⟩,⟨Z1168,(R Z5096 u78 78),Z1168,Z1168⟩,⟨(R u109 Z1925 109),Z6226,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2555 113),Z7195,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2831,Z7418,(R u65 Z68 65)⟩,⟨Z755,Z3738,Z755,Z755⟩,⟨Z1326,Z5456,Z1326,Z1326⟩,⟨Z2079,(R Z6586 u94 94),Z2079,Z2079⟩⟩,⟨⟨Z244,(R u107 Z3028 107),(R Z7634 u94 94),Z244⟩,⟨Z985,(R (R Z4431 u32 32) u96 96),Z985,Z985⟩,⟨Z1510,(R Z5736 u126 126),Z1510,Z1510⟩,⟨(R u43 Z2248 43),Z6823,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z376,Z3322,Z376,Z376⟩,⟨Z1104,(R (R Z4865 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1779,(R Z6037 u16 16),Z1779,Z1779⟩,⟨(R Z2482 u128 128),Z6980,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z3521,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1188,(R Z5142 u78 78),Z1188,Z1188⟩,⟨Z1972,Z6294,Z1972,Z1972⟩,⟨(R u113 Z2616 113),Z7235,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u56 Z2849 56) 64),(R Z7458 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z3813,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1371,Z5518,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6653,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z285,Z3092,(R Z7697 u94 94),Z285⟩,⟨(R u92 Z1017 92),(R (R Z4568 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1540 u32 32),(R (R Z5768 u32 32) u96 96),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 Z2300 45),Z6867,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z392,Z3376,Z392,Z392⟩,⟨Z1128,(R (R Z4969 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1841,Z6102,Z1841,Z1841⟩,⟨(R u113 Z2507 113),(R Z7056 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨Z1207,(R (R Z5181 u78 78) u126 126),Z1207,Z1207⟩,⟨Z1993,(R Z6366 u94 94),Z1993,Z1993⟩,⟨(R Z2675 u120 120),(R Z7293 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2726 113),(R Z7330 u16 16),(R u65 Z23 65)⟩,⟨(R u92 Z611 92),Z3637,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1261,Z5321,Z1261,Z1261⟩,⟨Z2043,(R Z6457 u94 94),Z2043,Z2043⟩⟩,⟨⟨Z175,Z2942,(R Z7532 u94 94),Z175⟩,⟨Z921,Z3886,Z921,Z921⟩,⟨(R u92 Z1447 92),(R (R Z5611 u32 32) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2214 43),(R Z6732 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z330,Z3211,(R Z7788 u94 94),Z330⟩,⟨Z1042,(R Z4757 u78 78),Z1042,Z1042⟩,⟨Z1614,(R Z5852 u126 126),Z1614,Z1614⟩,⟨(R u109 Z2328 109),(R Z6918 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3439,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1156,(R Z5075 u78 78),Z1156,Z1156⟩,⟨Z1882,Z6178,Z1882,Z1882⟩,⟨(R u49 Z2527 49),Z7161,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2785 u126 126),(R Z7386 u16 16),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z3688,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1304,(R Z5388 u126 126),Z1304,Z1304⟩,⟨Z2060,Z6510,Z2060,Z2060⟩⟩,⟨⟨(R u1 Z195 1),Z2988,(R Z7598 u94 94),(R u1 Z195 1)⟩,⟨Z958,Z4259,Z958,Z958⟩,⟨Z1471,(R (R Z5671 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u107 Z2236 107),Z6780,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z353,(R u64 Z3267 64),Z353,Z353⟩,⟨Z1091,Z4835,Z1091,Z1091⟩,⟨Z1742,Z5998,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6962 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z485,Z3493,Z485,Z485⟩,⟨Z1176,(R Z5107 u78 78),Z1176,Z1176⟩,⟨Z1949,(R Z6246 u16 16),Z1949,Z1949⟩,⟨Z2574,Z7200,Z2574,Z2574⟩⟩⟩,⟨⟨⟨Z87,(R Z2835 u120 120),Z7428,Z87⟩,⟨Z767,Z3759,Z767,Z767⟩,⟨(R Z1333 u28 28),(R (R Z5465 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2086,Z6602,Z2086,Z2086⟩⟩,⟨⟨Z261,(R u107 Z3037 107),(R Z7653 u94 94),Z261⟩,⟨Z990,(R (R Z4476 u32 32) u96 96),Z990,Z990⟩,⟨(R Z1516 u94 94),(R (R Z5754 u32 32) u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2252 43),(R Z6830 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z380,Z3328,Z380,Z380⟩,⟨Z1108,Z4869,Z1108,Z1108⟩,⟨Z1784,Z6050,Z1784,Z1784⟩,⟨(R Z2486 u128 128),(R Z7004 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z3536,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1192,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1192,Z1192⟩,⟨Z1981,Z6306,Z1981,Z1981⟩,⟨(R u56 Z2645 56),(R Z7258 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩⟩,⟨⟨⟨Z139,(R u56 Z2853 56),Z7471,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),Z3825,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1387 92),Z5533,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2174,Z6674,Z2174,Z2174⟩⟩,⟨⟨(R Z294 u78 78),(R Z3099 u128 128),(R Z7703 u94 94),(R Z294 u78 78)⟩,⟨Z1021,(R (R Z4580 u32 32) u96 96),Z1021,Z1021⟩,⟨Z1572,(R (R Z5773 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z6872,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z396,Z3384,Z396,Z396⟩,⟨Z1137,(R (R Z5002 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R Z7086 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3578,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u56 Z1214 56),Z5214,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2000,Z6374,Z2000,Z2000⟩,⟨(R Z2679 u120 120),(R (R Z7298 u16 16) u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u49 Z2694 49),(R Z7309 u16 16),(R u1 Z7 1)⟩,⟨(R u92 Z594 92),Z3598,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1230,(R (R Z5258 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2020,Z6402,Z2020,Z2020⟩⟩,⟨⟨Z159,(R u64 (R u56 Z2858 56) 64),Z7484,Z159⟩,⟨(R u113 (R u65 Z875 65) 113),Z3848,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1392 92),(R (R Z5544 u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2196,Z6694,Z2196,Z2196⟩⟩,⟨⟨(R Z299 u78 78),(R u109 Z3145 109),(R Z7772 u94 94),(R Z299 u78 78)⟩,⟨(R u92 Z1026 92),Z4620,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1588,(R (R Z5780 u32 32) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2314 109),Z6888,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z401,Z3394,Z401,Z401⟩,⟨(R Z1145 u94 94),(R (R Z5016 u32 32) u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1864,(R Z6136 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2516 113),Z7114,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 Z2748 56),(R (R Z7344 u16 16) u94 94),(R u65 Z28 65)⟩,⟨(R u45 Z634 45),Z3654,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1279,(R Z5350 u126 126),Z1279,Z1279⟩,⟨Z2049,Z6466,Z2049,Z2049⟩⟩,⟨⟨Z184,Z2962,(R Z7537 u94 94),Z184⟩,⟨Z927,(R (R Z4012 u32 32) u96 96),Z927,Z927⟩,⟨(R u92 Z1455 92),(R Z5623 u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2223 43),Z6752,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z335,Z3248,Z7827,Z335⟩,⟨Z1068,(R (R Z4774 u32 32) u96 96),Z1068,Z1068⟩,⟨(R Z1619 u96 96),Z5970,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 Z2334 45),(R Z6927 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z462,Z3456,Z462,Z462⟩,⟨Z1161,(R (R Z5086 u78 78) u126 126),Z1161,Z1161⟩,⟨Z1887,(R Z6199 u94 94),Z1887,Z1887⟩,⟨(R u49 Z2532 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z2796 56),(R Z7402 u94 94),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z3713,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1313,(R (R Z5433 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u56 Z2065 56),(R Z6570 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨(R u65 Z226 65),Z2996,(R Z7603 u94 94),(R u65 Z226 65)⟩,⟨Z968,(R Z4364 u126 126),Z968,Z968⟩,⟨Z1490,(R (R Z5712 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6794,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z360,(R u64 (R u56 Z3278 56) 64),Z360,Z360⟩,⟨Z1097,(R Z4857 u126 126),Z1097,Z1097⟩,⟨Z1769,Z6008,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6973 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨Z1181,(R Z5119 u78 78),Z1181,Z1181⟩,⟨Z1961,(R Z6266 u16 16),Z1961,Z1961⟩,⟨(R u113 Z2602 113),Z7215,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u56 Z2842 56) 64),Z7436,(R u1 Z102 1)⟩,⟨Z776,Z3765,Z776,Z776⟩,⟨Z1342,(R (R (R Z5471 u32 32) u96 96) u126 126),Z1342,Z1342⟩,⟨(R Z2098 u120 120),Z6620,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z269,Z3047,(R Z7658 u94 94),Z269⟩,⟨Z999,(R (R Z4554 u32 32) u96 96),Z999,Z999⟩,⟨Z1527,(R (R Z5760 u32 32) u96 96),Z1527,Z1527⟩,⟨(R u107 Z2273 107),(R Z6851 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z385,Z3353,Z385,Z385⟩,⟨Z1113,(R Z4901 u126 126),Z1113,Z1113⟩,⟨(R u107 Z1819 107),Z6072,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),Z7018,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3547,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1197,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1197,Z1197⟩,⟨Z1986,Z6332,Z1986,Z1986⟩,⟨Z2662,Z7272,Z2662,Z2662⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u113 Z2712 113),(R Z7318 u16 16),(R u1 Z14 1)⟩,⟨Z602,Z3606,Z602,Z602⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z5270 u32 32) u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2026,Z6422,Z2026,Z2026⟩⟩,⟨⟨Z163,(R u49 Z2898 49),Z7501,Z163⟩,⟨Z899,Z3866,Z899,Z899⟩,⟨Z1397,(R (R (R Z5549 u32 32) u96 96) u126 126),Z1397,Z1397⟩,⟨Z2203,(R Z6715 u16 16),Z2203,Z2203⟩⟩,⟨⟨Z310,(R Z3153 u126 126),(R Z7778 u94 94),Z310⟩,⟨(R u92 Z1030 92),Z4648,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1594 u32 32),(R (R Z5787 u32 32) u96 96),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 Z2320 109),Z6898,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z405,Z3415,Z405,Z405⟩,⟨Z1149,Z5023,Z1149,Z1149⟩,⟨Z1873,Z6150,Z1873,Z1873⟩,⟨(R u113 Z2520 113),(R Z7140 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2759,(R (R Z7365 u16 16) u94 94),(R u65 Z32 65)⟩,⟨(R u109 Z663 109),Z3672,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1286,(R (R Z5375 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2053,Z6478,Z2053,Z2053⟩⟩,⟨⟨Z188,Z2970,(R Z7569 u94 94),Z188⟩,⟨Z932,Z4092,Z932,Z932⟩,⟨(R (R u92 Z1462 92) u96 96),(R (R Z5663 u32 32) u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u107 Z2228 107),Z6758,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z346,(R Z3258 u128 128),Z346,Z346⟩,⟨Z1076,Z4793,Z1076,Z1076⟩,⟨(R Z1623 u96 96),Z5982,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 Z2338 45),(R Z6937 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z472,Z3463,Z472,Z472⟩,⟨Z1165,(R Z5091 u78 78),Z1165,Z1165⟩,⟨(R u45 Z1892 45),Z6214,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2552 113),Z7190,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2827,(R Z7414 u94 94),(R u65 Z65 65)⟩,⟨Z751,Z3721,Z751,Z751⟩,⟨Z1317,(R (R Z5444 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u56 Z2069 56),(R Z6582 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨(R u65 Z233 65),(R u43 Z3009 43),Z7615,(R u65 Z233 65)⟩,⟨Z981,(R (R Z4383 u32 32) u96 96),Z981,Z981⟩,⟨Z1506,Z5719,Z1506,Z1506⟩,⟨(R u43 Z2245 43),(R Z6809 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z369,Z3319,Z369,Z369⟩,⟨Z1101,(R (R Z4861 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1774,Z6018,Z1774,Z1774⟩,⟨Z2474,Z6977,Z2474,Z2474⟩⟩,⟨⟨(R Z507 u78 78),Z3510,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1185,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1185,Z1185⟩,⟨Z1966,(R Z6278 u16 16),Z1966,Z1966⟩,⟨(R u113 Z2612 113),Z7231,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u56 Z2846 56),(R Z7455 u94 94),(R u65 Z117 65)⟩,⟨Z821,Z3794,Z821,Z821⟩,⟨Z1353,Z5487,Z1353,Z1353⟩,⟨Z2102,Z6638,Z2102,Z2102⟩⟩,⟨⟨Z276,Z3080,Z7678,Z276⟩,⟨Z1008,(R (R Z4562 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1537,(R (R Z5765 u32 32) u96 96),Z1537,Z1537⟩,⟨(R u107 Z2277 107),Z6857,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z389,Z3372,Z389,Z389⟩,⟨Z1124,(R (R Z4942 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z7032,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3557,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1202,(R Z5169 u78 78),Z1202,Z1202⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨Z2669,Z7281,Z2669,Z2669⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2719 113),(R Z7325 u16 16),(R u65 Z20 65)⟩,⟨(R u92 Z608 92),Z3632,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1254,(R (R (R Z5275 u32 32) u96 96) u126 126),Z1254,Z1254⟩,⟨Z2035,Z6438,Z2035,Z2035⟩⟩,⟨⟨Z167,(R u113 Z2928 113),(R Z7513 u94 94),Z167⟩,⟨Z907,Z3875,Z907,Z907⟩,⟨(R u92 Z1441 92),(R (R Z5608 u32 32) u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2210 43),Z6726,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z326,(R u64 Z3173 64),(R Z7784 u94 94),Z326⟩,⟨Z1034,(R Z4752 u78 78),Z1034,Z1034⟩,⟨Z1611,(R Z5814 u126 126),Z1611,Z1611⟩,⟨(R u109 Z2325 109),(R Z6908 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3433,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1153,(R Z5065 u78 78),Z1153,Z1153⟩,⟨Z1879,Z6162,Z1879,Z1879⟩,⟨(R u49 Z2524 49),Z7154,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2782 u120 120) u126 126),(R Z7379 u16 16),(R u1 Z37 1)⟩,⟨Z689,Z3682,Z689,Z689⟩,⟨Z1299,(R (R (R Z5380 u32 32) u96 96) u126 126),Z1299,Z1299⟩,⟨(R u56 Z2057 56),(R Z6498 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z192,Z2976,(R Z7579 u94 94),Z192⟩,⟨Z941,(R (R Z4183 u78 78) u126 126),Z941,Z941⟩,⟨Z1466,(R (R Z5667 u32 32) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R Z6773 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z350,Z3263,Z350,Z350⟩,⟨Z1083,(R (R Z4816 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5994 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),Z6944,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨Z1170,(R Z5101 u78 78),Z1170,Z1170⟩,⟨(R u109 Z1931 109),(R Z6234 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2556 113),Z7196,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2832,Z7419,(R u65 Z69 65)⟩,⟨Z756,Z3741,Z756,Z756⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨Z2080,(R Z6588 u94 94),Z2080,Z2080⟩⟩,⟨⟨Z247,(R u107 Z3031 107),Z7637,Z247⟩,⟨Z986,(R (R Z4432 u32 32) u96 96),Z986,Z986⟩,⟨(R Z1513 u94 94),(R Z5741 u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),Z6824,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z377 u16 16),Z3324,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1105,(R (R (R Z4866 u32 32) u96 96) u126 126),Z1105,Z1105⟩,⟨Z1780,(R Z6038 u16 16),Z1780,Z1780⟩,⟨Z2483,(R Z7001 u94 94),Z2483,Z2483⟩⟩,⟨⟨(R Z511 u78 78),Z3522,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1189,(R (R Z5146 u78 78) u126 126),Z1189,Z1189⟩,⟨Z1973,Z6298,Z1973,Z1973⟩,⟨(R u113 Z2617 113),(R Z7239 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u56 Z2850 56),(R Z7459 u94 94),(R u65 Z127 65)⟩,⟨(R Z828 u96 96),Z3816,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1381 u28 28),(R Z5519 u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6654,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z286,(R u92 Z3093 92),(R Z7700 u94 94),Z286⟩,⟨Z1018,(R (R Z4570 u32 32) u96 96),Z1018,Z1018⟩,⟨(R Z1541 u32 32),(R (R Z5769 u32 32) u96 96),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 Z2301 45),Z6869,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z393,Z3378,Z393,Z393⟩,⟨Z1131,(R (R Z4981 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1849,(R Z6106 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2508 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,⟨(R u56 Z1208 56),(R (R Z5185 u78 78) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1994,(R Z6368 u94 94),Z1994,Z1994⟩,⟨(R Z2676 u120 120),(R Z7294 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2731,(R Z7332 u16 16),(R u65 Z24 65)⟩,⟨Z613,Z3639,Z613,Z613⟩,⟨Z1267,(R (R Z5330 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2044,(R Z6458 u94 94),Z2044,Z2044⟩⟩,⟨⟨Z176,Z2946,(R Z7533 u94 94),Z176⟩,⟨Z922,(R Z3978 u78 78),Z922,Z922⟩,⟨(R u92 Z1448 92),(R (R Z5612 u32 32) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2216 43),Z6736,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z331,(R u64 Z3212 64),(R Z7789 u94 94),Z331⟩,⟨Z1063,(R (R (R Z4758 u32 32) u78 78) u96 96),Z1063,Z1063⟩,⟨Z1615,Z5954,Z1615,Z1615⟩,⟨Z2329,(R Z6919 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z446 65),Z3451,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1157,(R Z5077 u78 78),Z1157,Z1157⟩,⟨Z1883,Z6182,Z1883,Z1883⟩,⟨(R u49 Z2528 49),(R Z7173 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2786 u120 120) u126 126),(R Z7388 u16 16),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z3707,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1305,(R Z5415 u126 126),Z1305,Z1305⟩,⟨(R u56 Z2061 56),Z6514,(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨(R u1 Z200 1),Z2992,(R Z7599 u94 94),(R u1 Z200 1)⟩,⟨Z959,(R (R Z4276 u32 32) u96 96),Z959,Z959⟩,⟨Z1474,(R (R Z5708 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u107 Z2237 107),Z6781,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z354,(R u64 (R u56 Z3269 56) 64),Z354,Z354⟩,⟨Z1093,Z4838,Z1093,Z1093⟩,⟨Z1754,Z6002,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6963,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z488,Z3495,Z488,Z488⟩,⟨Z1177,(R Z5109 u78 78),Z1177,Z1177⟩,⟨Z1950,(R Z6250 u16 16),Z1950,Z1950⟩,⟨Z2575,Z7203,Z2575,Z2575⟩⟩⟩,⟨⟨⟨Z88,(R Z2836 u120 120),Z7429,Z88⟩,⟨Z772,Z3760,Z772,Z772⟩,⟨(R u92 Z1335 92),(R (R Z5466 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,Z6606,Z2088,Z2088⟩⟩,⟨⟨Z262,(R u107 Z3041 107),(R Z7654 u94 94),Z262⟩,⟨Z992,(R (R Z4514 u32 32) u96 96),Z992,Z992⟩,⟨(R Z1517 u94 94),(R (R Z5755 u32 32) u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2269 107),Z6833,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z381,Z3339,Z381,Z381⟩,⟨Z1109,Z4870,Z1109,Z1109⟩,⟨(R u43 Z1789 43),Z6054,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R Z7005 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3540,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1193,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1193,Z1193⟩,⟨Z1982,(R Z6314 u94 94),Z1982,Z1982⟩,⟨(R u56 Z2646 56),(R Z7259 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u56 Z2854 56) 64),Z7474,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),Z3830,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1388 92),Z5536,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2175,Z6676,Z2175,Z2175⟩⟩,⟨⟨(R Z295 u78 78),Z3105,Z7707,(R Z295 u78 78)⟩,⟨Z1022,(R (R (R Z4582 u32 32) u96 96) u126 126),Z1022,Z1022⟩,⟨Z1583,(R (R Z5774 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u45 Z2309 45),Z6874,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z397,Z3385,Z397,Z397⟩,⟨Z1140,(R (R Z5012 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1858,Z6122,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z7095,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3589,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u56 Z1217 56),(R (R Z5225 u32 32) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2006,Z6382,Z2006,Z2006⟩,⟨(R Z2680 u120 120),(R Z7300 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41910 ok41910)
