import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31040 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212253) (lf 8600953361059888) (lf 3589)) (node (lf 26147) (lf 17483252431956) (lf 26147) (lf 26147)) (node (lf 8740173341) (lf 28499290156) (lf 8740173341) (lf 8740173341)) (node (lf 59095765) (lf 6697968228399112) (lf 59095765) (lf 59095765))) (node (node (lf 38081157) (lf 209223) (lf 38081157) (lf 38081157)) (node (lf 6051088909) (lf 17474107506704) (lf 6051088909) (lf 6051088909)) (node (lf 13576213061) (lf 14592978747446) (lf 13576213061) (lf 13576213061)) (node (lf 64869095) (lf 8387368393934860) (lf 64869095) (lf 64869095))) (node (node (lf 6581132813) (lf 207221) (lf 6581132813) (lf 6581132813)) (node (lf 32123999887) (lf 11978407427100) (lf 32123999887) (lf 32123999887)) (node (lf 8318657665534092) (lf 8741144315871304) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 66969295) (lf 8315763772384276) (lf 66969295) (lf 66969295))) (node (node (lf 78361) (lf 17063668106782) (lf 78361) (lf 78361)) (node (lf 49638037) (lf 11978412153886) (lf 49638037) (lf 49638037)) (node (lf 114393) (lf 14525085546532) (lf 114393) (lf 114393)) (node (lf 65400565) (lf 6697284791723044) (lf 65400565) (lf 65400565)))) (node (node (node (lf 83603) (lf 197927) (lf 8386962519522364) (lf 83603)) (node (lf 8034429470852228) (lf 6554757911556112) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740697631) (lf 8738529486074926) (lf 8740697631) (lf 8740697631)) (node (lf 59093665) (lf 5991532539160588) (lf 59093665) (lf 59093665))) (node (node (lf 53302923) (lf 221519) (lf 53302923) (lf 53302923)) (node (lf 23801976461) (lf 6132958833949720) (lf 23801976461) (lf 23801976461)) (node (lf 8036632797480068) (lf 33333768246) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 119527) (lf 6625951021549582) (lf 119527) (lf 119527))) (node (node (lf 38083209) (lf 13420736819216) (lf 38083209) (lf 38083209)) (node (lf 10700453750265872) (lf 12530312829980) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 106189) (lf 8741145121177678) (lf 106189) (lf 106189)) (node (lf 119473) (lf 12941315307556) (lf 119473) (lf 119473))) (node (node (lf 79387) (lf 51207214) (lf 79387) (lf 79387)) (node (lf 10915272581735446) (lf 8738527338591262) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 25473609) (lf 16383600024618) (lf 25473609) (lf 25473609)) (node (lf 33353327) (lf 6626366559638566) (lf 33353327) (lf 33353327)))) (node (node (node (lf 39131781) (lf 208177) (lf 39131781) (lf 39131781)) (node (lf 61165193) (lf 6414432739015696) (lf 61165193) (lf 61165193)) (node (lf 17062194719) (lf 8741140826210350) (lf 17062194719) (lf 17062194719)) (node (lf 120515) (lf 8385169370662924) (lf 120515) (lf 120515))) (node (node (lf 23257750149) (lf 221531) (lf 23257750149) (lf 23257750149)) (node (lf 8316454742348940) (lf 23393754136) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 11964549641) (lf 33334816826) (lf 11964549641) (lf 11964549641)) (node (lf 62773995) (lf 11703824700436) (lf 62773995) (lf 62773995))) (node (node (lf 11416119827) (lf 13425302336536) (lf 11416119827) (lf 11416119827)) (node (lf 25146780339) (lf 24981304348) (lf 25146780339) (lf 25146780339)) (node (lf 115345) (lf 14522662278152) (lf 115345) (lf 115345)) (node (lf 13096848487663668) (lf 13492681738288) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 9998691925764108) (lf 13770116599866) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 65367705) (lf 8739901728136222) (lf 65367705) (lf 65367705)) (node (lf 47699) (lf 16385215355964) (lf 47699) (lf 47699)) (node (lf 197891) (lf 6626779413372970) (lf 197891) (lf 197891)))) (node (node (node (lf 52236935) (lf 220475) (lf 52236935) (lf 52236935)) (node (lf 25144679083) (lf 12388849969168) (lf 25144679083) (lf 25144679083)) (node (lf 17480431529118) (lf 27427641396) (lf 17480431529118) (lf 17480431529118)) (node (lf 64344805) (lf 6626775386841100) (lf 64344805) (lf 64344805))) (node (node (lf 23526186635) (lf 201065) (lf 23526186635) (lf 23526186635)) (node (lf 14910510631) (lf 17062862815256) (lf 14910510631) (lf 14910510631)) (node (lf 8247326714725514) (lf 17070110579776) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62245549) (lf 8596276678510612) (lf 62245549) (lf 62245549))) (node (node (lf 7471476828873860) (lf 26894700572) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15717393941) (lf 17482160576540) (lf 15717393941) (lf 15717393941)) (node (lf 32941386389) (lf 14522665423892) (lf 32941386389) (lf 32941386389)) (node (lf 31780407) (lf 8596416264948772) (lf 31780407) (lf 31780407))) (node (node (lf 7824008820896910) (lf 14045667956808) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25685227163) (lf 8738116900775980) (lf 25685227163) (lf 25685227163)) (node (lf 128735) (lf 12940772145160) (lf 128735) (lf 128735)) (node (lf 203021) (lf 8601364872617002) (lf 203021) (lf 203021))))) (node (node (node (node (lf 69253) (lf 220445) (lf 8175717504284722) (lf 69253)) (node (lf 91811) (lf 58769475) (lf 91811) (lf 91811)) (node (lf 8740170269) (lf 34136456236) (lf 8740170269) (lf 8740170269)) (node (lf 49759) (lf 8386818101245960) (lf 49759) (lf 49759))) (node (node (lf 7047339141565572) (lf 216393) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14641550861) (lf 27418204176) (lf 14641550861) (lf 14641550861)) (node (lf 5840189336398889988) (lf 17479207780406) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770887) (lf 11015017736206) (lf 62770887) (lf 62770887))) (node (node (lf 18698144586764) (lf 214393) (lf 18698144586764) (lf 18698144586764)) (node (lf 6697148857535630) (lf 14177439071260) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11758050531118094) (lf 34143796296) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 34288293551) (lf 8316450967156756) (lf 34288293551) (lf 34288293551))) (node (node (lf 19253271211016) (lf 51199006) (lf 19253271211016) (lf 19253271211016)) (node (lf 64318101) (lf 6556683935967262) (lf 64318101) (lf 64318101)) (node (lf 108231) (lf 16247770109988) (lf 108231) (lf 108231)) (node (lf 128635) (lf 6909078220601380) (lf 128635) (lf 128635)))) (node (node (node (lf 3412485) (lf 207143) (lf 8319479992864828) (lf 3412485)) (node (lf 10351222038742022) (lf 11976528377872) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17062723127) (lf 45645870) (lf 17062723127) (lf 17062723127)) (node (lf 54887) (lf 8313701114325004) (lf 54887) (lf 54887))) (node (node (lf 10342373899) (lf 217429) (lf 10342373899) (lf 10342373899)) (node (lf 25412589197) (lf 7188490004479000) (lf 25412589197) (lf 25412589197)) (node (lf 20745735) (lf 48791610) (lf 20745735) (lf 20745735)) (node (lf 119525) (lf 6626363338413070) (lf 119525) (lf 119525))) (node (node (lf 46473865) (lf 13421542128656) (lf 46473865) (lf 46473865)) (node (lf 46489261) (lf 14179586563100) (lf 46489261) (lf 46489261)) (node (lf 115407) (lf 34145369166) (lf 115407) (lf 115407)) (node (lf 64875251) (lf 11704633152550) (lf 64875251) (lf 64875251))) (node (node (lf 15481371) (lf 51210292) (lf 15481371) (lf 15481371)) (node (lf 48064167) (lf 14039999610910) (lf 48064167) (lf 48064167)) (node (lf 23368217) (lf 15349722413104) (lf 23368217) (lf 23368217)) (node (lf 34291445439) (lf 8174891259944998) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 51718789) (lf 211253) (lf 51718789) (lf 51718789)) (node (lf 61164169) (lf 8947707548285968) (lf 61164169) (lf 61164169)) (node (lf 25684700847) (lf 24474840116) (lf 25684700847) (lf 25684700847)) (node (lf 8530729332999330) (lf 6626088192068620) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7189451020506244) (lf 215393) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6589011495) (lf 7049264343574552) (lf 6589011495) (lf 6589011495)) (node (lf 11547632701049864) (lf 14183076237376) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 65920747) (lf 13078214245396) (lf 65920747) (lf 65920747))) (node (node (lf 11422413333) (lf 14044985595928) (lf 11422413333) (lf 11422413333)) (node (lf 32664022707) (lf 26862452764) (lf 32664022707) (lf 32664022707)) (node (lf 42515) (lf 15346491738124) (lf 42515) (lf 42515)) (node (lf 32947153589) (lf 16791485081650) (lf 32947153589) (lf 32947153589))) (node (node (lf 10069198377858062) (lf 48842298) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 127641) (lf 8741138678726686) (lf 127641) (lf 127641)) (node (lf 63071) (lf 6272457225279496) (lf 63071) (lf 63071)) (node (lf 206083) (lf 8385998030921770) (lf 206083) (lf 206083)))) (node (node (node (lf 52252295) (lf 213313) (lf 52252295) (lf 52252295)) (node (lf 31590276779) (lf 12526288923664) (lf 31590276779) (lf 31590276779)) (node (lf 17071677) (lf 30112006196) (lf 17071677) (lf 17071677)) (node (lf 62245573) (lf 8385994004389900) (lf 62245573) (lf 62245573))) (node (node (lf 27824824975) (lf 209257) (lf 27824824975) (lf 27824824975)) (node (lf 14914706983) (lf 8739763483875352) (lf 14914706983) (lf 14914706983)) (node (lf 11687544079550476) (lf 55617600) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 122479) (lf 6204151675507732) (lf 122479) (lf 122479))) (node (node (lf 8139287) (lf 17948) (lf 8139287) (lf 8139287)) (node (lf 15717386773) (lf 17483234322460) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530516) (lf 29974151206) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400551) (lf 8174478674646052) (lf 65400551) (lf 65400551))) (node (node (lf 30241275545) (lf 14595952257100) (lf 30241275545) (lf 30241275545)) (node (lf 25684698795) (lf 24472742956) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 8385168833792008) (lf 108187) (lf 108187)) (node (lf 216337) (lf 8175030041076784) (lf 216337) (lf 216337))))) (node (node (node (node (lf 99973) (lf 217375) (lf 8176267260102706) (lf 99973)) (node (lf 10280715586651140) (lf 65111672) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 25416001708) (lf 24204830766) (lf 25416001708) (lf 25416001708)) (node (lf 115423) (lf 5217064030575628) (lf 115423) (lf 115423))) (node (node (lf 11279883) (lf 215373) (lf 11279883) (lf 11279883)) (node (lf 8200149517) (lf 30102568976) (lf 8200149517) (lf 8200149517)) (node (lf 28641168005) (lf 8739904949361718) (lf 28641168005) (lf 28641168005)) (node (lf 8671741968485542) (lf 11428945218574) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21647138445) (lf 199555) (lf 21647138445) (lf 21647138445)) (node (lf 8386960926002318) (lf 41434140) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 62758599) (lf 28507678796) (lf 62758599) (lf 62758599)) (node (lf 8953285932850350) (lf 8598063384919060) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 42283671) (lf 12804950881324) (lf 42283671) (lf 42283671)) (node (lf 32930876053) (lf 6556821374921758) (lf 32930876053) (lf 32930876053)) (node (lf 102039) (lf 15349719791654) (lf 102039) (lf 102039)) (node (lf 66975475) (lf 8597928093448228) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9705989) (lf 203051) (lf 8601373194116200) (lf 9705989)) (node (lf 60640903) (lf 13763241588752) (lf 60640903) (lf 60640903)) (node (lf 8471211567) (lf 8739766436665390) (lf 8471211567) (lf 8471211567)) (node (lf 124645) (lf 13078212148236) (lf 124645) (lf 124645))) (node (node (lf 10346570253) (lf 213335) (lf 10346570253) (lf 10346570253)) (node (lf 31859237549) (lf 6556133374842904) (lf 31859237549) (lf 31859237549)) (node (lf 60658375) (lf 26892341306) (lf 60658375) (lf 60658375)) (node (lf 127721) (lf 6626913094231054) (lf 127721) (lf 127721))) (node (node (lf 13383187) (lf 13770105589776) (lf 13383187) (lf 13383187)) (node (lf 90797) (lf 17478134029340) (lf 90797) (lf 90797)) (node (lf 105161) (lf 33341632596) (lf 105161) (lf 105161)) (node (lf 64874163) (lf 16377557605414) (lf 64874163) (lf 64874163))) (node (node (lf 49102491) (lf 13770115551286) (lf 49102491) (lf 49102491)) (node (lf 64847543) (lf 17063668121630) (lf 64847543) (lf 64847543)) (node (lf 65385173) (lf 14526165583932) (lf 65385173) (lf 65385173)) (node (lf 17557083503806) (lf 6697972254930982) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 3936775) (lf 210231) (lf 3936775) (lf 3936775)) (node (lf 15966584522888) (lf 8737563386861584) (lf 15966584522888) (lf 15966584522888)) (node (lf 34275686063) (lf 13768073445428) (lf 34275686063) (lf 34275686063)) (node (lf 27576901) (lf 6274519346467852) (lf 27576901) (lf 27576901))) (node (node (lf 73231) (lf 221537) (lf 73231) (lf 73231)) (node (lf 8468586023) (lf 12527362665496) (lf 8468586023) (lf 8468586023)) (node (lf 61182661) (lf 52465728) (lf 61182661) (lf 61182661)) (node (lf 61707947) (lf 16376749153300) (lf 61707947) (lf 61707947))) (node (node (lf 28628560531) (lf 42807320) (lf 28628560531) (lf 28628560531)) (node (lf 8527149196461202) (lf 30089969692) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108179) (lf 15349712975884) (lf 108179) (lf 108179)) (node (lf 32943483573) (lf 16243071440956) (lf 32943483573) (lf 32943483573))) (node (node (lf 25677872795) (lf 28496930880) (lf 25677872795) (lf 25677872795)) (node (lf 8471209515) (lf 34132786206) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 6624438387743752) (lf 63051) (lf 63051)) (node (lf 220075) (lf 6697972791801898) (lf 220075) (lf 220075)))) (node (node (node (lf 3359904261) (lf 220481) (lf 3359904261) (lf 3359904261)) (node (lf 8245948021818506) (lf 8738525459543056) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 99907) (lf 7190418176373814) (lf 99907) (lf 99907)) (node (lf 60132005) (lf 6697968765270028) (lf 60132005) (lf 60132005))) (node (node (lf 6132957785691270) (lf 207213) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526251) (lf 7895888303269912) (lf 32124526251) (lf 32124526251)) (node (lf 62233291) (lf 66649152) (lf 62233291) (lf 62233291)) (node (lf 12886153764588590) (lf 6626776460582932) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 40185491) (lf 34142485532) (lf 40185491) (lf 40185491)) (node (lf 47539877) (lf 6345027946043422) (lf 47539877) (lf 47539877)) (node (lf 61017) (lf 29977296946) (lf 61017) (lf 61017)) (node (lf 66973415) (lf 6626778608066596) (lf 66973415) (lf 66973415))) (node (node (lf 15414813339792) (lf 53577292) (lf 15414813339792) (lf 15414813339792)) (node (lf 8809175004832938) (lf 45121580) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 8811378329097370) (lf 6626362533106696) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 206101) (lf 8175717235849264) (lf 206101) (lf 206101))))) (node (node (node (node (lf 99975) (lf 199973) (lf 8601228507404338) (lf 99975)) (node (lf 60119717) (lf 66684542) (lf 60119717) (lf 60119717)) (node (lf 49637548) (lf 8738254608165934) (lf 49637548) (lf 49637548)) (node (lf 115297) (lf 6624438924614668) (lf 115297) (lf 115297))) (node (node (lf 53287563) (lf 213327) (lf 53287563) (lf 53287563)) (node (lf 14645746213) (lf 20417886232) (lf 14645746213) (lf 14645746213)) (node (lf 8036632798268098) (lf 28501911606) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 24755145329736) (lf 13490529536014) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 23794622089) (lf 211867) (lf 23794622089) (lf 23794622089)) (node (lf 8737021457) (lf 17065547159580) (lf 8737021457) (lf 8737021457)) (node (lf 32132404879) (lf 8953900354302028) (lf 32132404879) (lf 32132404879)) (node (lf 122545) (lf 11429486808100) (lf 122545) (lf 122545))) (node (node (lf 56963733) (lf 13425308103726) (lf 56963733) (lf 56963733)) (node (lf 8470160919) (lf 8738252460682270) (lf 8470160919) (lf 8470160919)) (node (lf 25473621) (lf 14525355555882) (lf 25473621) (lf 25473621)) (node (lf 65918651) (lf 8319476771639332) (lf 65918651) (lf 65918651)))) (node (node (node (lf 18106885) (lf 198961) (lf 18106885) (lf 18106885)) (node (lf 43862665) (lf 17061789054992) (lf 43862665) (lf 43862665)) (node (lf 17062196783) (lf 8951010109725742) (lf 17062196783) (lf 17062196783)) (node (lf 124647) (lf 6625950753114124) (lf 124647) (lf 124647))) (node (node (lf 4830535838627795972) (lf 221527) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31859235469) (lf 11977606847512) (lf 31859235469) (lf 31859235469)) (node (lf 102985) (lf 27697650746) (lf 102985) (lf 102985)) (node (lf 29153899) (lf 8316450161850382) (lf 29153899) (lf 29153899))) (node (node (lf 47001235) (lf 51191824) (lf 47001235) (lf 47001235)) (node (lf 7933291059) (lf 17478939338780) (lf 7933291059) (lf 7933291059)) (node (lf 105105) (lf 34150087776) (lf 105105) (lf 105105)) (node (lf 16271074901) (lf 13491876431914) (lf 16271074901) (lf 16271074901))) (node (node (lf 9996488740972556) (lf 47793718) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 48065177) (lf 26885001246) (lf 48065177) (lf 48065177)) (node (lf 65385161) (lf 16243057802812) (lf 65385161) (lf 65385161)) (node (lf 33354305) (lf 8386822127777830) (lf 33354305) (lf 33354305)))) (node (node (node (lf 18632199) (lf 210235) (lf 18632199) (lf 18632199)) (node (lf 5370334616419582986) (lf 11976533105680) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34275683999) (lf 47218740) (lf 34275683999) (lf 34275683999)) (node (lf 30722629) (lf 8315212942824460) (lf 30722629) (lf 30722629))) (node (node (lf 10611335695) (lf 204131) (lf 10611335695) (lf 10611335695)) (node (lf 14914708015) (lf 13764315349016) (lf 14914708015) (lf 14914708015)) (node (lf 28089931) (lf 53516352) (lf 28089931) (lf 28089931)) (node (lf 25028547102764) (lf 6274108103346196) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 28635900549) (lf 24470383644) (lf 28635900549) (lf 28635900549)) (node (lf 8201201173) (lf 52465692) (lf 8201201173) (lf 8201201173)) (node (lf 6128138514200037396) (lf 14522663851022) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16868812368052) (lf 15968461967422) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 25677346447) (lf 83520) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048289818) (lf 7049267027929132) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 6624850704607240) (lf 113363) (lf 113363)) (node (lf 204041) (lf 8386822664648746) (lf 204041) (lf 204041)))) (node (node (node (lf 38081159) (lf 202053) (lf 38081159) (lf 38081159)) (node (lf 8200149547) (lf 14175560040464) (lf 8200149547) (lf 8200149547)) (node (lf 102083) (lf 25012237366) (lf 102083) (lf 102083)) (node (lf 27577895) (lf 8386818638116876) (lf 27577895) (lf 27577895))) (node (node (lf 7259959083474566) (lf 209263) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 23533014671) (lf 33325903896) (lf 23533014671) (lf 23533014671)) (node (lf 62241485) (lf 7895894745720904) (lf 62241485) (lf 62241485)) (node (lf 66969323) (lf 8315626333429780) (lf 66969323) (lf 66969323))) (node (node (lf 41758355) (lf 13770109259806) (lf 41758355) (lf 41758355)) (node (lf 32932981427) (lf 23126890526) (lf 32932981427) (lf 32932981427)) (node (lf 36375) (lf 29980442686) (lf 36375) (lf 36375)) (node (lf 127609) (lf 8315628480913444) (lf 127609) (lf 127609))) (node (node (lf 30107054224) (lf 54101582) (lf 30107054224) (lf 30107054224)) (node (lf 8809174868251802) (lf 8739766168229932) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 25475613) (lf 6697143594672136) (lf 25475613) (lf 25475613)) (node (lf 217369) (lf 8316592164207664) (lf 217369) (lf 217369)))))) (node (node (node (node (node (lf 5637) (lf 215325) (lf 8601228238968880) (lf 5637)) (node (lf 84643) (lf 17072546181216) (lf 84643) (lf 84643)) (node (lf 8202775069) (lf 8951422158153772) (lf 8202775069) (lf 8202775069)) (node (lf 59095757) (lf 6909074462504968) (lf 59095757) (lf 59095757))) (node (node (lf 52761221) (lf 211273) (lf 52761221) (lf 52761221)) (node (lf 14641550885) (lf 8739487532224528) (lf 14641550885) (lf 14641550885)) (node (lf 10353936901) (lf 15417615614006) (lf 10353936901) (lf 10353936901)) (node (lf 61198023) (lf 8319473550413836) (lf 61198023) (lf 61198023))) (node (node (lf 6581132809) (lf 209269) (lf 6581132809) (lf 6581132809)) (node (lf 25681546895) (lf 21223193628) (lf 25681546895) (lf 25681546895)) (node (lf 106063) (lf 30117249096) (lf 106063) (lf 106063)) (node (lf 66969263) (lf 8597238751192084) (lf 66969263) (lf 66969263))) (node (node (lf 19244814706696) (lf 17063668123166) (lf 19244814706696) (lf 19244814706696)) (node (lf 64322229) (lf 8737702704864286) (lf 64322229) (lf 64322229)) (node (lf 111303) (lf 15349719267364) (lf 111303) (lf 111303)) (node (lf 65399529) (lf 8315765919867940) (lf 65399529) (lf 65399529)))) (node (node (node (lf 99987) (lf 200999) (lf 8176268602279996) (lf 99987)) (node (lf 85543) (lf 10464704606224) (lf 85543) (lf 85543)) (node (lf 17062723131) (lf 25010140206) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383648) (lf 6202638773266444) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 7118946179815563) (lf 211285) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25412589221) (lf 6344065068055576) (lf 25412589221) (lf 25412589221)) (node (lf 101959) (lf 34139077686) (lf 101959) (lf 101959)) (node (lf 33481412297) (lf 8314800894396430) (lf 33481412297) (lf 33481412297))) (node (node (lf 42279565) (lf 21915252752) (lf 42279565) (lf 42279565)) (node (lf 20899323730960) (lf 23370685468) (lf 20899323730960) (lf 20899323730960)) (node (lf 59088585) (lf 30118821966) (lf 59088585) (lf 59088585)) (node (lf 32005804208) (lf 13078754262052) (lf 32005804208) (lf 32005804208))) (node (node (lf 8141339) (lf 17480965225518) (lf 8141339) (lf 8141339)) (node (lf 10915271640894486) (lf 25005945886) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 31769177) (lf 16795916888106) (lf 31769177) (lf 31769177)) (node (lf 33349183) (lf 8174478943081510) (lf 33349183) (lf 33349183)))) (node (node (node (lf 43326085) (lf 197939) (lf 43326085) (lf 43326085)) (node (lf 90789) (lf 10877021469712) (lf 90789) (lf 90789)) (node (lf 17062190623) (lf 30110433326) (lf 17062190623) (lf 17062190623)) (node (lf 120483) (lf 8596275604768780) (lf 120483) (lf 120483))) (node (node (lf 27560059533) (lf 207763) (lf 27560059533) (lf 27560059533)) (node (lf 8316454338906252) (lf 6415945641256984) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 14112033289) (lf 8953897938382906) (lf 14112033289) (lf 14112033289)) (node (lf 65919723) (lf 12116141563924) (lf 65919723) (lf 65919723))) (node (node (lf 3898878469) (lf 21917368344) (lf 3898878469) (lf 3898878469)) (node (lf 32662973107) (lf 15418152481820) (lf 32662973107) (lf 32662973107)) (node (lf 15420865220752) (lf 13074975980552) (lf 15420865220752) (lf 15420865220752)) (node (lf 13096641922902068) (lf 15966582919216) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 81439) (lf 14044994508858) (lf 81439) (lf 81439)) (node (lf 92825) (lf 27690310686) (lf 92825) (lf 92825)) (node (lf 47691) (lf 16795921606716) (lf 47691) (lf 47691)) (node (lf 201987) (lf 6908254392180778) (lf 201987) (lf 201987)))) (node (node (node (lf 43851399) (lf 205119) (lf 43851399) (lf 43851399)) (node (lf 31587130027) (lf 8738113142679568) (lf 31587130027) (lf 31587130027)) (node (lf 17480430476446) (lf 7473267276291124) (lf 17480430476446) (lf 17480430476446)) (node (lf 61196997) (lf 6908250365648908) (lf 61196997) (lf 61196997))) (node (node (lf 21378702983) (lf 202089) (lf 21378702983) (lf 21378702983)) (node (lf 14914706987) (lf 39878680) (lf 14914706987) (lf 14914706987)) (node (lf 105037) (lf 54041664) (lf 105037) (lf 105037)) (node (lf 62233261) (lf 6274245542300692) (lf 62233261) (lf 62233261))) (node (node (lf 14592727393412) (lf 27431573532) (lf 14592727393412) (lf 14592727393412)) (node (lf 8201194005) (lf 54041628) (lf 8201194005) (lf 8201194005)) (node (lf 32939281045) (lf 14525081352212) (lf 32939281045) (lf 32939281045)) (node (lf 33353271) (lf 6204153822991396) (lf 33353271) (lf 33353271))) (node (node (lf 7824008820894862) (lf 14595423774792) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 33738816187) (lf 24204306476) (lf 33738816187) (lf 33738816187)) (node (lf 114331) (lf 5992631513925640) (lf 114331) (lf 114331)) (node (lf 204045) (lf 6626917657633840) (lf 204045) (lf 204045))))) (node (node (node (node (lf 71301) (lf 210207) (lf 8386823738390578) (lf 71301)) (node (lf 84517) (lf 58820192) (lf 84517) (lf 84517)) (node (lf 8740166173) (lf 7049267296364590) (lf 8740166173) (lf 8740166173)) (node (lf 48719) (lf 8597924335351816) (lf 48719) (lf 48719))) (node (node (lf 71179) (lf 221513) (lf 71179) (lf 71179)) (node (lf 8200149541) (lf 8739899849088016) (lf 8200149541) (lf 8200149541)) (node (lf 5840189336935760900) (lf 26891292726) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62770855) (lf 5780426573490190) (lf 62770855) (lf 62770855))) (node (node (lf 18698144586760) (lf 215971) (lf 18698144586760) (lf 18698144586760)) (node (lf 8386960926004390) (lf 14589757504540) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 11759152057324558) (lf 8739907902151756) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 34288291535) (lf 8386819711858708) (lf 34288291535) (lf 34288291535))) (node (node (lf 19253271209992) (lf 12392634017836) (lf 19253271209992) (lf 19253271209992)) (node (lf 25414683285) (lf 12390729017374) (lf 25414683285) (lf 25414683285)) (node (lf 126675) (lf 16383598451748) (lf 126675) (lf 126675)) (node (lf 33355371) (lf 8175715625236516) (lf 33355371) (lf 33355371)))) (node (node (node (lf 9703941) (lf 208167) (lf 8389848737566780) (lf 9703941)) (node (lf 48062119) (lf 12388846811152) (lf 48062119) (lf 48062119)) (node (lf 8740691487) (lf 17478134038574) (lf 8740691487) (lf 8740691487)) (node (lf 6381115388755739682) (lf 11291505739788) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 3896777221) (lf 218453) (lf 3896777221) (lf 3896777221)) (node (lf 31859235499) (lf 7258858749180952) (lf 31859235499) (lf 31859235499)) (node (lf 27037191) (lf 17479744651322) (lf 27037191) (lf 27037191)) (node (lf 33481411273) (lf 6626775655276558) (lf 33481411273) (lf 33481411273))) (node (node (lf 46482065) (lf 13424763366416) (lf 46482065) (lf 46482065)) (node (lf 90799) (lf 14591904996380) (lf 90799) (lf 90799)) (node (lf 59088529) (lf 8741145926484052) (lf 59088529) (lf 59088529)) (node (lf 65923827) (lf 12116950016038) (lf 65923827) (lf 65923827))) (node (node (lf 15482395) (lf 17480966798388) (lf 15482395) (lf 15482395)) (node (lf 64843443) (lf 14177439088670) (lf 64843443) (lf 64843443)) (node (lf 31765017) (lf 16247773255728) (lf 31765017) (lf 31765017)) (node (lf 34291441343) (lf 8597103728156710) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 51726981) (lf 214325) (lf 51726981) (lf 51726981)) (node (lf 90761) (lf 6133919832889360) (lf 90761) (lf 90761)) (node (lf 25684700831) (lf 7894105354957876) (lf 25684700831) (lf 25684700831)) (node (lf 117349) (lf 6907563170876428) (lf 117349) (lf 117349))) (node (node (lf 14041896524426) (lf 217441) (lf 14041896524426) (lf 14041896524426)) (node (lf 8468586027) (lf 7190001832978456) (lf 8468586027) (lf 8468586027)) (node (lf 52793029) (lf 14595394670656) (lf 52793029) (lf 52793029)) (node (lf 62772939) (lf 13490531108884) (lf 62772939) (lf 62772939))) (node (node (lf 11422415381) (lf 14594741413912) (lf 11422415381) (lf 11422415381)) (node (lf 32664020627) (lf 27400372252) (lf 32664020627) (lf 32664020627)) (node (lf 109267) (lf 14522663326732) (lf 109267) (lf 109267)) (node (lf 33484557013) (lf 13081975487548) (lf 33484557013) (lf 33484557013))) (node (node (lf 10069198377856014) (lf 51213370) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33333799064) (lf 30106239006) (lf 33333799064) (lf 33333799064)) (node (lf 42571) (lf 6624300948789256) (lf 42571) (lf 42571)) (node (lf 207763) (lf 8597104265027626) (lf 207763) (lf 207763)))) (node (node (node (lf 6977933276680327) (lf 215361) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6556273527833738) (lf 8738250581634064) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17071665) (lf 33333243956) (lf 17071665) (lf 17071665)) (node (lf 62245541) (lf 8597100238495756) (lf 62245541) (lf 62245541))) (node (node (lf 23529856651) (lf 199021) (lf 23529856651) (lf 23529856651)) (node (lf 14910508559) (lf 27420301336) (lf 14910508559) (lf 14910508559)) (node (lf 11688643591178252) (lf 58769472) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 17074804303) (lf 6626364143719444) (lf 17074804303) (lf 17074804303))) (node (node (lf 14430743) (lf 83484) (lf 14430743) (lf 14430743)) (node (lf 10844766129644564) (lf 58769436) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8599858840176788) (lf 28364587050) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400503) (lf 8315216164049956) (lf 65400503) (lf 65400503))) (node (node (lf 30241275537) (lf 14595960645708) (lf 30241275537) (lf 30241275537)) (node (lf 25684694683) (lf 7471891813004332) (lf 25684694683) (lf 25684694683)) (node (lf 128715) (lf 8596275067897864) (lf 128715) (lf 128715)) (node (lf 218385) (lf 8597242509288496) (lf 218385) (lf 218385))))) (node (node (node (node (lf 71303) (lf 218399) (lf 8387373494208562) (lf 71303)) (node (lf 5263726381305709572) (lf 17488075881592) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25416001708) (lf 6556823522405422) (lf 25416001708) (lf 25416001708)) (node (lf 114383) (lf 11014211902476) (lf 114383) (lf 114383))) (node (node (lf 37558923) (lf 216397) (lf 37558923) (lf 37558923)) (node (lf 14645748269) (lf 33323806736) (lf 14645748269) (lf 14645748269)) (node (lf 30791801541) (lf 27696602166) (lf 30791801541) (lf 30791801541)) (node (lf 119401) (lf 12116139991054) (lf 119401) (lf 119401))) (node (node (lf 23794622093) (lf 201607) (lf 23794622093) (lf 23794622093)) (node (lf 90673) (lf 12392604915740) (lf 90673) (lf 90673)) (node (lf 54365839) (lf 8741144852742220) (lf 54365839) (lf 54365839)) (node (lf 122605) (lf 8176263233570836) (lf 122605) (lf 122605))) (node (node (lf 21649238665) (lf 13425307579436) (lf 21649238665) (lf 21649238665)) (node (lf 8597930391455892) (lf 12528167971870) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 126615) (lf 14523476500522) (lf 126615) (lf 126615)) (node (lf 66975467) (lf 8316590553594916) (lf 66975467) (lf 66975467)))) (node (node (node (lf 18094597) (lf 208171) (lf 18094597) (lf 18094597)) (node (lf 31052357287) (lf 14038120544272) (lf 31052357287) (lf 31052357287)) (node (lf 8471211551) (lf 27426068526) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 13490529011724) (lf 117443) (lf 117443))) (node (node (lf 10346576397) (lf 214359) (lf 10346576397) (lf 10346576397)) (node (lf 25412586125) (lf 23125317656) (lf 25412586125) (lf 25412586125)) (node (lf 52792967) (lf 8739768047278138) (lf 52792967) (lf 52792967)) (node (lf 119497) (lf 6697969033705486) (lf 119497) (lf 119497))) (node (node (lf 39660179) (lf 14044983498768) (lf 39660179) (lf 39660179)) (node (lf 46488209) (lf 12805997094940) (lf 46488209) (lf 46488209)) (node (lf 53842577) (lf 34146942036) (lf 53842577) (lf 53842577)) (node (lf 65922739) (lf 12117486886954) (lf 65922739) (lf 65922739))) (node (node (lf 49100435) (lf 14044993460278) (lf 49100435) (lf 49100435)) (node (lf 25683644055) (lf 41451550) (lf 25683644055) (lf 25683644055)) (node (lf 56994457) (lf 15971287879740) (lf 56994457) (lf 56994457)) (node (lf 17556546632894) (lf 6909078489036838) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 10228231) (lf 213303) (lf 10228231) (lf 10228231)) (node (lf 87595) (lf 23123220496) (lf 87595) (lf 87595)) (node (lf 34275686047) (lf 14042952400948) (lf 34275686047) (lf 34275686047)) (node (lf 27576869) (lf 6626363069977612) (lf 27576869) (lf 27576869))) (node (node (lf 10607664651) (lf 197987) (lf 10607664651) (lf 10607664651)) (node (lf 6589009423) (lf 7471614250740760) (lf 6589009423) (lf 6589009423)) (node (lf 52791945) (lf 14183613110336) (lf 52791945) (lf 52791945)) (node (lf 8812479994762410) (lf 16789066016788) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28635900563) (lf 51195928) (lf 28635900563) (lf 28635900563)) (node (lf 8527424074368146) (lf 33317486620) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 109141) (lf 13075512851468) (lf 109141) (lf 109141)) (node (lf 17075377129684) (lf 16380510395452) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 21650812559) (lf 28476212800) (lf 21650812559) (lf 21650812559)) (node (lf 5658706694147429402) (lf 7259960945171500) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 38427) (lf 11015016163336) (lf 38427) (lf 38427)) (node (lf 222127) (lf 6909079025907754) (lf 222127) (lf 222127)))) (node (node (node (lf 9804456457) (lf 222127) (lf 9804456457) (lf 9804456457)) (node (lf 8245948290253962) (lf 25002275856) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 35395) (lf 7260786921075766) (lf 35395) (lf 35395)) (node (lf 118375) (lf 6909074999375884) (lf 118375) (lf 118375))) (node (node (lf 7258857692533894) (lf 209261) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25682075279) (lf 8740313239693336) (lf 25682075279) (lf 25682075279)) (node (lf 53843597) (lf 8739769926326344) (lf 53843597) (lf 53843597)) (node (lf 12885122300288046) (lf 6697145205284884) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41759383) (lf 12528863702046) (lf 41759383) (lf 41759383)) (node (lf 47539861) (lf 6556134180149278) (lf 47539861) (lf 47539861)) (node (lf 45591) (lf 25274918460) (lf 45591) (lf 45591)) (node (lf 66973367) (lf 6697147352768548) (lf 66973367) (lf 66973367))) (node (node (lf 30107057304) (lf 17482160576547) (lf 30107057304) (lf 30107057304)) (node (lf 8809175004832922) (lf 7191378906877996) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 113245) (lf 6696731277808648) (lf 113245) (lf 113245)) (node (lf 211225) (lf 8316454725253168) (lf 211225) (lf 211225))))) (node (node (node (node (lf 75403) (lf 202021) (lf 6909218880781372) (lf 75403)) (node (lf 47532677) (lf 10464695169040) (lf 47532677) (lf 47532677)) (node (lf 97855) (lf 24473267246) (lf 97855) (lf 97855)) (node (lf 24202299619416) (lf 8313288797461516) (lf 24202299619416) (lf 24202299619416))) (node (node (lf 44899979) (lf 215375) (lf 44899979) (lf 44899979)) (node (lf 14641547789) (lf 14588952197144) (lf 14641547789) (lf 14641547789)) (node (lf 7473132551373956) (lf 8951423500331062) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 24755145328712) (lf 16376747580430) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 38084233) (lf 217471) (lf 38084233) (lf 38084233)) (node (lf 8737020433) (lf 45111324) (lf 8737020433) (lf 8737020433)) (node (lf 32132402831) (lf 34144844876) (lf 32132402831) (lf 32132402831)) (node (lf 121577) (lf 11704364717092) (lf 121577) (lf 121577))) (node (node (lf 42283657) (lf 26218102830) (lf 42283657) (lf 42283657)) (node (lf 15988452903) (lf 24469072926) (lf 15988452903) (lf 15988452903)) (node (lf 23374409) (lf 14526160865322) (lf 23374409) (lf 23374409)) (node (lf 17488499299514) (lf 8389845516341284) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 37032581) (lf 201009) (lf 37032581) (lf 37032581)) (node (lf 90791) (lf 37763088) (lf 90791) (lf 90791)) (node (lf 17062196767) (lf 8740316192483374) (lf 17062196767) (lf 17062196767)) (node (lf 118467) (lf 6696319497816076) (lf 118467) (lf 118467))) (node (node (lf 4830535840239196676) (lf 210267) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 6626779844921484) (lf 7259958260816920) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14112034373) (lf 8740317803096122) (lf 14112034373) (lf 14112034373)) (node (lf 28628523) (lf 8386818906552334) (lf 28628523) (lf 28628523))) (node (node (lf 7400970914441363) (lf 17480957361168) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5516420680164066322) (lf 24444431388) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 115401) (lf 34156379256) (lf 115401) (lf 115401)) (node (lf 15733664309) (lf 16378094476330) (lf 15733664309) (lf 15733664309))) (node (node (lf 9998687764228108) (lf 51211318) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 65367733) (lf 8739764289181726) (lf 65367733) (lf 65367733)) (node (lf 56988313) (lf 16247776401468) (lf 56988313) (lf 56988313)) (node (lf 33342017) (lf 8389845784776742) (lf 33342017) (lf 33342017)))) (node (node (node (lf 37556871) (lf 212283) (lf 37556871) (lf 37556871)) (node (lf 5372024291182269986) (lf 8737700825816080) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275679903) (lf 7472854959427636) (lf 34275679903) (lf 34275679903)) (node (lf 30722597) (lf 8385581687526412) (lf 30722597) (lf 30722597))) (node (node (lf 10615529999) (lf 207203) (lf 10615529999) (lf 10615529999)) (node (lf 14911036943) (lf 14039194304536) (lf 14911036943) (lf 14911036943)) (node (lf 54368971) (lf 17482160576576) (lf 54368971) (lf 54368971)) (node (lf 12814616116631596) (lf 6625951826855956) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 12389946041476) (lf 26220194844) (lf 12389946041476) (lf 12389946041476)) (node (lf 15719492147) (lf 14183613110300) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523092) (lf 12938342332430) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17075373451444) (lf 6203878945082404) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 25677344399) (lf 34368) (lf 25677344399) (lf 25677344399)) (node (lf 5660817756472759322) (lf 7190004517333036) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 113355) (lf 8595175556261896) (lf 113355) (lf 113355)) (node (lf 206089) (lf 8597928898754602) (lf 206089) (lf 206089)))) (node (node (node (lf 40178311) (lf 204101) (lf 40178311) (lf 40178311)) (node (lf 6588487181) (lf 15412515340304) (lf 6588487181) (lf 6588487181)) (node (lf 104131) (lf 8949636793922614) (lf 104131) (lf 104131)) (node (lf 29150759) (lf 8597924872222732) (lf 29150759) (lf 29150759))) (node (node (lf 7259959083209862) (lf 218023) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123999911) (lf 8953893374980120) (lf 32123999911) (lf 32123999911)) (node (lf 58038925) (lf 8740319682144328) (lf 58038925) (lf 58038925)) (node (lf 62772911) (lf 8597101312237588) (lf 62772911) (lf 62772911))) (node (node (lf 41758343) (lf 14044987168798) (lf 41758343) (lf 41758343)) (node (lf 32930883237) (lf 8948671500015646) (lf 32930883237) (lf 32930883237)) (node (lf 60951) (lf 14522669618212) (lf 60951) (lf 60951)) (node (lf 31779433) (lf 8385997225615396) (lf 31779433) (lf 31779433))) (node (node (lf 18979) (lf 55617571) (lf 18979) (lf 18979)) (node (lf 96829) (lf 27425544236) (lf 96829) (lf 96829)) (node (lf 24422989) (lf 8385993467518984) (lf 24422989) (lf 24422989)) (node (lf 218393) (lf 8598067143015472) (lf 218393) (lf 218393)))))) (node (node (node (node (node (lf 5639) (lf 217373) (lf 8601365677923376) (lf 5639)) (node (lf 85667) (lf 58769443) (lf 85667) (lf 85667)) (node (lf 8202770973) (lf 30109909036) (lf 8202770973) (lf 8202770973)) (node (lf 58043085) (lf 8175711867140104) (lf 58043085) (lf 58043085))) (node (node (lf 40182409) (lf 213321) (lf 40182409) (lf 40182409)) (node (lf 8199099917) (lf 26881331216) (lf 8199099917) (lf 8199099917)) (node (lf 11428727301) (lf 17066889347126) (lf 11428727301) (lf 11428727301)) (node (lf 61197991) (lf 8600948529221644) (lf 61197991) (lf 61197991))) (node (node (lf 6581131785) (lf 203659) (lf 6581131785) (lf 6581131785)) (node (lf 32128196263) (lf 13765120637980) (lf 32128196263) (lf 32128196263)) (node (lf 14918915655) (lf 33338486856) (lf 14918915655) (lf 14918915655)) (node (lf 62758575) (lf 6697969839011860) (lf 62758575) (lf 62758575))) (node (node (lf 9857674860046344) (lf 17068644167710) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 47532693) (lf 23395327006) (lf 47532693) (lf 47532693)) (node (lf 126681) (lf 15349987703844) (lf 126681) (lf 126681)) (node (lf 65399513) (lf 8597240898675748) (lf 65399513) (lf 65399513)))) (node (node (node (lf 6836920372497540) (lf 202023) (lf 8317006091683900) (lf 6836920372497540)) (node (lf 10351222040579618) (lf 20438855696) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8740695599) (lf 8949635720180782) (lf 8740695599) (lf 8740695599)) (node (lf 52837) (lf 6624851241478156) (lf 52837) (lf 52837))) (node (node (lf 72205) (lf 212309) (lf 72205) (lf 72205)) (node (lf 23264578189) (lf 10878095211544) (lf 23264578189) (lf 23264578189)) (node (lf 20746823) (lf 13768878751802) (lf 20746823) (lf 20746823)) (node (lf 65393383) (lf 8596275873204238) (lf 65393383) (lf 65393383))) (node (node (lf 46473869) (lf 19344930832) (lf 46473869) (lf 46473869)) (node (lf 20899323729936) (lf 13767268129820) (lf 20899323729936) (lf 20899323729936)) (node (lf 106185) (lf 33340059726) (lf 106185) (lf 106185)) (node (lf 124531) (lf 16377289169956) (lf 124531) (lf 124531))) (node (node (lf 7616019) (lf 17068649934900) (lf 7616019) (lf 7616019)) (node (lf 10915272581729302) (lf 8949633572697118) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473561) (lf 12942905735216) (lf 25473561) (lf 25473561)) (node (lf 6885977045520137278) (lf 8596691411293222) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51714693) (lf 202035) (lf 51714693) (lf 51714693)) (node (lf 84617) (lf 8736601314180112) (lf 84617) (lf 84617)) (node (lf 5733016363415923758) (lf 33331671086) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 124611) (lf 5992769489751052) (lf 124611) (lf 124611))) (node (node (lf 11839114384516) (lf 211297) (lf 11839114384516) (lf 11839114384516)) (node (lf 8316454742345868) (lf 6556683130660888) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 11547632701049924) (lf 34140126266) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 62248651) (lf 12253580518420) (lf 62248651) (lf 62248651))) (node (node (lf 7121154581) (lf 26212335640) (lf 7121154581) (lf 7121154581)) (node (lf 25146254995) (lf 17067426214940) (lf 25146254995) (lf 25146254995)) (node (lf 43603) (lf 21511579148) (lf 43603) (lf 43603)) (node (lf 33484564181) (lf 16378899782704) (lf 33484564181) (lf 33484564181))) (node (node (lf 10069194215795726) (lf 14594750326842) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 127669) (lf 8951007962242078) (lf 127669) (lf 127669)) (node (lf 63069) (lf 15972899016766) (lf 63069) (lf 63069)) (node (lf 203659) (lf 8174891796815914) (lf 203659) (lf 203659)))) (node (node (node (lf 52240007) (lf 209815) (lf 52240007) (lf 52240007)) (node (lf 25144153739) (lf 24196966416) (lf 25144153739) (lf 25144153739)) (node (lf 8949980942916766) (lf 27696077876) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61196965) (lf 8174887770284044) (lf 61196965) (lf 61196965))) (node (node (lf 23526186631) (lf 204137) (lf 23526186631) (lf 23526186631)) (node (lf 14910510607) (lf 7472851201331224) (lf 14910510607) (lf 14910510607)) (node (lf 14649952781) (lf 15421642156096) (lf 14649952781) (lf 14649952781)) (node (lf 31869737645) (lf 6626089265810452) (lf 31869737645) (lf 31869737645))) (node (node (lf 14592728181380) (lf 28496930844) (lf 14592728181380) (lf 14592728181380)) (node (lf 15719492133) (lf 17070915889180) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530564) (lf 28363014180) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400563) (lf 6626366291203108) (lf 65400563) (lf 65400563))) (node (node (lf 7824008685366414) (lf 52528712) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25416263339) (lf 8949223134881836) (lf 25416263339) (lf 25416263339)) (node (lf 108235) (lf 6274106492733448) (lf 108235) (lf 108235)) (node (lf 211217) (lf 6697286402335792) (lf 211217) (lf 211217))))) (node (node (node (node (lf 75397) (lf 213279) (lf 8597929972496434) (lf 75397)) (node (lf 10277415978025988) (lf 17484863044704) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8201198109) (lf 7471479764576302) (lf 8201198109) (lf 8201198109)) (node (lf 65119) (lf 8386955540200456) (lf 65119) (lf 65119))) (node (node (lf 3938827) (lf 211277) (lf 3938827) (lf 3938827)) (node (lf 6588484109) (lf 27686640656) (lf 6588484109) (lf 6588484109)) (node (lf 28642218693) (lf 8739767510407222) (lf 28642218693) (lf 28642218693)) (node (lf 64868007) (lf 6624851509913614) (lf 64868007) (lf 64868007))) (node (node (lf 18698144585736) (lf 219513) (lf 18698144585736) (lf 18698144585736)) (node (lf 8385998717799566) (lf 15414394371100) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 11759152057322510) (lf 27702369356) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 34288291503) (lf 8597925945964564) (lf 34288291503) (lf 34288291503))) (node (node (lf 21649239701) (lf 13424502269996) (lf 21649239701) (lf 21649239701)) (node (lf 32932981413) (lf 8738115021727774) (lf 32932981413) (lf 32932981413)) (node (lf 126687) (lf 14522670142502) (lf 126687) (lf 126687)) (node (lf 33355323) (lf 8316453114640420) (lf 33355323) (lf 33355323)))) (node (node (node (lf 18092549) (lf 197931) (lf 8390123615475772) (lf 18092549)) (node (lf 60645031) (lf 12526286288912) (lf 60645031) (lf 60645031)) (node (lf 17062723119) (lf 8739491558756398) (lf 17062723119) (lf 17062723119)) (node (lf 118501) (lf 12116139466764) (lf 118501) (lf 118501))) (node (node (lf 6047408653) (lf 221525) (lf 6047408653) (lf 6047408653)) (node (lf 31855040141) (lf 21246262296) (lf 31855040141) (lf 31855040141)) (node (lf 5876288089845695494) (lf 7472855764734010) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65393381) (lf 6697144399978510) (lf 65393381) (lf 65393381))) (node (node (lf 6203464102779016) (lf 13425300239376) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 46489233) (lf 17065815596060) (lf 46489233) (lf 46489233)) (node (lf 106129) (lf 30120394836) (lf 106129) (lf 106129)) (node (lf 64349875) (lf 12941583743014) (lf 64349875) (lf 64349875))) (node (node (lf 41760403) (lf 13425310200886) (lf 41760403) (lf 41760403)) (node (lf 50163367) (lf 14589757521950) (lf 50163367) (lf 50163367)) (node (lf 59093717) (lf 16791205094960) (lf 59093717) (lf 59093717)) (node (lf 17557085609182) (lf 6626916315456550) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 6907426824589445) (lf 219445) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 119473) (lf 6345026066995216) (lf 119473) (lf 119473)) (node (lf 34275686071) (lf 8738530291381300) (lf 34275686071) (lf 34275686071)) (node (lf 28627557) (lf 8174200575511564) (lf 28627557) (lf 28627557))) (node (node (lf 14041895736452) (lf 218465) (lf 14041895736452) (lf 14041895736452)) (node (lf 6589011471) (lf 7260370577680408) (lf 6589011471) (lf 6589011471)) (node (lf 52792969) (lf 15420031537216) (lf 52792969) (lf 52792969)) (node (lf 62772907) (lf 15964432289812) (lf 62772907) (lf 62772907))) (node (node (lf 4973805503337735172) (lf 15419375140888) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 6556824359486610) (lf 27669331996) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 108227) (lf 15348102357004) (lf 108227) (lf 108227)) (node (lf 33484556981) (lf 13494292351036) (lf 33484556981) (lf 33484556981))) (node (node (lf 5155429569463331854) (lf 26894700608) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 33327476766) (lf 95803) (lf 95803)) (node (lf 63059) (lf 6694669693491208) (lf 63059) (lf 63059)) (node (lf 208131) (lf 6626916852327466) (lf 208131) (lf 208131)))) (node (node (node (lf 70153) (lf 217409) (lf 70153) (lf 70153)) (node (lf 8245948290520738) (lf 24465402896) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17070641) (lf 34138553396) (lf 17070641) (lf 17070641)) (node (lf 64342725) (lf 6626912825795596) (lf 64342725) (lf 64342725))) (node (node (lf 23529856647) (lf 200045) (lf 23529856647) (lf 23529856647)) (node (lf 14914706959) (lf 7473263518194712) (lf 14914706959) (lf 14914706959)) (node (lf 11688645605233676) (lf 65073216) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 17074802255) (lf 6907839122527252) (lf 17074802255) (lf 17074802255))) (node (node (lf 14433815) (lf 34332) (lf 14433815) (lf 14433815)) (node (lf 10844766129637396) (lf 65073180) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 45651) (lf 29976772656) (lf 45651) (lf 45651)) (node (lf 66973427) (lf 8385584908751908) (lf 66973427) (lf 66973427))) (node (node (lf 30241272465) (lf 17069853438028) (lf 30241272465) (lf 30241272465)) (node (lf 33738815147) (lf 25009615916) (lf 33738815147) (lf 33738815147)) (node (lf 104091) (lf 6626087655197704) (lf 104091) (lf 104091)) (node (lf 220433) (lf 6697973597108272) (lf 220433) (lf 220433))))) (node (node (node (node (lf 75399) (lf 220447) (lf 8389847395389490) (lf 75399)) (node (lf 47536805) (lf 17488084270200) (lf 47536805) (lf 47536805)) (node (lf 49640628) (lf 12530315455534) (lf 49640628) (lf 49640628)) (node (lf 130783) (lf 5780013988191244) (lf 130783) (lf 130783))) (node (node (lf 40704651) (lf 218445) (lf 40704651) (lf 40704651)) (node (lf 14642600461) (lf 8953892301238288) (lf 14642600461) (lf 14642600461)) (node (lf 28642216581) (lf 7895892329801782) (lf 28642216581) (lf 28642216581)) (node (lf 24755145329764) (lf 12253578945550) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 38084237) (lf 213919) (lf 38084237) (lf 38084237)) (node (lf 8737021485) (lf 12804923349020) (lf 8737021485) (lf 8737021485)) (node (lf 62758543) (lf 30118297676) (lf 62758543) (lf 62758543)) (node (lf 122601) (lf 8387369467676692) (lf 122601) (lf 122601))) (node (node (lf 42283669) (lf 51206188) (lf 42283669) (lf 42283669)) (node (lf 93751) (lf 7260508821941278) (lf 93751) (lf 93751)) (node (lf 8670640303869078) (lf 14523744937002) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975419) (lf 8598065532402724) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9710085) (lf 216367) (lf 9710085) (lf 9710085)) (node (lf 8104935922943110) (lf 14175560022032) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196791) (lf 8739903875619886) (lf 17062196791) (lf 17062196791)) (node (lf 117411) (lf 5992632050796556) (lf 117411) (lf 117411))) (node (node (lf 4829408839209325572) (lf 217431) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31859235493) (lf 8948670694709272) (lf 31859235493) (lf 31859235493)) (node (lf 60661447) (lf 27429214266) (lf 60661447) (lf 60661447)) (node (lf 65393353) (lf 6909075267811342) (lf 65393353) (lf 65393353))) (node (node (lf 40708755) (lf 17068640497680) (lf 40708755) (lf 40708755)) (node (lf 90769) (lf 17066620905500) (lf 90769) (lf 90769)) (node (lf 115405) (lf 33344778336) (lf 115405) (lf 115405)) (node (lf 8813030826419378) (lf 12942120613930) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12803069781130) (lf 14594749278262) (lf 12803069781130) (lf 12803069781130)) (node (lf 8668436843023510) (lf 17475986554910) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65389273) (lf 16243057796668) (lf 65389273) (lf 65389273)) (node (lf 8989227831901374) (lf 8175715893671974) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 10231303) (lf 214327) (lf 10231303) (lf 10231303)) (node (lf 7931189803) (lf 6415532250651664) (lf 7931189803) (lf 7931189803)) (node (lf 25683648159) (lf 14180391878708) (lf 25683648159) (lf 25683648159)) (node (lf 28625477) (lf 6907838048785420) (lf 28625477) (lf 28625477))) (node (node (lf 10607664647) (lf 200035) (lf 10607664647) (lf 10607664647)) (node (lf 14911036967) (lf 24467500056) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 15420568410176) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 121453) (lf 5851895635134484) (lf 121453) (lf 121453))) (node (node (lf 28628560517) (lf 17480959458328) (lf 28628560517) (lf 28628560517)) (node (lf 92725) (lf 32796) (lf 92725) (lf 92725)) (node (lf 15725791765) (lf 13487829714956) (lf 15725791765) (lf 15725791765)) (node (lf 17075377129652) (lf 16792827258940) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 25677872791) (lf 30115938368) (lf 25677872791) (lf 25677872791)) (node (lf 5660817894048293930) (lf 23398997036) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 63003) (lf 5780425768183816) (lf 63003) (lf 63003)) (node (lf 198921) (lf 8175716430542890) (lf 198921) (lf 198921)))) (node (node (node (lf 9290325648739332) (lf 198981) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 88621) (lf 13763241607184) (lf 88621) (lf 88621)) (node (lf 36419) (lf 7471893155181622) (lf 36419) (lf 36419)) (node (lf 29151847) (lf 8175712404011020) (lf 29151847) (lf 29151847))) (node (node (lf 7259957204161670) (lf 203119) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32124526223) (lf 28494047256) (lf 32124526223) (lf 32124526223)) (node (lf 62233285) (lf 27432884296) (lf 62233285) (lf 62233285)) (node (lf 12886153764576302) (lf 6908251439390740) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 40185479) (lf 13424767036446) (lf 40185479) (lf 40185479)) (node (lf 64318131) (lf 7470927861274654) (lf 64318131) (lf 64318131)) (node (lf 42567) (lf 28369305660) (lf 42567) (lf 42567)) (node (lf 64868023) (lf 6908253586874404) (lf 64868023) (lf 64868023))) (node (node (lf 30107057296) (lf 17482160576579) (lf 30107057296) (lf 30107057296)) (node (lf 8809175004828826) (lf 7472853885685804) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 25475669) (lf 8385581150655496) (lf 25475669) (lf 25475669)) (node (lf 213273) (lf 8386823469955120) (lf 213273) (lf 213273))))) (node (node (node (node (lf 83595) (lf 207141) (lf 8175856285416508) (lf 83595)) (node (lf 60115589) (lf 6343651677450256) (lf 60115589) (lf 60115589)) (node (lf 8740697655) (lf 8949360842271790) (lf 8740697655) (lf 8740697655)) (node (lf 59095769) (lf 8594763776269324) (lf 59095769) (lf 59095769))) (node (node (lf 53288587) (lf 216399) (lf 53288587) (lf 53288587)) (node (lf 14645746189) (lf 39860248) (lf 14645746189) (lf 14645746189)) (node (lf 8036082504795268) (lf 8741141899952182) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393383) (lf 6203738553337870) (lf 65393383) (lf 65393383))) (node (node (lf 23798817423) (lf 205185) (lf 23798817423) (lf 23798817423)) (node (lf 20899323730988) (lf 17477865592860) (lf 20899323730988) (lf 20899323730988)) (node (lf 8389164117101710) (lf 28508203086) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62247601) (lf 12116681580580) (lf 62247601) (lf 62247601))) (node (node (lf 56967833) (lf 14044991363118) (lf 56967833) (lf 56967833)) (node (lf 10911423350197270) (lf 8949358694788126) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 31765077) (lf 15971283161130) (lf 31765077) (lf 31765077)) (node (lf 130687) (lf 8601226628356132) (lf 130687) (lf 130687)))) (node (node (node (lf 39129733) (lf 203057) (lf 39129733) (lf 39129733)) (node (lf 85641) (lf 17474107488272) (lf 85641) (lf 85641)) (node (lf 8470158879) (lf 28499814446) (lf 8470158879) (lf 8470158879)) (node (lf 118435) (lf 8174063136557068) (lf 118435) (lf 118435))) (node (node (lf 23257750155) (lf 212315) (lf 23257750155) (lf 23257750155)) (node (lf 8316454742348964) (lf 7471064494922776) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 9816541705) (lf 28502960186) (lf 9816541705) (lf 9816541705)) (node (lf 29152843) (lf 11291507836948) (lf 29152843) (lf 29152843))) (node (node (lf 76309) (lf 26212317208) (lf 76309) (lf 76309)) (node (lf 5516420955041973266) (lf 15417615608860) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 59085457) (lf 9639002118152) (lf 59085457) (lf 59085457)) (node (lf 16271067733) (lf 12942925920304) (lf 16271067733) (lf 16271067733))) (node (node (lf 9998691925767188) (lf 17480967322678) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 93849) (lf 27421874206) (lf 93849) (lf 93849)) (node (lf 65385113) (lf 16380497274428) (lf 65385113) (lf 65385113)) (node (lf 31769153) (lf 8601364335746086) (lf 31769153) (lf 31769153)))) (node (node (node (lf 39654023) (lf 215355) (lf 39654023) (lf 39654023)) (node (lf 5372023466279846922) (lf 23391656976) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 13150432353438) (lf 26890768436) (lf 13150432353438) (lf 13150432353438)) (node (lf 26511909) (lf 8596687921632268) (lf 26511909) (lf 26511909))) (node (node (lf 10615537167) (lf 209251) (lf 10615537167) (lf 10615537167)) (node (lf 8468059687) (lf 14176633782296) (lf 8468059687) (lf 8468059687)) (node (lf 61709003) (lf 14596199980096) (lf 61709003) (lf 61709003)) (node (lf 62248621) (lf 6696320571557908) (lf 62248621) (lf 62248621))) (node (node (lf 14588969297028) (lf 26221245468) (lf 14588969297028) (lf 14588969297028)) (node (lf 7126927893) (lf 15420568410140) (lf 7126927893) (lf 7126927893)) (node (lf 32940337813) (lf 28361959444) (lf 32940337813) (lf 32940337813)) (node (lf 126583) (lf 6274247689784356) (lf 126583) (lf 126583))) (node (node (lf 7821947101064334) (lf 99904) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25685227187) (lf 7260373262034988) (lf 25685227187) (lf 25685227187)) (node (lf 128733) (lf 11291504691208) (lf 128733) (lf 128733)) (node (lf 198925) (lf 8389846321647658) (lf 198925) (lf 198925)))) (node (node (node (lf 52761223) (lf 206149) (lf 52761223) (lf 52761223)) (node (lf 14642600491) (lf 17061789073424) (lf 14642600491) (lf 14642600491)) (node (lf 100933) (lf 14043220836406) (lf 100933) (lf 100933)) (node (lf 27037223) (lf 8316587332369420) (lf 27037223) (lf 27037223))) (node (node (lf 74257) (lf 199029) (lf 74257) (lf 74257)) (node (lf 25681548943) (lf 34131213336) (lf 25681548943) (lf 25681548943)) (node (lf 62233229) (lf 28506630216) (lf 62233229) (lf 62233229)) (node (lf 66969319) (lf 6626913899537428) (lf 66969319) (lf 66969319))) (node (node (lf 48053911) (lf 14594742986782) (lf 48053911) (lf 48053911)) (node (lf 32930883221) (lf 6415534129699870) (lf 32930883221) (lf 32930883221)) (node (lf 6165082517612825622) (lf 14523474927652) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13237654830239832) (lf 8597103459721252) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 20003) (lf 55617603) (lf 20003) (lf 20003)) (node (lf 8740173365) (lf 27693980716) (lf 8740173365) (lf 8740173365)) (node (lf 24422941) (lf 6626912288924680) (lf 24422941) (lf 24422941)) (node (lf 220441) (lf 8317004481071152) (lf 220441) (lf 220441)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 218397) (lf 6697973865543730) (lf 4650039322884967428)) (node (lf 87715) (lf 58803808) (lf 87715) (lf 87715)) (node (lf 8740170285) (lf 33331146796) (lf 8740170285) (lf 8740170285)) (node (lf 30122813644) (lf 8316449356544008) (lf 30122813644) (lf 30122813644))) (node (node (lf 52769417) (lf 214345) (lf 52769417) (lf 52769417)) (node (lf 14645746219) (lf 8739762410133520) (lf 14645746219) (lf 14645746219)) (node (lf 5840188786643076100) (lf 47743030) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64872167) (lf 8601223407130636) (lf 64872167) (lf 64872167))) (node (node (lf 18693983049736) (lf 211321) (lf 18693983049736) (lf 18693983049736)) (node (lf 32123997839) (lf 14039999593500) (lf 32123997839) (lf 32123997839)) (node (lf 11759152057324614) (lf 8953899817431112) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 34288293583) (lf 8175713477752852) (lf 34288293583) (lf 34288293583))) (node (node (lf 19253271211028) (lf 42810398) (lf 19253271211028) (lf 19253271211028)) (node (lf 64318117) (lf 8948808938970142) (lf 64318117) (lf 64318117)) (node (lf 111255) (lf 15964957615652) (lf 111255) (lf 111255)) (node (lf 17144231350488) (lf 6697971986495524) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 68101) (lf 204071) (lf 8387374836385852) (lf 68101)) (node (lf 10351220965000198) (lf 10877012555792) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740695583) (lf 14179586572334) (lf 8740695583) (lf 8740695583)) (node (lf 58981) (lf 6906326220285964) (lf 58981) (lf 58981))) (node (node (lf 3896777227) (lf 214357) (lf 3896777227) (lf 3896777227)) (node (lf 31855040165) (lf 7047752515075096) (lf 31855040165) (lf 31855040165)) (node (lf 27041351) (lf 14043757707322) (lf 27041351) (lf 27041351)) (node (lf 65393381) (lf 6626088460504078) (lf 65393381) (lf 65393381))) (node (node (lf 42279561) (lf 26210220048) (lf 42279561) (lf 42279561)) (node (lf 46489261) (lf 14042147085340) (lf 46489261) (lf 46489261)) (node (lf 54366865) (lf 8953900622737486) (lf 54366865) (lf 54366865)) (node (lf 30729779) (lf 16789606033444) (lf 30729779) (lf 30729779))) (node (node (lf 7616011) (lf 47269428) (lf 7616011) (lf 7616011)) (node (lf 50163379) (lf 13765120655390) (lf 50163379) (lf 50163379)) (node (lf 31765065) (lf 14525088692272) (lf 31765065) (lf 31765065)) (node (lf 34291445487) (lf 6626778876502054) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 43330181) (lf 205107) (lf 43330181) (lf 43330181)) (node (lf 119461) (lf 21244165136) (lf 119461) (lf 119461)) (node (lf 5733016363415919646) (lf 34136980526) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 124579) (lf 6203875723856908) (lf 124579) (lf 124579))) (node (node (lf 14038137640068) (lf 213345) (lf 14038137640068) (lf 14038137640068)) (node (lf 89647) (lf 12389923711000) (lf 89647) (lf 89647)) (node (lf 11546531175368712) (lf 14045636759616) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 62248619) (lf 12940775290900) (lf 62248619) (lf 62248619))) (node (node (lf 11416121877) (lf 13770107686936) (lf 11416121877) (lf 11416121877)) (node (lf 32664021683) (lf 48788508) (lf 32664021683) (lf 32664021683)) (node (lf 58963) (lf 14521858017292) (lf 58963) (lf 58963)) (node (lf 33484564149) (lf 12943194355762) (lf 33484564149) (lf 33484564149))) (node (node (lf 10069198377858070) (lf 17067437518906) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65366681) (lf 28495620126) (lf 65366681) (lf 65366681)) (node (lf 47643) (lf 11013942417416) (lf 47643) (lf 47643)) (node (lf 205711) (lf 8315629286219818) (lf 205711) (lf 205711)))) (node (node (node (lf 43855495) (lf 211265) (lf 43855495) (lf 43855495)) (node (lf 31590275755) (lf 6556819495873552) (lf 31590275755) (lf 31590275755)) (node (lf 8740698673) (lf 28501387316) (lf 8740698673) (lf 8740698673)) (node (lf 64346853) (lf 8315625259687948) (lf 64346853) (lf 64346853))) (node (node (lf 23529857679) (lf 207209) (lf 23529857679) (lf 23529857679)) (node (lf 8468057615) (lf 26883428376) (lf 8468057615) (lf 8468057615)) (node (lf 11688645605233732) (lf 17070915889216) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 16317982808236) (lf 8596414117465108) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 77335) (lf 28505319452) (lf 77335) (lf 77335)) (node (lf 15719492117) (lf 55617564) (lf 15719492117) (lf 15719492117)) (node (lf 7755433910044820) (lf 29973626916) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66974455) (lf 6907841270010916) (lf 66974455) (lf 66974455))) (node (node (lf 21650813585) (lf 17481641819208) (lf 21650813585) (lf 21650813585)) (node (lf 33738290859) (lf 8738254339730476) (lf 33738290859) (lf 33738290859)) (node (lf 128723) (lf 6625950216243208) (lf 128723) (lf 128723)) (node (lf 215313) (lf 6908392636441648) (lf 215313) (lf 215313))))) (node (node (node (node (lf 83589) (lf 215327) (lf 8598067411450930) (lf 83589)) (node (lf 10280714512909316) (lf 65095288) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25416264365) (lf 8738117169211438) (lf 25416264365) (lf 25416264365)) (node (lf 48671) (lf 8600947992350728) (lf 48671) (lf 48671))) (node (node (lf 11278859) (lf 212301) (lf 11278859) (lf 11278859)) (node (lf 14642600485) (lf 28491950096) (lf 14642600485) (lf 14642600485)) (node (lf 30791799493) (lf 27428165686) (lf 30791799493) (lf 30791799493)) (node (lf 60657319) (lf 11291506264078) (lf 60657319) (lf 60657319))) (node (node (lf 19499129481) (lf 221561) (lf 19499129481) (lf 19499129481)) (node (lf 8386960926004366) (lf 17063668104220) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853350202382) (lf 8951014136257612) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288279215) (lf 8175850916707348) (lf 34288279215) (lf 34288279215))) (node (node (lf 40185493) (lf 12530072972332) (lf 40185493) (lf 40185493)) (node (lf 32932981397) (lf 24200636446) (lf 32932981397) (lf 32932981397)) (node (lf 126663) (lf 14525086070822) (lf 126663) (lf 126663)) (node (lf 32298555) (lf 8386821859342372) (lf 32298555) (lf 32298555)))) (node (node (node (lf 5511685) (lf 199979) (lf 8601229849581628) (lf 5511685)) (node (lf 60649127) (lf 19344144400) (lf 60649127) (lf 60649127)) (node (lf 17062723103) (lf 26889195566) (lf 17062723103) (lf 17062723103)) (node (lf 120549) (lf 12940773193740) (lf 120549) (lf 120549))) (node (node (lf 10342375949) (lf 210263) (lf 10342375949) (lf 10342375949)) (node (lf 25413638797) (lf 6345027140737048) (lf 25413638797) (lf 25413638797)) (node (lf 54366919) (lf 8739493169369146) (lf 54366919) (lf 54366919)) (node (lf 65393353) (lf 6908250634084366) (lf 65393353) (lf 65393353))) (node (node (lf 13380115) (lf 26210238480) (lf 13380115) (lf 13380115)) (node (lf 46488209) (lf 45636636) (lf 46488209) (lf 46488209)) (node (lf 59087561) (lf 8952252160589908) (lf 59087561) (lf 59087561)) (node (lf 65924851) (lf 13079022697510) (lf 65924851) (lf 65924851))) (node (node (lf 41760395) (lf 26220199990) (lf 41760395) (lf 41760395)) (node (lf 50163351) (lf 15414394388510) (lf 50163351) (lf 50163351)) (node (lf 56994505) (lf 16791205101104) (lf 56994505) (lf 56994505)) (node (lf 17557085600958) (lf 8597241167111206) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 69127) (lf 220469) (lf 69127) (lf 69127)) (node (lf 119433) (lf 7259819748120592) (lf 119433) (lf 119433)) (node (lf 25684696735) (lf 25011713076) (lf 25684696735) (lf 25684696735)) (node (lf 30724709) (lf 6204150601765900) (lf 30724709) (lf 30724709))) (node (node (lf 14041896524420) (lf 220075) (lf 14041896524420) (lf 14041896524420)) (node (lf 14911036971) (lf 24199063576) (lf 14911036971) (lf 14911036971)) (node (lf 56988357) (lf 17069305270336) (lf 56988357) (lf 56988357)) (node (lf 65918635) (lf 16239310198804) (lf 65918635) (lf 65918635))) (node (node (lf 4974933053048890372) (lf 17068642594840) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8527424343074466) (lf 28476211228) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 124627) (lf 14525079255052) (lf 124627) (lf 124627)) (node (lf 33484548789) (lf 15968193531964) (lf 33484548789) (lf 33484548789))) (node (node (lf 21650814607) (lf 27431573568) (lf 21650814607) (lf 21650814607)) (node (lf 8471737907) (lf 8953894180286494) (lf 8471737907) (lf 8471737907)) (node (lf 42523) (lf 11014210853896) (lf 42523) (lf 42523)) (node (lf 209815) (lf 8175029235770410) (lf 209815) (lf 209815)))) (node (node (node (lf 3359904263) (lf 219457) (lf 3359904263) (lf 3359904263)) (node (lf 8245123388097674) (lf 8949356815739920) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 21998972991536) (lf 12806267106358) (lf 21998972991536) (lf 21998972991536)) (node (lf 64342693) (lf 8175025209238540) (lf 64342693) (lf 64342693))) (node (node (lf 27829026447) (lf 203117) (lf 27829026447) (lf 27829026447)) (node (lf 5444222897855681550) (lf 27688737816) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 11688645605230604) (lf 17488066179136) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 17074789935) (lf 6274932737073172) (lf 17074789935) (lf 17074789935))) (node (node (lf 14429703) (lf 99868) (lf 14429703) (lf 14429703)) (node (lf 49638067) (lf 66649116) (lf 49638067) (lf 49638067)) (node (lf 45639) (lf 28366684210) (lf 45639) (lf 45639)) (node (lf 64874167) (lf 6274934884556836) (lf 64874167) (lf 64874167))) (node (node (lf 21650550928) (lf 17069861826636) (lf 21650550928) (lf 21650550928)) (node (lf 6697975103968410) (lf 8949635451745324) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128667) (lf 6204150064894984) (lf 128667) (lf 128667)) (node (lf 205077) (lf 6909079831214128) (lf 205077) (lf 205077))))) (node (node (node (node (lf 83591) (lf 198949) (lf 8600953629495346) (lf 83591)) (node (lf 45435525) (lf 66668158) (lf 45435525) (lf 45435525)) (node (lf 49640620) (lf 7893829671742510) (lf 49640620) (lf 49640620)) (node (lf 114335) (lf 6272595201104908) (lf 114335) (lf 114335))) (node (node (lf 44898955) (lf 210255) (lf 44898955) (lf 44898955)) (node (lf 8199096845) (lf 34129116176) (lf 8199096845) (lf 8199096845)) (node (lf 30791797381) (lf 8740317266225206) (lf 30791797381) (lf 30791797381)) (node (lf 24753131276360) (lf 12940773718030) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 21647138441) (lf 210303) (lf 21647138441) (lf 21647138441)) (node (lf 6589012497) (lf 14591636559900) (lf 6589012497) (lf 6589012497)) (node (lf 27836386959) (lf 33339535436) (lf 27836386959) (lf 27836386959)) (node (lf 62771889) (lf 8601224480872468) (lf 62771889) (lf 62771889))) (node (node (lf 40184457) (lf 13424771230766) (lf 40184457) (lf 40184457)) (node (lf 8470160935) (lf 7471615056047134) (lf 8470160935) (lf 8470160935)) (node (lf 111193) (lf 14525087119402) (lf 111193) (lf 111193)) (node (lf 65922747) (lf 8387371615160356) (lf 65922747) (lf 65922747)))) (node (node (node (lf 18098693) (lf 219439) (lf 18098693) (lf 18098693)) (node (lf 85669) (lf 15412515321872) (lf 85669) (lf 85669)) (node (lf 8471207455) (lf 27694505006) (lf 8471207455) (lf 8471207455)) (node (lf 120551) (lf 6203738284902412) (lf 120551) (lf 120551))) (node (node (lf 4830534739116168196) (lf 218455) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 31855037069) (lf 6345164579691544) (lf 31855037069) (lf 31855037069)) (node (lf 8106588688450694) (lf 8739905486232634) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120427) (lf 8175712672446478) (lf 120427) (lf 120427))) (node (node (lf 47000211) (lf 42803216) (lf 47000211) (lf 47000211)) (node (lf 91699) (lf 47212572) (lf 91699) (lf 91699)) (node (lf 59087505) (lf 8953903038656608) (lf 59087505) (lf 59087505)) (node (lf 125557) (lf 13079559568426) (lf 125557) (lf 125557))) (node (node (lf 8194894349) (lf 15417633194038) (lf 8194894349) (lf 8194894349)) (node (lf 93877) (lf 8739489411272734) (lf 93877) (lf 93877)) (node (lf 59093657) (lf 16246165788732) (lf 59093657) (lf 59093657)) (node (lf 33354337) (lf 8316453383075878) (lf 33354337) (lf 33354337)))) (node (node (node (lf 10235399) (lf 219447) (lf 10235399) (lf 10235399)) (node (lf 7931188747) (lf 6556269740055568) (lf 7931188747) (lf 7931188747)) (node (lf 34275684015) (lf 14592710311988) (lf 34275684015) (lf 34275684015)) (node (lf 28625445) (lf 8174475453420556) (lf 28625445) (lf 28625445))) (node (node (lf 6316368399) (lf 202083) (lf 6316368399) (lf 6316368399)) (node (lf 8468585999) (lf 25004373016) (lf 8468585999) (lf 8468585999)) (node (lf 20748875) (lf 17069842143296) (lf 20748875) (lf 20748875)) (node (lf 25028547102796) (lf 6203739358644244) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 28635902613) (lf 26213891100) (lf 28635902613) (lf 28635902613)) (node (lf 8201201189) (lf 14045636759580) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214411523140) (lf 16236615345676) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17075377121460) (lf 13494560786494) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 25677872783) (lf 32803) (lf 25677872783) (lf 25677872783)) (node (lf 5660817894048293914) (lf 6556685815015468) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 6237280849675981850) (lf 6273006981097480) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 201993) (lf 8316453919946794) (lf 201993) (lf 201993)))) (node (node (node (lf 9293624183622660) (lf 200005) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 6588487205) (lf 14038120562704) (lf 6588487205) (lf 6588487205)) (node (lf 101059) (lf 8738530559816758) (lf 101059) (lf 101059)) (node (lf 27577927) (lf 8316449893414924) (lf 27577927) (lf 27577927))) (node (node (lf 7259959083474570) (lf 205711) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25681548967) (lf 30104666136) (lf 25681548967) (lf 25681548967)) (node (lf 53840525) (lf 27701320776) (lf 53840525) (lf 53840525)) (node (lf 12886153763527726) (lf 8174888844025876) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 48050839) (lf 21918941214) (lf 48050839) (lf 48050839)) (node (lf 25414690453) (lf 8737565265909790) (lf 25414690453) (lf 25414690453)) (node (lf 48711) (lf 28369829950) (lf 48711) (lf 48711)) (node (lf 8953906156129462) (lf 8174890991509540) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15414813339792) (lf 17482178690124) (lf 15414813339792) (lf 15414813339792)) (node (lf 8809037429298330) (lf 26888671276) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475661) (lf 6626774849970184) (lf 25475661) (lf 25475661)) (node (lf 214297) (lf 8597929704060976) (lf 214297) (lf 214297))))) (node (node (node (node (lf 99979) (lf 208165) (lf 8316593774820412) (lf 99979)) (node (lf 30783396517) (lf 6414020422152208) (lf 30783396517) (lf 30783396517)) (node (lf 8740697647) (lf 12805193364526) (lf 8740697647) (lf 8740697647)) (node (lf 59095713) (lf 11015017211916) (lf 59095713) (lf 59095713))) (node (node (lf 44906123) (lf 218447) (lf 44906123) (lf 44906123)) (node (lf 25413638827) (lf 17475181230104) (lf 25413638827) (lf 25413638827)) (node (lf 8036632260609156) (lf 30112530486) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198025) (lf 6274107298039822) (lf 61198025) (lf 61198025))) (node (node (lf 42279567) (lf 33337176099) (lf 42279567) (lf 42279567)) (node (lf 20897309677584) (lf 12392873352220) (lf 20897309677584) (lf 20897309677584)) (node (lf 59088589) (lf 8951426721556558) (lf 59088589) (lf 59088589)) (node (lf 121521) (lf 12254120535076) (lf 121521) (lf 121521))) (node (node (lf 7610840062175368) (lf 45696558) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10915272581735462) (lf 12803045880862) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 23374361) (lf 16246161070122) (lf 23374361) (lf 23374361)) (node (lf 33355375) (lf 6274522836128806) (lf 33355375) (lf 33355375)))) (node (node (node (lf 51712645) (lf 207153) (lf 51712645) (lf 51712645)) (node (lf 119463) (lf 6132957760207888) (lf 119463) (lf 119463)) (node (lf 17062194735) (lf 8951422426589230) (lf 17062194735) (lf 17062194735)) (node (lf 124651) (lf 8314800625960972) (lf 124651) (lf 124651))) (node (node (lf 27560057483) (lf 215387) (lf 27560057483) (lf 27560057483)) (node (lf 8315629705185420) (lf 8737701899557912) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14112034313) (lf 30113579066) (lf 14112034313) (lf 14112034313)) (node (lf 29152811) (lf 11428946791444) (lf 29152811) (lf 29152811))) (node (node (lf 3898878483) (lf 13421544225816) (lf 3898878483) (lf 3898878483)) (node (lf 5516420955310408722) (lf 47737884) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 103057) (lf 14521856968712) (lf 103057) (lf 103057)) (node (lf 16271059509) (lf 13080364874800) (lf 16271059509) (lf 16271059509))) (node (node (lf 9998691925767180) (lf 25007259706) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 127671) (lf 7895476791712798) (lf 127671) (lf 127671)) (node (lf 8741146621743256) (lf 16383604743228) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 51572699232) (lf 6274935689863210) (lf 51572699232) (lf 51572699232)))) (node (node (node (lf 43848327) (lf 219451) (lf 43848327) (lf 43848327)) (node (lf 5372024290913567754) (lf 8948807059921936) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17480431529134) (lf 8739767241971764) (lf 17480431529134) (lf 17480431529134)) (node (lf 62247653) (lf 6274931663331340) (lf 62247653) (lf 62247653))) (node (node (lf 21378702987) (lf 199017) (lf 21378702987) (lf 21378702987)) (node (lf 6319525391) (lf 14588952215576) (lf 6319525391) (lf 6319525391)) (node (lf 53843595) (lf 15420836846656) (lf 53843595) (lf 53843595)) (node (lf 62245581) (lf 8314801699702804) (lf 62245581) (lf 62245581))) (node (node (lf 14592728181394) (lf 51150876) (lf 14592728181394) (lf 14592728181394)) (node (lf 15717393957) (lf 53516316) (lf 15717393957) (lf 15717393957)) (node (lf 29718055573) (lf 29972572180) (lf 29718055573) (lf 29718055573)) (node (lf 33354359) (lf 6626091413294116) (lf 33354359) (lf 33354359))) (node (node (lf 7824008820896918) (lf 34142485568) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25685227179) (lf 7471479496140844) (lf 25685227179) (lf 25685227179)) (node (lf 113307) (lf 12116138418184) (lf 113307) (lf 113307)) (node (lf 199949) (lf 8600952555753514) (lf 199949) (lf 199949)))) (node (node (node (lf 20573393541) (lf 209221) (lf 20573393541) (lf 20573393541)) (node (lf 8199099941) (lf 37781520) (lf 8199099941) (lf 8199099941)) (node (lf 11428729413) (lf 14180660314166) (lf 11428729413) (lf 11428729413)) (node (lf 62771943) (lf 8316999649232908) (lf 62771943) (lf 62771943))) (node (node (lf 2285640201) (lf 205173) (lf 2285640201) (lf 2285640201)) (node (lf 32128196267) (lf 11840967949340) (lf 32128196267) (lf 32128196267)) (node (lf 31863442061) (lf 8951425916250184) (lf 31863442061) (lf 31863442061)) (node (lf 62770863) (lf 6697282644239380) (lf 62770863) (lf 62770863))) (node (node (lf 6414433838244998) (lf 15419376713758) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 49638053) (lf 6556271619103774) (lf 49638053) (lf 49638053)) (node (lf 111315) (lf 15348108648484) (lf 111315) (lf 111315)) (node (lf 33485089513) (lf 6626916047021092) (lf 33485089513) (lf 33485089513))) (node (node (lf 22051) (lf 55674452) (lf 22051) (lf 22051)) (node (lf 8740173357) (lf 8740315924047916) (lf 8740173357) (lf 8740173357)) (node (lf 24418845) (lf 8597237140579336) (lf 24418845) (lf 24418845)) (node (lf 211229) (lf 8389847126954032) (lf 211229) (lf 211229)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89b8fcd44bd23244b4317103a1f10c1c3162b983058a7cc220f4a29d8c4cf0e897a1c58bdcc2a8bd630f2ea8b8a0de630b89b90d530dcbf230489ae8c08fca3f4923247d912e4658a122b78c358c1ca8a2ce829639f8bfa2ad491b2a589198c0c15e084619f2a5a19d8bfc94a26462fb21288dd8bdce063d862f33b48d3a3c362ef2ca8f0e357896d8bacc2a3b38f5d8b9c1ce0fc62932cfa29141ad1f641a62e30a383798b7c1fe0df60bf88e830d3fbcbfe0578fee82f83758b6c2b20a980498b5cc2e0be83620f262d30d488060a283798b3c15e0dd49b726d8be18b2c2a201262c72668b298b0c2962fe8e7e87262bf2ee8bbe1f961ef30ba1ed8aecc228a762b728a81ed8acc7428abc7ae8aad0a642dd22a42d62a72a288fe2ab62a301d8191428d232428629f2db8c45384ce128a6515f48c915e2be629b3b68ee232450e343990e148dd23644ed1f644e629703983118a4c28e0c3628f3b0a0858a2c672827628730b88a682362832a78be189fc0e60c2627b2d08c35859ca96859502b439902989dd01e1d090ab48590a989cd19289bd2163fb626b3b48eca32462070578b52039894a69e83122be8fe648c915d880cc120d58c3646292320b4886e88050178819015899cf263c88c91898c0820ad8036066625f2a78f2239a625b3048c35895c5ca7fa625330a8f2a2298f692b4ca963028ad12b2ca962b4491b2468ac9799de8a79985c2795624f2a58ac9466d19e466624b0b48b3e0c3624709b8699890c352200837988fc37a88ed0023fa62370d182d286c838d88ce0a20c3622f0b4a1e588acc2a22d8e063d961c7353a1c5889ce123868c91888ce8e3a68c91887c28e872ca8a872621b3308eb1885c672409a09e46790bd884c672803620f37ca20b37e8c91881d2324626203405838d0d7c35e06f83b9874cb3e2a2a1d187fd19a87ed19e43761f72a28b3e0b482920c38fe63fa923248a9016452838e2e38ab587ccd8e137522f48c922d87bc8960bea08d87ac4661da6193226a191879cc1e21083560e361e305780e66e361df452910b48a9109876c6721eb514f485914d875c70620c61d32ad830e873d14a48a8fe9872cab645392164018379871cece30a8d3a3248f2637c8f59870ca963a58d9232461bf4679025400d22a40061bb405923243361b70d1a09286cc37a86bd01648c8ffd86ac2e682361a72d28c35868c35e0ef441f01c841d867cc0a2468acd866cb560c461973478d1a2ca61933caa18f3b98f5d862cc9e3bd8d29861c6ea3968046324618332b8db53fdd19e3fd617f04b818985ec8d618e60cf3fe902d47accda83342270898189412d04a3d1920a47a8de185dcd8e04b855a138611f8479031067c13e2f84197065801606760fb3458d9a83e846983bc41283b61733368ea985bcd7e172812212e60ef09b86fa83b616b04885be12e61673008ad1858cc5236d615f23989ca245615b13a8831855c01207846eb10486ea39686a143ed18643e6153410902d853cc6231f8dcd852c26e02082b5851c8e62aa8911850c59a04883f613b84b184fcb5e2ca613b36e8c91833cac63ad5207024a0cd3e7cf9e481613741e91c748291c53efd2263ef61334188f8a6fc4f833e0800d84bc5b218e612b0c08795849ccea34a52033678be1477d20a47746478418645250c8ee27f8941421c8e632c8aaa2454ffb48890853e9c3123e5cfa63fe429f3a1829e3e59201848c8ee25051ff0348b2943dc8e62458e8643d91ee47f611f4899075479cf9e47950434889041846c11e2729c1a12f611727191d636d4f8b3e2904946ecc563e791b9844c8f20328a36344896d843cd863628be1842c63a841d0424889071840c8da18e60ff04784f612c508f411905f489905d3e3cf8e4234fe323b8096338893924fc8ee0258ce224f4f973e58fe1416d22241660fb00984dd83dcfc283cd20a43c60ef39686a583ad1de40dd20a40d51af3e291ae3155c1b36d905a48891d56fcc3fe02a85be1135beb3f281f348c901507bc1ee00981f16f9c0a633c844d6f7dbde6f99bf21719bf56f9c59e1659c196f7dbde6fa85b26f960e704d8d8e13960e347d91116f5cc222a58b5a2ca5bb73088b6a3115bab6ea9bb61ae9bd56eac6c21af9ba9837c12e1508189836cd9e1374f333cc8f2e32460d782683ca834c35e01260cf23b8ac63368941365c58e06ba0cd364cd963648be1833d54206d9555832d18e34dd22a4524d3334d8c4a34c41470d78145831cbfa2ac8376830d14e82fd21640160bb2fc837630da0b7400922a463513f26b89d13e8cfa244f464f130864e18760b33ca8f6182bcf2a39986a582acd9a13960a70c4a0a340592323f9609f0d488061eb47e33688be11f7c7e22f787dd826c2f20d683c9825c60e11a6093307834681f608f0d883bd822c83a821c6721d0410f2c78b0a04389a9820c6721fe86d581fc84e81d607b042833d81dc2da0e3607304a81322f8606f09b86a181ac3f61076067020818d) (ReplayFast.packedGroup 6 0x3838c91932ccd224e64c73b08ef992dcf5a3d78dd220da4b628660770d1a075930c3460e364bf25b8b2992ec1b28f864b7450902a0e464b33ff81f244ba45f917838992bd10626264ab07c8391929cc723aa64a33368931927ce563aa649b0498189925cf2a3da40f703d82ea0cf64930d18379923c9ae432648b0228935921c94a88d64830f2a47f07581da01250e703190e591ed01689664773b38f5991cc69239a4d5b3568c9191bcce2848519744e9195919e4662ad646b8cfa46734da463463a259917caf2284645b23e89a9915c8660d5a395914cba60e260ff2d6a0fd913cb1e28e644b22c83bd911c8fa2746443022893990fc2d206c830a90ee26e8fb643723ea43309e8acd8fae3ea263642f2f58a0190acb5e3a5891e893507f3b988b23da4f933e4907d909c9da908d126402641f02d8111906c8a69036417044a41300a82b5903cf2a3d7640b3d78f5a20d8dd20e58a16901d13a40864032e989d18ffc08206246873b7868639a63fb0d883c98fdc07a04463f300d82b58fbd01e44d92398facaf20c44a333648a3227063e70b583118f8c94a28463df45d91c18f6c07e24d63d70b483460e263d348d8a0d273c8fe8cf89ce44991518decbf623fa37a8cf63cf0bc80498f2c9867a74bdb2f68a398f1c3ba0d888bd3adccda24e4eaf3ad8c623ab63c381aa11e19263bf26b8a118eecba628463b7329a0698ecc2f209d61df877898d8ebd15e45163ab34584698e9d03681a63a30688a118e7c8aa8c861c32ff828e870517b3e491798e2ccc624e6323115862189ec096338844188dc9ae283621f2fca391880e24e87dc09224e61c323fa33e4568f968a461870b5a29185acbfa8e49192857e26e8a4611b36a8e4583fcc0231160fb89b91928e460d701e807e2b360c70308b2982ed12e44660973a2a1c148ecc168e2523332aa11948acbfa8c85227307a235488cbfa88750f732c90f5485cc2e83552132a2a0c5482cc1282e51f72d2a20147ccc1e87d51ef104a185476cc1289e441f32e841d474c3fa85a51b732aa15d46cc40e83e519f0ffa0fd0e4cc1e0e450e7102a09519fc40219f4677100867519ec40219e444f0fe844d112c3fa11244bb0ff84b912cc3fe12c44bf0ff84bd12dc3fe12d490f239890d244c8e624449172398915109c3f61094a133058a112adca8a2ad4aaf2a28aad0e6cc1e0e6438b30783890e5cc1e0e54f4b3068f49287cc162874a1b3058a19283cc162834a173058a15108c3f6108441b0fd8419430d0e6430509f439909d440d19e4404fd74678fd5403d19e4034f874828f853ebd20a3eb5177489917543bd22643b5033489903146ad226476512747d91253f4d1f63f45163485916145bd2164845097485909545ad22a45a511f48a911d432d23245b50b348c90b1256d0ca25651a743291f1461d0ca47450ff43290fd3edd1863ed518347b9239431d1ee4314fdf47b8fdd45fd22245f4f834888f81315d1b2315517f4698c5545ed1b6315517746a8c552ebd1822eb517345f8bad45bd1762eb516b45e8bad2bed16a2be516745c8af9458d1662be510345b8af93e6d1622be495b4408959003cf9a0034f873e1800d8e6ccf2114c3fa11463970b6838f307838d8e4cb4a896491b2d78c0a246638f0b983bd81fcc1e81f61a330ba1a1891c412891508701b908585bc3fe85b60e7103a0e5836c40e83660b330aa0b182bc41282b60ab103a0a9110c406110493323b893139aca9e39a42772a8827511ac40a11a44d710384d5311cc223114acf2a58acd2b5ca962b549c323d89c124dc8ee24d493b23b893925bc8f225b44e710384e5136c40e13644e310384e1137c40e1374a3b3098a393dacc2a3da4f5b30a8f593d8cc2a3d846a710486a51a8c4121a8469b10486991a7c4121a7606f104a06d0f1cc2e0f143bb30b83b9823cc2e82343bf30b83bd0f0cc2e0f04f5f30a8f5d3d9cc2a3d962d7225a2d5897ceda8976177103a175826cc2e82643cb30b83c98e2c38a2e98a118e1c02a0b061a72d28c120c4a2728694d5f3578f0d8e0c2d61d2637f42d9019477cece88a435f30b835d43ccdb647790f1444d11247d8ff20c1514b452922a3fa830544ad19e44a510b252913e263910a447637b87789898ddc2e68a1637388f8305134c4d2373636f065815e717636b0f4a1ed86acc220f4a1a98d9ca6e0f7636330782d20e3635f2fe828e890510f485910d2acca8a0a3a2428308ab18d6e2720c161fb237a30a0c45027409a1fa237635787f88dd8cae32a237501343990118d4cbfa0a3830688ea2418d3d0ce23762f722da2f5422d20a422634b401a26e0c163473c6886a8a2618f30b88b2863634344b91058cfca8a2ac633b057837d8cdcc22311a3332a083dd8cbcbfa874c28e874632b40090d18c9d12e3f262cf2ffa2cd872cbfa87263230a5a1c98c7c2960de4f9300391863e4631b0b4830d81dcc1e220a075864cc2a8646317307887a81d515746791553f6d0e63f661f3)) (q (ReplayFast.packedGroup 6 0x1da676735d84b99d8d10e8bf675f62398863db98891f9c6e21f9595722199559d6d84e06c94b19d5cd7236d675308086499d3e1529c7674b2d099959d1c85e21488465c8486b220886a5cf674308f83e91cfc5f21cf673f029a7119cec86665567373de9a71850d05a850673340f91e636c672f1d688c5860cd72860672b35f84b99c9ce3626a672333a8d2d9c7c0aa175a71160ad6fa21798299c5cc2a9c5a71e9c8984a21599559c8e71e9c5885e221983d9c7e71630a8c2e5d296fe9c6c85a5cf671730a8c2e9c5a71a21c88465c0671b30aa71630b970e20f97699c5c876210985721b98559c4ccf6113670f04da0a993fcb3293f670b34ba70746190559c0c0b6079473f3098c2e04d80c607d473b1cf8af61ce66ff04d85f213766fb015a0699bde0ea36d66ef33aa6ed9bcc11e9b866ef329a5fe9bac06281a66e72698fe19b8cd7e167863e41784b9841c0aa841616318084dd841ccf2169863e841844d312cc4a85853d34f593d201266df077a2d51d9cb263d68f5e345860a1d984699b6ce5a1a8666f01d821e99b66d72ada0c28b366d332f8cce3c366cf031a655405cade2bca25a405838d03fcb6603f82aa0cf66cb7309ee214d9fe59b1c4da139812e16266c3152808606666bf7be852e7356157855818d9aee6ba7ea9f1613b9fe19aee6ba13c85167b466bb7bb84fe7e266b7366a5159ace6b27c59cea1469fe19ace6b2732851671e66b314b85227bb66af3808a859a7e6ae9a79ca61419c719a7c5129a766af73b9f1a1409fad9aae6aa142852e7b566ab72c84fe71f646700b80328a65ff37fca4667c985267c36467145851e80f5ff37b99ff214c9fd94c7cb3291953174c793150b2cb320b266a720192299a8c15e086531f4c786724c8509f39f909d9a7c5367b2652f94b90199a6cfea4008371918d002918509f8c18296456909e1b6669736684d99a4c2d6973cb4a973668f00d82c59a2e07298381899a1cb3a8b050e702082c50e0cd1643943730dc8b8e0e06683285a67f2e1a25999ecf623d98ee289966772e5916199cc08a99bc126063666b04b818d999ca86998ca2a391665f02380962b3665b31a801e32382b63aa8ac9995c46a3b88d163da47470fe84021d1665381c818d993d02244e901e30781b22529162992cb96284430f2d5830d991cb5a300a636396a06e98e6643396a63f3338ea998ce24e98c8ac9399c69e3998e623d7663b3aa8cda2b366372b2a24e09ba63302482b598bcbba2ef87e998ac45a34866273818f663d88b0a3b88bba2b38aca336a265988c012063661f8658469867cb5e867661b16487b1985cd8a27066131699e61983c0820228acd8f4cdde25289ae8f48f49982c4aa7e06607814898681260d332f84a10f0e5e60f183c20bda0d1072e29a3d941c307081ca01240f304080f20126567021a565980c12607a4e133d78e123d865ff34ba5fb461903d97dccda32465f30d883c197bcb0e2c889a9964e5ee96486ba1ac9e4197bdd8a7a386c678f65eb405a391979c35a0bc83bd978d0fe24363b30d6a3b1977c5aa3d263c3329a3c11b5ce7e8c1829620186721b565db56a867256b65d734b80ee974cfb647363a71928cae8e99079973c28a2fca0bf82fa2d1972c07606365c726b8a15966c15e23f9c4d963e58e966a455970c4328a665bf13087dd96ecbd63d865530b5a55196dce661a863cf0bda3cd96cc15e70f658b0a38b3e0d1a5898abc672219a2ae96365af07383c596ace0639165a74438ef626261d32fe82d687465a30d1a361967cb56039a3e5963c2da963659b86f90ad965c1ba947e51e0e6659376386ae75e658f219a28d962c2da88ca39590fc94a90f51572ad86d745586d53afcec23af994595fe57e963a58a7e0852e727658f13b851a1459ca5962c4fe1409cc195fe57e7b89c6e1429ec595fe57e71a85227b2658713b851e1459fad960c4fe1419fe595fc4f613c9c7195ec2660bf65777fb9cd61429f958e1c0128e16573023a56f337844195aca62044654b0b4a2328d86547039a1a590fc0e690f4d033418d022ca6543952a5421ada545959ccd615b8441232cc2e30a88c9958c2d60c3654b7aaa54a7a4655f23fa33d956ce7e53265571f9a0da1f765530b49731953c12216684b1952c6ae79365471b29e3d950de8e1af9e4194fc55a0c5653b13087e9133c4ce324515745590998aac2d6709c67221a8ec68d1a2aa1d0505f41790756e7dc266e7820a74965373818f6594cc28a0c3652f400837d94ad00e42f42cb405a4fd0afc2ca00682bd949c01604449cf2cd89cd948c08606251bb0778a39037d1ba037800d947e406286651b0a4830d945c12e13765134288fe5943e20e3d6650b23d8be1941ccde3a96503381a0b193fcbea89664fb07c918a47664f733fa26593ccb260f264ef21e81ae0e564eb8998f59939c356938c86e0e464df335a4db0218441935cf2a1f9645306ca45228564d306c820d933c1b20e250ff43f903d385ce16) (ReplayFast.packedGroup 6 0xa6dc0e6085667f40881f244e918a99f8a112e3cf5a3d78dd220da6820e48b8e2e9a25a4658a15a6ccbee89662833248f328a069af2e3a259a6ac9ae06ca45d9a0d02207c913a462a681938c1ae93869a73748619a68c60e128699f897a20da66c80a5f8699709ea33d87ac89287a4ab70a38ab5a64c01e01082b5a47c80aa47698f9f78f5da62c95245e69870158cae108698302382c59fde7f6096697f39f91f1a44c84ea44697b4699055a5dc27a89069732b38eb62b2696f19ba275a5ac2da2138395a59c41210287699d1c85e9d169071a0a905a58c3460a2a54959cd6720a496d1a57c41210387dda56c816a476957252898d1a3cf5a1a3a20da54ccd2333a24da29e8a62b5694f450902a0e2694b88ea319a51c90645e69432eea93f3d78f5a38188b9a4ec1ba971644726ba445829c2d282983891a1ce921a1637f8df87b1a4dc0b601269330b482da56a692f05788fe484692b0158421a49d6ce5ac88fe5af6897658a89665a6923547950a23f9511922c9ee922517f45f91f9a47cbfe059837da46d86e06c94b9a22e88a0e4691718c821598bc81e98b69132159825a43c15a0df690b2528989a41c892a3e690381c89c1590c8562139641a3fc0c607868fb207a5bda1fc8fea1fa485a3de60e063642326ba42227468f3249a7c9a3bc8562139835a24ce06a2468eb204968d92ae4aa43368e72f88d9227068e32888b2985ccace85c8ac9a37c8faa2768db068861d92cc1b226ba4b20df645b251a459a35c4c215f68d34049141a32cfa243761cb2ce8e7e8726427057a4268ce662f130a62d872c3460a5881287258df22098dda1fe87ea3268cf23fa8cb2ce8bf62ab68c722484561958621a2ee8ba63468b706c89aea2d68c33b9889a92568bf3348931a2ece7e696557706c9575a2de4060e568b31faa8af36889c1a2ac63208468a723e898992ec9ae92e68a32c58f59940c8a294061672d6a165a27c27a356689b2d6a60e84f689723f9979a24cee622b8f69a23cee622ba535a22dbea08468873b98f59a20c9ae4b3582f215884e60b687f44e9151a1ec9ae44b90ca2baa235a1dcc6a3238ea9a1ccdc2337857d929cc5a929686f3198c8a3aa4eef31d8c8a3bba7f9a1acc8a32088f69ef686729281e591bc0b60784097025a46da18ce263d6685f4589171a16e1f208560e717ea0e5a15c08ea0d685304981e1a13c26e1a9638b864997d84fcb5a8598eb63564b8705084e5259c96684f49df36384e1275c9d62e189dd268c9a28e246e709b86e61a84f373958f3503ec96603e89a9a12cc5e31f8ea9a11c1b228468433b98f652c0cb022f8683f26ba409a0ecdde06da5c5a0dccd6110683304b8191a0bca5a691682b07ca491257cc26257a13da09c4c2185677b21ba779a08d91603994d99abe6ae391681f06ca4b5a06c1ae0e4681712a87b1a04e0d60cf6747213884263d52eb9d192ea5d2680f0048016078680b26b81b20e2a4079018a11866c7fa1ff97c5828c8420b4a77a828a199a01cd42354a265a00def293b9f8d9ffd8b239f99d19fec8f22a68b299fdc17a06080499fcdcd62aa9c455cedfde7fb8aaa77852eb21097394b3ca8a2fd91694b2d2ca4b380494acd2b64ac80494b9d2e64ba80499fbd30e4c480499fac89e97c608f227a08d9f9cee63b686a1960c2fa22a83c5957cbf6957573b20e88465ce62af0d5a2ad8cecbfe8ce65330b5a5318decb368de64c72d5a4c521ac85221a531f2fa931d93bc4ee96064930b6a4ed8f9cb568f9495b2fca49123ac8ea25667cf30aa7cd1d9c0ce1d966c304ba6c1912c2fa912441f0fd841d46dc06646d51b317d91b191acb322faa469356cb5a35665731c8a5711a3c68e89767e36f58a7684467df3b88eda899a20e3d8613f2a5a13d28ccbe204e8a319f6c3620ee67d726ba3e19f4d3ba3de94219f3ca9a23c8b7a3b38b299f2cb5a300a24d9f1cc0631167c323b8c8a3198b662b3a24e0ab8ea99efcf362f867bb105a69e14ca6a91f5c7d62f867b79b18579713c15e71342ef3b982ed9eccb622b367af2de8a9a23c8ed60bbc2ee2ca67ab20183520de67a7887a0b68b442cb0b2838d858c81285867a322983e59e1c6727a361630a58bfa86d5d8b76286be75e57a74fb93ce23f9401527cdd23498e45356cc022b347ab228a40d1e9c7aa2ea87a5352cd4a35652232cf9221525d4965e981ae527549706e81b25255b5704d8d9a8585b139e19b1214585326d55b136bf85266c449430228cd2250679f37f8df6324533f4cf9342324679b06d978594fc12e94f6797104840e1fb67933698c916f9c3fa6f9678f1b787f19e2e5fa34a67876dd9b521479b059e0c12e13545e708e85e607b5aa335f84b56a6ce4e19e5a939e09a9a6a885166a467839e09afe1489b059e0c51a14b9b513e7cf9e40f677f6028f76604677b0d5a3619ddd03a3ed80e99dccfb640e66f313da6f15f9c9ca5f9676f0ca83e502fc0be02d86199cee73a5da58df21d98dd9dac6de))) (q (q (ReplayFast.packedGroup 6 0x89b830a09ea792a269b95934c15ea6a8fca9346b833e090ea2456b7f3a7a9d5adec89e8fe6b7701d8112adcc02606343772fe828e0dd6b6f2ff815e44f6b6b3b3a419ad9c1f29306b6309ea2cda2ae32a0df5beba069beaa2a64b30d1815e92c6b5fa6a8ffdad6c4aa79a6b5714a9c0dad4ce8a3a5a225a06c856a066b4f073a7e93f5cfd64376b4b3318f0d33fcc5a33f8eb23c36b473958be1857e15e401667327ba671a8acca2a8a6ac30d88f2a22987e96fcccf635f85c2ab051d3410905a6fc8c524746707113a70634a6b4321782d2a2d6a4726baa462846b3f22d81de3da8bd62f78a3a2c883c9acee0fe0caa16599dd02244e901e307894a06ea67628756fb20da53690396f9acdc12a0636b33213884263b6b2f31cab15acac41210387f1ac9c2e60ee6b233b082da2198b4e06c83569938399a44c13a07a572371681fe6ef56fba44ab225c8883e5be6b2320e884a5bf42ef30a82edac7c8fe6676913210a911a40e9022f86b1b1449ec5956d526956951d9ffe7fe6766b1726680c225b692b32da929ac4c40a1038619a72e9ca61e6b0f380a475ac2cd263c36b070b5a5320a288123f98fea45790022e78b820de6b03864aa529a58f59abfe4862d091972fb919593beafe961a4ee7e06aff7b89f1a13e9ec9abee1ae8c7cbfa8c74a3728d81edabdc3ce8dd6af32de8ece0b98c2e0f4a2ba2ec8bba2ef8b2a91da1120ee45e70eb85e5abbc33a0c88b29379c5aa3796aeb0b983d29f66ae72528b564598f968a56ae301e82c5965c94a9656adf2ea8a11ab6c352202a815465d1968964bab3079136450916240a8ba9944e28e944a53186ec84a237a1baaad6ad78718f2291d60bf0a2a0bd3d0c94a2d482d23078fe63e581f244ba3629218b9e3d09165ab4cb6a3b38f0dab3d0268e5699b835a9719e4cc02835a13d9d3c29245266130bea2e70efa2e60f263c73ca882584cc802a66601b84c91d17c2cece3d95eff2a68a9e2f28bce9e45e4f1ae86c27935aef6bc9aee2ca5e079f49415770d88a6218f7a6145db39d3842174de3c62315d237489e8a9849d35748dd2216d85d67955d2374985aa74846cb76ca01aab386ca1ab9e0576cddb27709f221b09efd770c6b21b39f0976cddb276d86b67706acf8069dfa1af9e19806c6d21b186ba80666ab20097d99a7e69e9aa853a1439c69ab2ce4e19d6ac732d86d201a84219dcc05a9dc80edab0c44e00284b9aafc2faa8daabb2f783c9aadc1ba0b68395aacc3da8ae62972d4a295aabcbee8e46aab02da601452d14a95769ab44b81f20d1a9a9908cbfe859a7ca09e88fa9088371405c1ba2158392405a4050bac2ea0f381c60ee50f72aa8e4e43d6aa71d386990a6c25e0a66aa325889a9aa7ccda91046fb1bea06daa6c02a00d81e909cc69a89182720cf6a9709a83699dce7721076a932ff9a29482c3464826a8f04d84e5423cb462fca46225644b32298362903a0b22c99b560f2444b12c908e112698b253a9894d2e7ce4d26a8b04d84d5aa1caa22a582c5aa0c9ea16068132d982aaa046a7f396869da9ecca26f9890e43b9045a9dc20a6f06a738b6a165a7ce3060a5915a40483719b3c0b6044801607a66cb9b2a9f193cca3293c6657995a6ce0bd83c9a9bcd9e1386a6b073a2d598ecb66302a63a2b46a67017836e05a6a63272811a05c6a5f02a85a611366cba97a6ca145851a73b66cba979cce14ba6c9a97c53214d851e73069f3a97a9f271b853a9b269f3149a9f1a97def271f85227c66a5b865a4bda95cec61d26a5336784d9a93c6529e78e45a92c28a4894a1726b81b6285aa478c9a301a90c26a0ad6a3f2a58a9e3ac6a3b91ea491282caea2829169a8dcee63da523738c8f592eacb9e0e64af70e583922bc8af62e98baa28792363d243c70b983d20f16a333ca8f59a8bc05232689caa8ac9862436837153a835a89c69a1a7802a31c84699a9c3529a94da336884dda88c28e9524d570d588420e44d473558d4689969af6748f7669967470e583922b9a9ad9a0d12e07ca45191cd0229a0913a2b78a194bae7464ba4edf3b7a471957cb369574b873688b858bbe2f28bb66d72fea6d59a2ca969a2665b010a659870cb3e87052330ff9231913e44e3d96a1f26e8da51bdc6f6a86ce5a3ac586b06c81ae61a6a17213885660c5937213885e64d694f06ca94e2856a13864990da83cf2a91d6a0b06e8b8d50bcf7650b6a076688f766846a036768f7669d69ff8679a0999fc1b22d091da252918a99f912e48e6497228a495a7ece0691d69f73378eb1a7cc52a71c69ef0238441a7accce3ac69e72a88a9e1a8517f45f8e81a78cecea77cd623c369d306ea9d1a76d19628469d72d88ad18eed12e07c81b20e583922bca3b9a2ac1aea2a69d32158395a73c85661169cb39f9821942ca9a94269c78179fb613e9feda70c2d20c34467119861526dcc2626d645f44b81f22ea8ba2917492b24a8acda6fc1ba54669bb43b91c1914c1b29148af228664e30d5a4e1) (ReplayFast.packedGroup 6 0x589e0963c3556b23f910924dc09224d55673f588dd558c2d68a5555f0a2a5b1528c3063fc8fd208654970d18b3ea8853232d2a5314c6e1be915482742e90aa1ce482392a88dd0c8c32252888221db877a1df97e220996f24c682fa863a8423b9a192a238bde8f18f223808a820f2a7e2aa68eae0af86a61da846e1b297c5209c8225f8877e209931b4c69811209c32252888221de97e2a10a192a238dd238097aa29d885655997da5fe97ee0b48356965482320987925f888224c6cf72603482320994a20c8882286a97d25bc98120c8a0b21e194a220ca1aa9408e022a097e2213832207b949675988da38c9d59399cbfe92c48230c888261e197e220897d25bb9635209d7d25ba878a0c894a25f8931a4c88822209962658a963a20e87fa19c8e6680348275ba878a0c894a25f8931a4c888222da956a7c28ece399a6aa3d78f2220982be5bd9e0a558955e0a397bd5bdd7e2528884aafa97a9558de0a803828a19c956155ad7ca5f7881220e8672803a24655a828a78256ef60497da5f1a6aa529ce664c9c83a8845323ae298114c6d7c65f497e2214963629a97e2204883255997f60a28bfe7a5922678296f289883d6738815e5295317039a74d209d7e24c8a19a209883a803931619c931a5bb53234c993225bbe9e23a5a20d5bad80e5ba98123dc97e15bad4a20c897e21e597d255996365ba8a8252956eb0b596ea8a597b15bacfe63fa81f2400a0925bc96e65f6a6aa0d4a33a29a97f55b9cf2a0d884b29e3aac158ce23a958562f861a23a8d754a352897ba5f854a31e297c61e294a20c8877e3b3a40e39988265f89f0a38197aa5f497da212a19a88454a39df97e1526c346952432352697e2aff83221e1876e6038f7258d97e2528962e55997d2604a1862298fea5f690028d7562f52895665f88b565f4981260082d6229a0fe5f6a6aa20b83d629d8a6a0d494a65fb97f60398309528d7e23d095665f496f296298013d0e33283f489b305aae50c8ebfe5f8949a3d0883622687960c897c25f39632204883229a97f258b96ee0f48a828db94a158bd632204a1620d197feab3a0fe18c83da5284323aff949a22687965f88f423dc832258b96e55b8cb4e993562f5f888365f197d260488323b6962e5b896f2229869d0c8c3220b9a0fe5bc98025f197d285896355b9cb6e30897e220d97c65f4981220c962e5b896f2a7988a60f48b2a1a78a52acb82715b8d636204883658b96f222983d29e197d958bd636204a1620d19802ab3a0fe18c83da52955ff18caacd226ebfe5f8949a1de980e3dc95662268b5a300981222ca335226cb5620d95fe5ef980622688b25f596ea0d5962e95255ff5f895fe5f2889a22c97ae5b8abae58955ff2d5883639fa97e57f96f622597de9a9963957fc89a22c96e69a995fdaffd7e252697b987fc8de87fa4fd602e31e3ff900242890b2434873a1e9859223757bb6028f7a603549b3d0858e1e2877e1e497e2559949a9df8ece6028b4a5ee88ba5bc8f2aa8c8e02a8297f95eec77e5f482d61e297c622997da97396355edcae28ac549b55997e220d949a5f197d260496360a2abfe2d497b329d97ed526d7e2b018a6a5ed96262948a8229d97ba52697b2b04c632b03c1b6b02c94aa916c0755997e25f496362a08a5252997fa18c88360a28812237a1ba43390d25bc90b240088a68c3a28a5f6685b039a29618c81b6a166c033a2a20da32e8ca2376bff3b182d6204a532977cfe63faa26e428922e40090d6a95a30e97788ddafec0e6452562f0a4828a58b6bf70a4a4feafce2729586bef0d1a595879c6323778a15709cb52252ab053d0d7aa3d087861e4877a5f8980e5f197d23dc981294088b65f6a58e5bc4f4320da1e61e2877e5f895665f197d20b5abee6048f766028a525fe8f425bc889e5f69c2658d4f433dd980a29a97f60b58f766028a8229d94a65fb8f428a56bef5f497c65f8883622d88a23b396f25f6a456866835619c901a42d87ae3c4a93dafacece2da8d621958a6a381a4763918d869b48dcd879d56660397e23de8f72602981294088ae22d97da5f496f20b6a1e6407a26e2a08a76529a2965fb6be7028898603ba5d234c6be327b89a1af7c24a27b8195af6cb6689342270218225851c06e8516bd70098189af4c79a20b5a9b0979a99089c1260896bcf33ca70501fc07e9326bcb2c78f0daf1cf0e3b58eca1a86bc331f8eb1aefc4ea065471b1c6a56d0a7caaa01b825e39386c20a765830f5a581aeec3d687b630b8c288dda05c7fea0550ff32e8912038d0fe10740df03880ddae4eb929576bb79128bde8636583073a581aecc3f20fa82e68fe658b213a589aebcbfa0a388422009225083c0e60836bab8f38b29ae9c842409a455ae8c94a28663133b3a311ae7ceceab58f0dae6c89e86a6b97205862a237633f0a3a33dae4d146ae3d12e9216b8b3b3a40dae1cd4a3c34ab72fe8ab596ec28a8d2e34a0dc644f96ea44d9b5c28e2cfa6d50c2c15e3008b5a8ce9006)) (q (ReplayFast.packedGroup 6 0x399309496ca720b28a624e092ba4968c32008804600c89721e492825ee81120fc80e60ae938a4c2c28e6e948a313088a23ca8c2a23d8c8a2a680462f8a62e4c254033b387a94f7d3ba3dd94314d5c28a50093550e2cbf20d181b291ca6820e2530b1a887f1238cbf28b842cb0b288e24ee8f7a29d94154b9cf72506529f0f382e64a742cb0b288e29f48a7650152cf06c88214a7c8b696b526b0f3a5ad238d3ba0b293f29fe93ca4b78a8223850f7073ab25238d422238894a23b8b4e4b389ae2ff90f63568c022d6a7c209ea3368908ffe401912e89ba4862848dd2068a7ae49a9242958925549acbfe0d4880248f92a543dc35220092728ce900a44993fe23fab6d238ca6a90988e24f88a6a43d8bfe0d4880223ba33a40291263dcab6e5e98d5a09e923e9f092a948fc0e68dc48e3008803e0638352200894a30588ee238803248f93de49a942a26b8bfe057a33a92c8f1a3ff930a4b9912e432a87a0f48a122a38a926ab9aaa3768dd6044929e0698caa0379a79909ca6a0d4880236a92764f7926a26b8bfe90952773dc943143dcf7249d406f01b86ba43d51a326b894a46291a244b90e29218a1216d88dd9fec2ca78167ef19983219f3c1ba93967bb356a5729f267af22caabd9a7c1a606a8902a51622f22ca18e0beaab982fc60e07a533ba82933981fd2a603993c9500c8ee09e828ea8e94016a2c3224f4e7ba9a752ff082a6f149fe47a9305253008804600f80329fb431b5058bf24b742cb4ee93d24a9831a0b28c229eb93750c6d3f24f492520c682ca4a9927e4b3ca6a4f8527f1ca83561e6a07e4b38f1249f8ecea4f52cf2a08a7626b8356305901a40892ce4f2913a4b7a4ba2008bfe4bf951d5fdca8254752ff23b8d5a300827aaaca1b649342cb0b29415494c2ca4f493f249494164b7a0be0f4927e4bf934b2a092714bfc352200802200f92e64f88c068ae52e707e8c1627189ae2ffa33a057818e3ff9a8a432529b0579c6549fcf1a50c52534a68a8229a8a765ec927a49092924a3929620083528ce88fe0dad00a449ab6d0c6d3f20b292fe4f4927e011802200c803e308a7ae4b98ef21e688ee2a68a6a29d8a824bd92f2494836a4ab8bfe05788020d4837e401900a4259126adb88fe4be8d5a9f2a0fe300827a0ab8e6e0c6a86a82093490b2e22e4c4a22e9fe88420d58f760b297f650c42cb0b282ce0b6a7ce1e093795fde7ce0b388f22a68b7a0bb8ece210879a23ba93e4ff8bba9ec92de09e88025fd67fb4f492a588bcf7650c93d24a9a0bf0b9a7cd4f4d3f288b93d2505a22e82f92de0b38f769fea35e400918e93f67fb30b94323b3a7fa2d893fd82fd2de4fca22e4f494162d28bf282f878a4d453d30c097b22daa96a2a08a6a29d92b24f493c658b93614f4eab60b593d1aadd36a49592124d953d30d48802008804600f80325f3951e4f492c78cea23a8a552b3008804600f80324ac92ca49392c64b082d62cfa29603988fe3fca0e2a5557bb23b80220118b6230297ba893526729a926588bc3024c4a22e5ec92deaeb93fd88be22e07c918a21082d25058b4aa6c93e24b78802aeb8bf25fd93fea92827aadf93515ecc8ee008804635697b29f26a5b0d1a23e8c66a3b2d88e9e2b56a2b18c88dd942cc2e0d8a5099f0cc029f06a230569c5da70cc222daa7f9a5aced630b82fa9fe694f2f38bc22ca60eb35c8cae36ca0ea9be5873363a6fd37bc1b261c4deb37a8c5237b68cf5e79a323999a4d9e9cbf29e967379cdaa0269b67379cd99e1a16c246065613b370a139851cc9e261a1451bdccde1bd678f27b818d988c9ae4328ffe8ce5b8f0809b8d595c126988a601592d64a59388fe595634325288fe26ba9568d08a119e1d12627452130d48b5223f815e0a3921131fe5561378c7e1a8677f44ea485993e64e915517f2ada33e32c917d9d3c8b20bea2e62f7a891821c2d6821608f0b983ce82366ab3a7a16596cc2e682365a7854a6f9877cbfa2d4a1de8cf63d33b1887e8f4659799391622e7a4cd94bc2928c6516b2ff834630689aea02a4cea538aea4068f3e45a62cf0d1ab5e8b3627f2d4a27d947c94aad064f7217949592ac856525643b22ca841905c15e8d263c74579146a33636f06c894a0b4a43a8a563330b6a51d8c5e65e95b619b3b0a19aa5a630b0dea23aa706213234a88986fcbfe057834694ba07d866c2da993608b0b5a859756c02e00e81e6ac458130eb81ed603c766601d1fea9658030d192215ffc01ea64a13d268e1669f2809229a89a15fec2964c757f70d1895a86b838d1f8c7e21fc46fb39686f95fcd0a282257ef01ea4155f7e0ea10757db2fbaa395f5cbf20d1a47a8c557d396991355f3e15e8d757cb3b6869d5f1c05aa8a57c3057a8895efcd2639ba4c55eecace5ecce9e0ad57af00c80460bfa7f95eac0e625281b6085a32628656f78c2a2955bcca7237356ef21eaab50e2c38a4628ae689656eb3b39f0a93d8f5d58edf4e75585be7e056372ca962b84483c9) (ReplayFast.packedGroup 6 0xc9ab728fd455f157abdd282caee2825363016aa794a4c0724a4535f2d5a5610a7ccb20a7535b2d4a43d43fc07243f53572cfa33d4d2cb5a9e453473b9ab014cec51a9ba523314492314b2ccba4b2412313e81214cdc6c26a6533308aa6712adcb3e2ad532f2fcaa91050c142a2b4da30508da14caca5a0b2462f18c862e5f853130b2a2ed1a3cf2a1a3530b2d5a5494becc16a1e49cf2fd89cd48ccd7648c52f73baa1e94b9cc02a2652e321798dd1c5c71602382b54b2c07224552c386ba339232c8ca11a92bf03391fd49fcbf249f52bb205a90d4adc0769264edf3cb8edd4ace6ca16283214aac07604b824206252a7235a12d4a5cca601aa5fe106529332ea5e2107528f32ba069048c59a048a76524acc0a24a528b14783214a0cc5eaf0527b32ba6f949ddeb67bd85d674e5273180a70d49ad26a798859e794526b16a859279d52637969e7a16a9ea5387e2862c9a251320ce1eacf4c7722d8e1e077a44d2f6ce1e0b988b6077ab3e0f28b1e2f6431b201867221983560b6aa4a5268b8a5ed42cb0b28ef29f483191c4c1ba21583910c6c2ca0c692de0d192c23208c8a31d8c6649894164ee92a62d582d249a93761c493fe2fea1ca0a3a29292a93523fa933e400a9060de88164ca47133bc88ee1c4526b0d188ee213a58a952a89e4ff526350593f20b2831a4b792c22db83462a688f22a093ba49d927294082ee29a81b2a3b93424f8925f18c97c1495cb3a2a28c16252a3c5228c2da26b81ba2528b4eab7431b4b0831a505931249582ca3bc88ee228a1ee0f5925e1c4cb5a356a7ca1c49239497d3f229a8a764a992724b793fe4f893ca81f894a23fa1dd228ca820b2931249588a22c3926249aa7c629d802200c811200f818e4a2939e4af925e878939949ac2ca49d931222892672c9a419498cb260ea93ba9039275228d3120d8803e00c92622298f2a8a1a3fa0f581ea82c88a2180aac21fc86de20c52634ee92760b252574c48c2e0b28ef20b992c249592622dba36a3bb5263495831a0b292e64ea52574c492c20c688a686a9415490cec20b5915d1c8e24e1c88acd48ec8ee00880460ada86e2b547ab0b992690f8ebb297c438b22983621ea8b268b9431b0b28ef29f442cb0c692524ee94221df94220e2831a0b293f20f8935a29d936248e937a3b396faa8ca502a708dd24cb82ceafb92b548eca6a4d98a764d88a82495885e06ca4ba450902a4ad8af70d183910f8c38a4fc92de824902244e934a29d8a6a4f8a4ba4f2431b0c694162bd94220b293f200880462daa96a0f883d25ec82ba490923a4988b6aa5a82ca4fc802200f803229a8a7606392b2499ab6a477938a4ae81ea4cc828e06d9c21499c8ee4fb97a64d59c4d498d2aaada928148ecb6aa5a83d249097b248e927a4a58a6a29d8bfa4a4928e05788fe2cda07e442523b5ec8b6aa5a926229a9239498cb6aa5a924200880465ec82ba23b803e498936a29a8a760a3818e4d9a59a4d852632daa96a49082d63b197b2305802200f803229a8a76063811249893d688193c5498c2d63b18c162a28b3e8a48fe6457894a4f252435ec9256547924249392660b58a7687092610f8caf60f894214aed2ba05793850f8c2ca4e58b6aa5a93f20f893764a98a6a29d9bb60b5a0fe4f893ca4b2a1c24ff52cb3018c0249e923b29d92b12bdca820e2d4160c6d4224fc8c8231d831a0e28af648e8bee4b292c229fab6a4f38b424bd8e224b892f387b823e8b552e32fbab6a29f93ce2d092f631d80324de846a4be83ce89692aa4bc92e14beeb6a2fb8a7e4f38b424bd9346320803eabfa25a462912e9f581a217285d67489e5219984dd4bde08ea9a92aa4de92e28e492f34d5abf14b2cf3a4f7523b0b293864ceab6a4fb4af74c493f20b294220c6838a29f92ca3059396a838af648e939a4e793be4d7894a2d082da2208ec6a6c918a07c915e2e7a39548ec31a0e28a7e3dd93ee4f3937a2fb8b42896918a07ca0924b84af7a838a7e4bc8b4a0b48af63dd93ee4f3a9b2252918a07c912ea74923a4bd93452bdc2d22d2939a4e793be252a9b22bd918a4cd81f244b923a4bdc1a2a3152f34bc87824a252f3a838f761e092a94b2ca7e0b293f237492ca4be92f6abf92f14beca7e4c293c22d082ca4fc92fa4cecf764e752fb4fb92fa3b38f2a4ce530b4fc8dd2abf8a7e4f252cb4e1aafe4e0438b50882ca49c92ca4c28dd24fc838a4c4530b4e5aa0e4f752fb4e194024fb52cb50893deada92c30b293954abc63228543e30b9803e00c83e1496cb7226a4af706e8dde221a4722bd431b29c927250887920c6438b0e292dd0f8e5b207aa7d90c6d2a65088a6229c925a0f88c320c683f287b431b4fc97ba49683e24dd8b4a30c831a896919289b918a3058022011803e00c82d64ab92ca4b08a8a252ab6a4578ec64b852af2d2a5620a393fd0f8ca7230c93f20c697ba2988b4a896918a07c802201182ba30c83e200c81124ab82d2933a67e0d192c14abd2f24ab92fa)))) (q (q (q (ReplayFast.packedGroup 6 0xa28425f10f832108cc56a0c8406f167a729017c06e6bd848a01b9af6123806e6bd805e6a09b3a08c9a9609784ea15a9b3e326829a6cd8986a8b89ca43e91e24738c4a34b429b01b9af62a58096298893d097db3a08c806e6bd805e1bf9a822c48afe89e9b3626a89860a6803ea159b460979ac10a6db366a5841a6c98bca2ec9b3e280852a5f9425f6a0806e6bd805e1bfa27a6cd89861069b262a58aaa85197ea43a846e41099966c6862a6f942336a0806e6bd805e1bf808615984fe50884421c6a27a11b9ac23259b466cd9b1a8518cf2070e9ba34b405f01b9af608c870a1069b266cb805e6cf852601b9af608c842a0c8405f6b0805e08c9b2e01b9af62f48bce2a5856e2509b361b8870e122848e6ca87ee6d19a826ce8faa0a78aaa261a132656405f08c806e6bd84362a58aa20a682ba6cb9a966b0836e08c806e6bd8a961b8870e6ca9b460a79b3624f89a62a5806e6bd9b2e6b08bd26a5836e08c86e26ca8bce1fb870e6d1829e6cd8096271893e393825e100805e0a6841a6c985221aa84066a0820a05d8fc23ee908a19eaaca1e7872a6cc82c20709ad50b0c41a6c99a966a0820a6ac80a20468f822999249070ca9a2a883ae0f781c222e429b1069b266cb9a9614882321aa806e6bd83020b09ac2017836e1b89b2a0a68fde3f18fb24a29a82082aa6600280e90b0c06e6bd870a08ccaa22a78bce2f482c208c87ed0b0db2e1069b262a78aa21a99b2a0b09b32233879e1098ea66a0806e6bd848e6ce8faa13f9949109caa201b9af62a5a9826a59b2e2a78aa21a99b2a0b09b321e79ac20db86b259942c30b0872a1ad875a6c69a961069b2601b9af6123848a6ce9a82082805210946b73a99a8201b9af69599b3e1ca848e1d69b3a6c68c9a13f80a633ca70a8e642c32a78aa21a99b2a6cb806e6bd8a9627a9a9602193621ac86b66b082c26d1536327a9a963a9806e6bd848e6a0806e6bd9b3a13f98ba3eaca962c48afe26a89ee0254ea701b848a6bd49eb01b9af627a848a6a049eb01b9af627a846e6c64e2f2a58aa2a6049eb014841a6c9820a05289e90b0c2c21e4a50527ac41a01b9af62a589ea38b8096aa0a27938bdb3a33c841a6c980a66cd898603b8faa6b5904250649eb01b848e6bd4427029806e6bd8a968e690523ed80ee25c898624f9b35106c06e1219af508cc6a21d387e901bc06e3a99ac101bc9ea12589ea01b9ab201a8e2e6ce9b26106902e410823211e9b1908cccf2a97406f1099b4601a8e2e6ce89ea01b841608c9ad60cd93c6106903e461936201d9406907840a25c92366c653c712589e908cc232087936315d803e15f442701b84ea01a8e2e6ce8ca61b4842640f91864d89b1a38b9b3a33ca1894d8c47a27a523732993c53a9c9ea01e93f138bc49e27a4253094824215f49eb27a9b263909b3a27a9b2638b8e326d04e2f6a08056329841a40f918633a8e2d27ada821898ea627a93d53a9c62601b841648d857e4d88e263a952376a092364f5db3a38a8ea76ce9a823a99b4148dc056106903a3ed95666ac903e4618ca648d53c733c8d2d4d8c06e13a84166a5857e389a6ee6d049eb01b841613f89ea15f523734b8cf233a9b1a4d99b413a9c056106902e4108e3a11f9b1938ec5aa9cf49eb2a589722619b3627aa8bd38bca9e2a58d2e34aa18a2618ef26d19b363368ea5106c06e13aa06a1068cb632986aa6d197a66ce44ff2a596f9108ca962a88702ab8406f5ed842201b84fe39b8afe2c5855e3c3a2f238e8d4e38b9efe4ec942e503455f4f593c513fc4222f38b1648d4257261936101bc4222bf8bb2311825613f9b2e0c897b638f9b3e14d9a96065883215789c61b787026cd9b2a01b9ac113fc3221088e3e13f57b75ed8e3e108403f1c1803d5eddb460c884fe8759b2d5e9ca9e2a5a2194a2c3366b544236c997b61089b461c1803e4a29b3d108db260c8851a1479a966cf84221aa86d25089ac1108d7a632d97b6108902e3fe88321b787026ca9ac2af493355eddb2e1458321506ea5e113941a6ac57a72a580720189b362509a955bec972261a48a6cd5567028820603b542b15f8321508c082aa1541b0eb858e22e53f34fc9ad5501c0762a68aa2049a9354fcca962a883260ae44ff14c84fe6cf4b032bf8b014fbc4f273b45134fb8512727850e730451314e85127e053ef7339f8e1429fe54f8d3e2146852a13d9ed54f8d3e271f84ee72c53e313e851e71a53d33ab93d2a7185221499d0d4f4e55a18da7fd078c4ea95c871e4f4403f333aa3d00cc03200f81e14f5cef29cd93c23db99d5179c3ae08e85e629483e94f3cb368a953cb09ea55d1d8c75e1d8a94d4f1d3c26764a2f3098b1228b8be14f0e7364efcf763dc9a694ead8d63dc98d94e7d9a223f99d14e6d566a45528f3dc96dd1f6c41e4a3a0491f5c7da1f5538b73c9f1e14da0594e1e7f273153831e2877e1a7537b0d8a4d54dae91a06ba9bd24cc932928ab49244c9862445367049822a28a80c682f4aef) (ReplayFast.packedGroup 6 0x3b98bca11b8769386c57695f83212f2c77e3c88f2aa138bca3de9e0a0a295f12f2cf7a2f24c83335a0d131dc77a17a4bcb660883e62247a32d09a091e7c57a93b83211c6c5ea22c8bde0be83ca2f48f2a1c2882a2f28e1a1e8871a22c82fa320471b2f78f2a20a870a2f485ea2f28e1a1e888b20be871a1dea2e51c6c5ea22c8ee61d48f2a2f78c760b282fa0f281d61c6a9661df879e3a99272a104ea782b801a3ca8f22a13882a2ee86168898dca0c8818a3a9a57e2d6a3162b24dcb10c857615e8dca0634ea713a818a95f8cd64f485111e8c8b22f782fa0f28f263caaa8e61198860f587a282b8a52aa647a33b9876a11d8ea61e888d67e04ea72359fc5386cbca17a88b22f782fa0f28ee62f4893e3ca870a20a8f223c9858e20faa8e65f83d20f595ae539828a18c8e1a1da84767789f820af85c69f89fe9386e84e77585ba1d49dc92f2c5ea22c8bde0be83ca3b9a9662f4893e3ca870a20a8f223c98bba385877a2f2a0aea138046782828a0a595ee57a83d62d69bd62b38acaaa6896a97d4bcb3ca882a1c28bd217a8e162f2877a3c988b22f782fa0f2aa8e3b9876a0318e1a0f5847611b9fda18a8a520c8a60215d4e1b20a9fa265f83f212a822208e832211b8575385c5ea22c870d320cee61da860ea104bcb17a88b20be8ee62f4893e3ca870a20a8f2262183d20f5958252e828a782a84e1da847a70080e61cbca7661745eb2f4893e3ca870a20a8f223c4869e17a88363d588b6320872e2f29846621a28a0f490ba560a26e42aa5322b8a0852f2cbca65f83d20f595ae53982d60a2863223790d2435900289b83728a5815e6588a5e65a472f3ca870a24f8bd217a88363d588b63208f221a7882a2fc872e0f38e162f295ae83e9321385d8469a495811cbc93e2fc8c323ca870a2f485ea20d8f5622d8c820eb8f221a7882a3c483f21cb984652e835219ca28a75890be0cd900e8b79bf91cbcf2a1cb94e62f2c6722f2a0151cbcf7a3ca8f1218c88de43390b28a2872d320cf2a63c983632095aa0f483ce64f94da18c8bf20d488de43490de400919a8ce91da6478a626454c833ca98f20d4828a320993e0f594da18c88de43490d6400a26e8ce83066478a5ea084c833caa7a663c45eb3ca8f221a78bd224f870a20a8f2617a93264dc937638695aa1e58d4a320a7a664f4c833b393764dc83523c883d6ab494da7c28e6e48899323a5ab523208e1660d9bd6649883e06d83a67594e1b0f48f2a3c8869e4c9993e3ca8f221a793263de879265045eb3ca8bd217a83d265f8f7a1cbc79266045eb3ca893e1c295ae0a2872e3ca93924e58f221a78f262f787963b38d4a17a82760af8b62a538f66320cb623b38bde2ee8c2a344962517ac7963b38f2a63c93924e5882a3c98bba17a98462129e0a0af8b6298c8e96a53a26634481c917acf263c88d4a3b38bde0f28c828b9a47e2da8f66a53838288985ea386ab1610e84a11cbc93e3ca95ae0a298f23c8869e1c2882a1e58ea60af997a7829dfa874872e39b9dca11b86c93a9c2f22c98b0e2eea6323ca93924e58f223a5a20e3d94bd324f8f2a1c2882a3c88f262f78bba9128bd24e593923a983be9798b0e2c882e656b828a76387960af82b6352a0d60249e9e6f09e9a26a89866584ea73c98f2a3d588b66118d2f7a98ea674b85b61758d2d3a9ea8e79a85c21678d2f796847679e4bd33ca8f222f7a44a1a7893e1c2882a3c98bd27a3867234b83ba0ef8f5622d9ea660daa8e79a84aa16783221989e7934bc2ce0b9a5ce56a4bd33ca8f222f7a44a1a7870a20a8bba7a3867264f9bb68ae879527ac5d61709d62aa39f9924fcf2a1c2882a3c8968e24f869e59f883a19ca00e3d5a01627a962222d965e7a38bcb20e867280383ae75885b617288de1e98a9b42c90cd27acf2a5a3867220e870a3c483561eb89a74c690bd24fcf2a1c2882a2eea88e59789ea5b68a9a24f9bb61e083de08f8a5626996c524fcf2a5a3883e1c2893e3d59e961e083e524fcf123ca968e20f96220d5870a24f81a20e4901a42d87b21e083e67a9859e208493f5888f2a1c2968e20f893e3d5878254e83e69de9d2e7a981f216da34d24fcf2a5a3883e2f79e9624f83ea29696c52a6cf2a5a3a88e597870a20f88b220a8f262f782fa0f2aa8e7e884aa0c8a44a27a96da3b992d64b78f22a108a9a883878237083f2091823a1604a9b0f4a7e254e82be5b3829278249eb3ca968ea23965e20f870a20a8bde2ee8f7a5b58a7629496b25b189a627a88b291283d22a0953a51da6ce0399c0127ad62207baab254e8f42a5f96cd269cf2a5a3883e2f78f1224f88b23d596220d581ba75d875a753a4e6170a37d24fdd6606e96220be83c9233c5c21ec479f17aa8411c6c2fa07383c91c3cee694d470b1fea8e91b8c89e92046b70eba74115fc5f2aa2456b16d863d155c5560c844ff153832110dcd729cc44271518321106c02682a436f080a1050b0cd1618284690aee13a15f429f4698de10a6cbce)) (q (ReplayFast.packedGroup 6 0x201a29e8ae976624987820ca893f23399d20a58d2d249d9521a7990e19c8866803404702b8f2a654893e01180ae675470f2529a050c3cbde2f3895e58d40470c08f4e22b80ae3c88bba30a8a7a2d680462f2870e316a9523aa8a220c38a3e2498a01288ca56671430f0a28f4e66c8bfe8b4900689b99c62918a22a5382ce0c3952689f9a093aacbba29e8b5a0c080463c88bca1c3a9523168f4e37488ae02b8f1230a8a063aa91ea43a99b2280cb5a2f58bce2ee8a5e280a60e0ad802a099a4bd43ac3522ff92fa3ffa2d13aacc5a2f38bba98ca24e00a8266247a4bd1c3cbba996923a3d38f223aaa26698c8d12099a94d011ca7a0c08bba3d58b5a1c38e9601180ae3c893b28834a7b02b90ea29e91ca0f599d266897660b48a6e87099b1472cbba0c082be22b88060a280ae3ca9bb634b50eb3ca88ae0c082be0d488060a280ae4ec93ba67494fe34b8bfa4888e6e8dcaad20398d466684d2f3ab882a9ff9e1924fc0ae22b8f2a9e9995122bd8b202bcf2a20a80ae59b88ae532893e6348d2e3ca989e5c78bf23de98d643a8782a23959e47d982143ad71e2fc989282481f24628a7e8968b4262e4d2f3de98d63b38f2a62788024d393523c98bce30a91de608883e43a8f5622c98924728d2e0f3959e29682d663297ce6338b62ae78b2a3a5a26625898ba29ca21e46898c1472c3aa34b50eb3ca989e477982220f93524d383522008bde2ee8c2a7a59f0a0f38dfa567823e0f2a09a2c382fa1a6a31239ba09648898cd24fc0ae22b8a8253248af02b8f2a627966e0d4880243a893e22b88b6624971e824901a07c9002462a33a63091ca29a98d1472e33a6308bf24768a6262e493f02b966e07e8f2a627880220a893e5c788427a583ea29a8a526308e66632493f43a80ae47798d624f8f7a634493f29d80ae3ca966e43a91de2eea29e567989e3c898ba039a3526338bca24f879543ac0ae59b81fa3ca989e200882a3c98bde608883e18c90ea4729e967f683f20fa82e60f2aa8e7e884aa473c6620c851cb3d580ae608966e3ca989e200882a3c98d2e02b90ea6348f7a63581fa460c7920fc50eb02b982218c966e2948a7663298ba06d894aa918a6a63050bf189a119232e19623250bb2d882bd3eec0aa33c85a69c14fb329d896d3eae20a0724f7f3d082bd209c9ea2094e1708f83f12f4c836a104bcb2d6a17124fe8420be8bde0f28ee69f882bd23bcd1225b48cf2d9a171011c04600888ee0ada7b11c3caca893aad223b8cc6acea9925ba45eb0b983d20ef40af17a8bd202b83e61c38b6a38540af233a88e2f4893e17a870e3b388ce3ca870a20a8f2230a869e7a3a5da0a29d8ea6482be2d897ae02b8bca7a58ac7210884e63c40af3c98f223529e9e2d88aa63b38ef21638f3a3d58f0e7a98ac63a58cea7a68c92328845a34a9e5a47091ca9c190ee460800202b80a62458f7e2ffa1a52f4c7921c34bcb17a8f2a5d1870a20a8f222f2869e4c997352f2e88e233470f17a8f2a2338bca1c3974620e97363b9883694d470f20d8f2a210884e1c398f12f2c8ce17a893e3ca870a20a8f122f48faa6608bca22b9942885a0912f2cf2a3ea998224f882a1c285ea2338bd23c89e963ec8bca1a793266504bcb3c88bba0ca8bca78282966984fb357c83e60f7828a3ee94993eac93e3ca882a1c285ea2338bd20d18bba3dea1ca3e08faa3ec95ed3eae1ca3de8f223ca8f122ee8faa65f9a5a8ab8b6685c993e22b832a7a54fab8728f2a3c48faa65ea2aea2399313eacfaa2db8f222ee8fc53f7ce666494fab2eea2b92f4d79a3de97962f4955a2db8f223ca8bbaa23979a5d1869e5cd86721b59e8e3f1978d2f4c302a238795233c5ea24f8f2a1c28bd222e877a1df88ce5d1979a55683523de8b565e5a2c23a9cf425e348cf3ca85ea2f488ba1df877a1d68f5620d893e1c2882a3c483463a99ea679688ce56085aa1758821233c3469688f82406988a66090b62334ea73ca85ea2f488ba1de83e631083e6385cbba8cd4bd317a893e3ca870a20a8f223c48bba3a98e163ea877e4e087922f4a00e0d1a5da7a5828a952aa4a0f983de2d48bfe29e8a6e67a4fab3ca85ea2ee8f123c8882a1c2893e3a98e163ea974666083468728f827a5997a0ce95ad3eacf2a17a8bba3c48f2220a870a24f8ea63858faa1a793261e59736650a1ca7a599320cec33a3f1c32a85c4fab1de893e0d48f2a17a8bba3c48f2220a870a3a98e167a583e60f78faa5e695f20a2a54a3eecb5229e9a093eac5ea1de8f2a2ee8f123c8882a1c2893e3a98e167a583e63ee955a0a29e0a3ea82bd3eecf2a385870a7a583e62eea1ca3e08fb357a8fab2d6a3353a9d70a61183462109e963a9988a872a2ae61e98362f295823e0c28a4c24ea7611877e4e0932660d4e17215883e5d14c7716f85ca7dc4bd35d1869e5cd88ba4c94bcb0ce832a1e0a1711c6cb6a8cd45eb24f8f2a1c2882a3c98bde2f485ea0be88b20f2871a30c8e16aa38c760fc822208e8e1a) (ReplayFast.packedGroup 6 0xb583123fa90028cea0bd834d9d2830cf7269960bf29a9a2182be59e87c820d827db3e69659cb6cf99c9823c1b6ae86087200997981fc2e6ade5fd70d488020df5fb722983e17ebc8160c85f9b0e78be17e3c3d6ad3562baed88b20be8ee62978c42863a43a2f7962aa534fa73e991157cce66a15e5eff004ab717bcc94a06ea3317b5ca523999a397adc352a475e770b68ec29935e6367ea36e68e5c7b06c894a92d4a03280a98d3c7ea5291d4a9b2a6a815254cb9a3c7917a0b789524575b3b71e9b394d4c6364d45877a729875794d0b28a25d2364ca4565e35b3b6ce95eaa6b8e066cf9f0a47788364de978d72ece160f25c9f3c69a656cedc9e72e9b39741c8b2280a18d72edb3ea6b877672e5ccf4d1ab5972ed5ea1e68c320af8046633a18e201828a0f99cb320a9d8d727db3a688993257a987a29c951e2188b4a2fc99d2200863223790de466a259721c04691d5c7f2e88a1d6cedb3a71ec7926cf5c6f20498cd71ac1ba91c5c4f374a8256feca3a0b25ba70b4885693047e712886fe1f95b4720784c2ab05b3b30c9b3a0f9a9ae65eab6a6cf5b4312caac16cedb3aa6b926665e5b3b57a997a6ce9b3f6988f7a6745b3ba6bab8a20d978e4de96cd499d2668a15b373ca92496ccc8b21dd92c1492c36230b88a6906924a82c5b2f8efa45a44f5b2b6ca9b2e7c5853a71e5b2f14c853673a5b2b7419f3214ba0511c8cfe21c85b2700588ae84f5b1b0508be1528cc6aa1d91e14b2cb6e0f482e60cf4b1303994a128bc0ca2c48be228ba911038c0e24b25af74e492d620093b16b5c92662c5ac31a886c92f4c59a2f4a54d249d66e200989d02bc92602b95316accf766365aab5719aae6aa990d6abe9ae6725aab87496a96a6cd6215750e758d90e56a5cbbe1fb45176a59a9a145851a73d5a9b9af9fed6a5df227be85227215a8313b9fb569ec6d27f5594b0919e41637c6466f9589b0298cf2975581b3278ef63ee57fb7ec85b675457eb7e29cca1429fe15f9c4f61489fa95f0ce3a7d057bb59986155edde4279a84ee79e57a70c8850f93b97a614384f21499ed5143def21439ec55e9e4ee9618532a00451314483215becb06af256eb3508c914f3cbf64f3568b103966682a566b2d5a961599ce0a0b2a79d58fcc16a2053ef95d93ee73d84f67ed53ef14884f272e4513144963e59984f64fb566758f9fae1489cb158fc52614a84fa729563700d801a06656271699f4155bc02a00482c50f0e47e0f053e3606963e0a3956d140d3e2140542f135aa8a04f83b9140c50250b8536ac6542f71b8506727541b00d801a0625407005a68d4fcc07a0ad53d7337a4d94f4c8fe91a53c713083214dec2d22d2927d1f7c7de96d87e94b0cece0118f5d44ad2c281d4fef0a38fee8a445034f89ef27e38502733500f057900e44aa4028ce537706ba7994d8c15e2ffa8a94d4e32a4ae53274c988121fe96894c9d66a20098994c6eb325cc883a5d0528b0d1a685492cb1693c523b2dc8ece3574d932c58d9289a51e39f2a1f685951cb20482968c790eb830a55d423cb52443a26e8fa505f22993793eac60202d8a2a08d8f4d3d5ccaa019890d3d3c13607a4eab35f85c212e4d473c3878aa8f4d2f2d88b29331c4fa081859a0488bd3417863d2f2cea22b24a7b3c88f2688981c9288cb5a98c4a1b102840e1854a033c88f263ea49eb926801298049a73ff8ae6ad9495f004a41124fc35286ca4e1238e15e23849270a5828a56f48af005a3f1209e1961da471b2d8871900cc8f20b2932a00c8e0228e471b2338e963c340af0a4969d011c0ae01196a90c6e9522338e45011c8ae02b8f2a654880620a871a0118f223c98f1290e869e6438672805831a20d88b68278826614431b22b80ae3ca80461c68f220c682e62f78bba0ef9f0a24f471b0c6804622b80ae5d9871a3ca99523c49f0a1e08836249990d1c6c71a02b88ae0c699d62eea2ba3ca8f2224fc32a654880624f471b02b871a5d948cf3318cc2893471b0d1831a22b80ae3c88f2a3c48bba6548806257990e1e099da2d1a2c267488ce09e908d0c6c04622b80ae3ca89a627a831a2fc99525d988069a4aa4a2f4990d0c6c9ea22b89a601180ae67597662ee831a1c699d90c6cf2a654828a0c6990e2d58bd252649eb269804622b80ae3ca8a0220a9952675880690e8a1a3ca99523c88f262f38c2a1a7990e19ca0161e58ece7c28b6a22d83aa61489ea2329f59286cbde2ee9bb69128795280cf2a2fc8a02400a2d26544a033fa932290e990d269c0ae571495f2198927269a2890c3ce0268e404725780463d38f5637488ae02b8f223ca8bde2f38bba30a995267595c620183522fc89265d982e60f281a228099da2d1a2c26748b66233830e2ca827a67189460dea8d22864a034ee93b23d38f223c98bce2ee8c2a2de8b2a344a1123248d4690a8f0e6748e6e5fe492722b80ae3ca8046571882a3ca8f223d59952201877a249495f0118f5622b80ae3c88f2a2ee882a65495c6))) (q (q (ReplayFast.packedGroup 6 0x399991960ccb32a6c582729c9a255e9c74e69a542f50b9e695cad94221298895c7c7864ab5713252a379553d54e63b884a61052af1d392ae57c55972cf98d65e688120d1958794ba23a8c752af4ab874e86495964ab9586a23a192294874e22c82faaeda18e90e83d62f78dd229d83ca06897128d78ffe44b9a4aae89a095c4d842538995e65b8632564eba28c9a9b5562c3d6aed52af1d395f21d3958a1d395921d39586294a50249983d64f88dd229a988a5499a4a4ab9a2d565d79aaeb9981562d79a962994108ecee622c82fa3d78bde912823a0f255871d395f25629586a23874e5e6a4aa7705587562874e561a55285a55875619939562c74e57c958a22988b2565558b562959b0bea18eaed8bde72e558b56295971d39593650962e660558b4998e163ec5587962979155dc3f2aed410704184a1555cbfa8a4a1ce4d55553863879508ec23a0fc554f20f883a60c554749983f208e8fb1550cb0a2c3a1dd533c3f249954433d88f26aa3543f207aac150edd568959f814f8c8a682c52233d98f622c9aab93ece41a2298b268fe4bb322983621fc474f1e4874d2b8c9e627d8be12acc02a0b8a4bd1d7c57a5e9450314094291d3cab22da8a5229a878a4b08836488972e2b883868cd8bb23ec875e1d394ce39b89a65674fb35cb804691d8dd24b08836a788e6e269959a5659586399959229f94392b8d2222b89b325564ae31e29222551972e011a47637e8e0637492c22a982be29a8a522da8ece30aa9e25508e6e2a08ae220a8fb22a982964f8959a4ab95953ecdac676383aa0eb8b2a7468fb20048026030818e6ec81fe7124ae32fe943a50f8ae25105547011a4763748a6a2948ece9068a76551954e555a1aa55452231df9221533ca520b28b6a3b38c2a4c4802e8c45223488878a011a4763818dd229a8a522daa9e239b8a822ada1d245690128d798e660994ce4ab98e1488c78a4b08836525804691d8dd22948b6a3b3a41a864a9e239b971e2ada32e87492224518af25ca8ba644b8a0d550e9428cd4d971c1a7968884ab32a98ab207e83f21e282be01192c291d88363808e06550838652581ee56782967448d9655d5543011a4763818e022a982be07e83f2562a192aed81ee55097120a39cb1562c04691d8e063808aa60af81fa0fc8ece772958a90681ee550d54655082963659d11772c1fa2a982be0fc9dca2b9828e2a982be07e83f272c5dcb0a3804691d8e063b3a41a82b828e20c866276186325c24bd387888ba2804ab32a9878a0af92c220d8ab20e183e6525972e2f4a192567829672c4bd30e180463b3a93e0f98aa60af9dca0a58bd27635dcb4b08836525959d2acc78a4b08aa60af8ab286488b20f9a1fa72c971320088125c44ab31e2a1ea2ac958b5629dcaa9f882a2a982be56782969769df9772e9e22cb8bfa567829657b95ae918a7a92acc78a2b9878a0118ecea4f8d6291d8df238192c20a38b3e2a982be2fe882a8759d8e7838e6e0fc83ae19a9d1a778981a772846e11eaa260b086ca76d9bb20098056a4aabe6139902e2aca14277561eb2a982be3b3a41a0f9a1ea87ec2960a3954587acece9068bd282bd71e7634bd33b3a41a1e6804691d8e0638092c230a87be1f09d826ae883213a86627618bd274481ee29ca0ad2b8c2962b861e323d8031877cf5e2f783bd875e1d2488835263c60c383095ed86cc2d685a61ab0a5ab91269c346269522b9b1879d269e31e2699229862c5620c8617329daaf1857e26691d6147200974584cc046863612f20fa32941ac5de41a90d9820c80265f57f31ce85921e9509320098452b9c8126b54ae319ca08245590922b98ae25fc611b2ef83b9562c80220495895f3c28e2cf82d695897ce89b9846435a2f9834d4e658b94d9830d97e58b993d82bcc0e28c609f20095ad5c7c8125c75ba720498d167dc2d20d1828e2fea15e0de597726b81ba92d8af29025593824a16256457bf8caa7a9564d022566a77e564572f204959d4b1c8b617ae29e2ef85e93e0da6257aa09e67499764b1a0c2294987a67da1925cb8b565e39a3a64c83466e982d24c28f8206e8ec240781f209e98ce829916e42a90ce03687421d2ab9619b84465ef832167dd9f661e572f21288565cb5977698997667492c6827a0c22298a52499a0b20f58dd229a951e688987a18c8a1668e5e6318c815ea2a5a576cf9a5565dd5ea674997682799f78218a82547997a18c8a520d4883e23790d243690023f4a33a6888a5e68e99fa06da9b565dd2c661e57bf207866210a84a25ef8725656d26629a8c3e6cd592f06d95e73058b56967894a3f9912e99292414b1e09e674a0d265695e6a23992e0b5a50265d88020d48a762a08a6a67d951e4b19a21656e09e83499d265695ea294978e29d8a82798951d656e88e94088b68bda22a2f78b2629d8a820f28a6a54781a26888bfe05795ea6569fd6401a26e64ca59e67e595b63aa0ae65660d38349a612c4c28a2c460bf0b5885287e43132008352) (ReplayFast.packedGroup 6 0x4e4878a4f287924abcb62a788e964ab53cb4ca91af2d8a9e23a591ad4e4c00e688878a011a4763749a5a0c3aafe29f99f94dcd0de466a21d4c9c00e69652af011a4762d8a9e23a2a20e4d393924a8a6924dc51af011a4762d8a9e23a2940e8834ebb22f8eba7a5517f20498d92add7065dda1e65e047470579be9098eada94a9eb5003c2620038ab61d191ae45f952668b988a472ca528799a4946bca6a2ad474f3718321003cab62948746003991a29a8a821d38bfa2a29a76549998268b9a4a0d48f1a63942632a08ab5003cab60038a6a2a0ab9a09888121d1979a5499a2e0d191ca3999a0a2919a49003c2621aa88120a5917e2ad874657c95967e3952629a9a2e003815e65083729b7a2d63ff900669281a244ba26e8ef8af28a442632ad826229a8a82ae6917e1d198d65e6952668b91ae7eba90665082da45a91bb2949a4946bc7462adab9a5e68a6a68b8a82549a1be1dc9941098d17e1d198d61db826145fc7461d39a7545ccb368d0514b214884663b42631d195f209899413f5d3ca4b24ed3305a48d357c85a21797052cfc3460d49741098d62e0984ab71d393c21d1c7921d14a572009989269ced23b2a1391d1c7461d38b3e3578fd6827955a0d1885e3dd95ee2da8a6a5758a563b587762694a5755695ae3dd95ee29a95d63c683462ad95aa824901a58f8a565774fd71d387462cf8fd6357d5fa45297a12cfc7461d38b3e57e955a0d1885e47e8b6a29a95d645c8ed61dd972e269d59e26991ca39b8d5e573517356aa1621e2959d2cfc7461d38b3e3f5e4f61df8fd543aca765dc4fd743a8a6a1d18fd65cd50eb1d190e92cfcb3e0a38bfa5e8834692a9326962a31a3fa90020de9fae62398daa419945452ebae66250eb3dd97953f5c00e5de4f170a38f153e1c85a45c497705789753aeceba63d883e60e4ebb212883a6124e1759988f646e82c933ec5367174957194882d1d1c7921d1490b68d8f7668a400f58b800e20482611d1c9562a087462428ab532cc352a2a490b1df8a761d38cb20a38a6a1e28ae633e800e2424cfb65a962e6474cb329a8a7623a47471d189562a08ab71e28a7629a95d65cb944a573959e057829625dd0ea0dc47471df828e2558a8229a874639ba1d22ad915a40494da647815e0dc88121e298911d1c79a2558a6a1d38aa629d88ea1e282be1d1881209898911d1ca6a2a08a760a38b6a3588f0e3ae8746647890b645a82245247473068b3e0a3879a0b58852003826255599ea45fab0625d98662279e1d098cc1a2cf8a8a87482d68618ec621495563f98fea89b915e2398cb2428922e34daa561d182621d048eb4ab994502cc8025ef400f2cf828e3068bfa2a2a1d20b5a1863b188523f595563f98fea3e591662398cb224290a248b90021d0aa561d1837a8c38e4e02c8cfa0d3834a3d2800e45e8dd623a49571d38e162558f861df97313e1d5fa69c998a9e998d9255c74e38589561dd9731255d71e1dd99450b7cf8646b82de25591615c7c72a5c797333dda0c15c7d98a58b95f9385c74e5c7971a8b58e1687b571f2a9878a0af874e5c78ec62148f766e995ee634828e0b5a18645f8fe63faa26e62190a248b9002435889ea95a30e2379e0a1118f4a1899c4e20c571f2fe95fa2cfa18689b91928969a715c6d946525cf7664f51fb3dd95ed45fc8120a3885a3b1a1860b5a5dd45cc85260a426333e82613fec8522374f1752588d20d18bfa0de900689ba2493a0c802204989535ee12e8d7467b9d88fcd098ce4e2cf8c1a2fe8a8a45f8e823c591fa3d28ffa35e867a0989171561c362227a539535c8aa98453270d18b3e20495854abda3657e8fd6684525f57ea58a5e84fd70b5a1c124fc362227a2e51d3c93e2a0925e1d3971e3f593260118aa64ab979a0d194d68c78ee6a248ffe3d7971a07c88365cc52af5c7804686392ad5cce81a95689a55c6c74e62254d7858874e65052af3f5874e497971e4c9882a24f92ae66094d655399425e99889535c3d222d9e9666094c720e9941497c74e5c798d53f5d25e204980a4ab893e638874e294a50229aa1923f5a1625354fd7204948a5cc97825c19776212863206d88de3f5a301497d80a4ab893e638971e1d3971a5318346294a50229aa19261a981ea85925e62f580b2a0893d5e9c6725e957f3252912e8ef57a70d48812602542f9ea8ffe42890b25fc493f5c780461d38bfa50b9bb25e9a89260c98d60a588125e69dc2864893e66058335c7804686397a75c7874e60c942e6ec971e011874e635a2f62049dc218c97a65caa1fd50bd71e011874e50ba89272c979a6359dc20d188128c78a5a3ff81f26b15cb35c7a13150bd71e1d3942e60cd79a635a162650542f4ab874eabd99825c78bfa29c98d669a9a2e0a5a7aa82d983112ac32212a942d65bd96e3999965405c9ae4055bb31d395256b1c7126925a270d1a09286b92b9657e1be68b5027824884e40959232cda92d646c80266058e7305a621638c3d28dd54d764894d6)) (q (ReplayFast.packedGroup 6 0xc2c836a9241eb3dd97a1074c09200381d26968bf26cea9ae721978e38181e9074c09200387760749a5a2fc997a74881f21e3918a8e495e9074c1d26968bf2a6b9b3aa83978e07ad87a0c3834640541d35008699037c5f6388409302481d200380de0f4a0fe85c951e07aa0860f4997a69983527278c1a29a9bb62949a221e38be668ea33a20a89ae4049ae62eb40df00381d202481ea03783120c2877e29a8a7629484d21da878a28844d3294867654b430b3008a962da8c2e29a8a7629484d21a98a6a0c4876a0c2a09e56b95aa57583528ce878a3ff959e42ca3450c2c6a62948a7629a830a2008ae665a996265c8e9e2ff815e0398b529f288fa442430b0c486a61da8a5229d8a6a1eb83521e2882a4c9a2aa0b598ba63080e62d483091ebcc1a63c996a65899723b1815e2d4894aac1a4223a7989d1daca7629a8a5666295fa6519a3668483520b580e62d4878a20a83091a9ca520c4952e1df867729d878a46b43133008a7629a97b22da8ece0c4871a011a9e25ff8e8a94344d33b582fa22a87761c69806478876a3a2a0ee1a9801aa5c43133a789a2ab440df00381d202481ea821951e65e8352037987a18c883e29a84d1037d97a57aa086037882a0af98ce0a2831264ca2aa4779a650c4db3222a9a662119e09037d97a0d493fa4fda0861aa8a6a4779a222949a667278bfe057a33a68e88463ff900a26b90b244b92fa3b4912627489da1eb8dd63768ada2ba8a8e2a48caa315a3be3e381a619d80de0c441eb2918c028a78a46293878a2338a6a29d8a522888ed60bea2d66f580ca6c981e9288d1ae3cf8a2246588122148ec630682d60a28d3a18c8ffa43590f689b8dde8a599ed34ed86e709985d288d8c2632a1e660848cf1df8a6a1e28a765ff8a5222797b22338e8a3a5966646b8a227eb832206588320569cf23d19ce1288ce963a296663008a5229d9bb629a889e2a583622da8c2e19484c2185861e03183a634e8a214c9d892647a82220492af0a2a41546bcc1a51294da532951a5428ec6709519756095d687995dd3cfd91e60da1e66494effaa6a099288ca223914d3b2948a763bf8d3a25b9bd5288e10e89a8dce601a825233cc0229d8a6a2daa1669f28a2247897ee3f8a09a233a952195a9a23914a47293951e291ab9a61e8a6a2949a228799a39291ca461df9931291ca4e57a951e29a9a2205788520b58f3e71b98ce0a283723ff9006400912e89b90d294ca27e0c188de2b799fa081a3be2919a393cfca4e2148ec657a8a6a6888f3e29d99f93cfc2d654780e68a58fe63fc90a23f487429a8866e18d86320c8987a227a8f9293eb6a29383d2ae6aaea068a0fe547987e18c8a6a2948a766889a3eb0299fd293eb6a57e8f3eada8a6a29d8a5268d878a6848bfe63688120a28993039a4162d480e64fa93e6687894a0c1a3723f98fea3fc8ba60d3834a44b9002838a3e20dc898e26481aa0558ca2ae0478368d9a126948bfe05780e62d49109134d36268840931348f7602484d21e487821df94951e0c72a1e28a4e57b4093134800e0748f761e48f3a0fca1ee5c683f25488ec621495ee50394160b5878a6e998d20a2809262186323fe90d643da26e377a2966918a4a6814093227893e9fa81d69799e96764a3ce20c80821c5809213a9c627919eae05780e102cc83a23780b24338b8a79444d31e484d246591ae1e0877e5c647834ab84d246591ae57e998a9a487814c8cd62a9352af134919669c91af07491ae1e495761e2804691d8e020b292ad46bc78a46b8046ac382c9465c4d20039a6600381d254793264659b3a0578bf282191de65e835220e987a18ca8a9465db3264c4ebb89ba29629899f1134c4d2204ab6a1e0c78a63644d307484d2ada8782ada83f287b9719134c00e07484d24658eba1e48bfeada8b623cf815e4c881a257e82d68e4a1a6951918a46380daa81912e4478d622929b2e69453232ff8f3e0fcab6a0f8a7ea20d95fa623a39218ca355465eb6a3ae8bf23cf9a36465879257e51970b5a546298aa050aac2a20aaa47d3cfeb6a54b4ebbada9a71248c9222b544d3ada93c9074ca8207484d23ae47831e097193aecf761e495ed134c1d21348f761e2877e293cf3a5c6997e8aa98d1134c1d23dd800e074878a6e9877e3ae8f3a505971a0b588523b1830213498d2621828a29c9a2a4658ba23cfa30e43d8ffe4018ffa428912e89baa5694c85a62b78b522879a062939a45465ca7e681a3d2a0b50f743390d248b90028c38f49134d40e29c84d13aecf3a1a6e9ae69641d32a081d1196c7066b941d34e48a7200393ca0748a5669c998a1a683ce1e3882a1969ab11a6d5fa1e2a7a66ac465b1e0971a3ae867243d9e8e0d68699074c79269c9a362d88a9630b95fa2d2865a3b582fa8b58b2a06881d22519a52465a3bd196da7257e878a6ac971a193d32289b919288744d3073889e196893e2c98b623588f0e3a28e969e7864e18784d239153cba6b9a5d4e4cece29ca41a6cc932a) (ReplayFast.packedGroup 6 0xd1871325281ba1c489ae90147a300b988a02c87a21fbca8228b47a300b9a2e02c802e472468f00ba8ce357868e0d1986a2bd901a408900244ea33a61899e603f9a151a3c02e2ad431b65b974103fcdde82340b300b9a6a00b800e6cf80fe02c802e66040b300baa021a3831a00b80b22f688b60b287a2507a6251e8c68e0c680b20ab80468bd40b300b87a203f954e02c87ee28b9dc218c83522008bf200b88dea2a90de057919a2334a2f00b952502cc02e1e88bf20c6827a0ab9dc263580b265047a300b831a1e8868d233da2e476a9fd1e8c8cea80468f03f802e660868e0c68a2e0ab802e03f87ee1a3931a646979a65095260b6a1be68b927e86787a128bc02e03f87ee0faaa02646882a011aa022b6a93e5f29e8d1a3c02e03f991a1fb83ea0c68b662a5877220a8a7a3b982ee011a892770979a3d6952628d868d1fbca6600b80fe660831a1e1802e03f8aca0c68a2e0f3991a2d987ee20aa2467a38adb63586726504a2f2b68a7a00b80fe6468a2e2b288ba0c699421e1882a52998d52b2c77a0c64a7b00baa0128bc31a29e8a2e2b24a7b00b831a29e82ea2fc994282481f246291da29f9a092b6c02e03f998129ed29e1574a67003802e6cf4a2fa24876b1dc804503fc02e03f835f864855d0cee19269d40ff03f802e4ef40ff00b855e0ce80fe2b6a5021da802e5e69dc20d1aa1654995fe650433b03f833a00ba7350cec02e7ed81a229ea5020ce9dc24f89526380863230d9a490cee50200b9fb62eb8ada0c69a2e8dd8f2a0d882e630b8b662a58c0a28b8b2a3b6833903fc31a2eb802e2ed80fe157a5020ba835e00b83462fc9dc24058a5a692435f00b8bf26509a2e299a09293e9a090bac02e5e640ff2d98c2e0b983620f3aaf60d787ee3bb82ea03f94268b24bb70c6802e69b993aabd97928249022940913a6208a5a690982606ea7d629f9a012ebc02e0039a552b6c7860c6c31a2b2c02e4f04a9b0d48a9aae5465f3b18f1a42890b248b874a1ec865e3d24a473198c8a385431b00b95f229e8aca00b8a460c6a1922fc979a47d99812b2c02e0c6a88e7704a470c688b2566431b0c68a4600b8a7a2b28bb5291ca7a0c68ada00b8aca2918bae64695f24dc88dd2ebc02e18c95252b6c31a00b8a7a2b689562b295f200b8a7229f8a5a8879a2e68291a26924adb4ca858e3ca88a6551836249993e23eca41a9958df208b8eda1f987952b2c58e5ca4a470fc858e3ca88a60d883e2387a286291a65638082f67978f4e1649e6d255c02e646431b00b831a2b28be50c6c00e00b8f822b6879a2008bae0fc94c677088b60c689567a54be729e802e2edd79a4de95f10c6c8b6381a5368bd8a1a5509e069f78bba0c64baf7708aeb22d8e0607392212b6ddc20e299812b2d94221397991f9eb2a1f98d525ba4a7b00b9a69293d26608f8fb1291c8a65519e7d288dfda1c186fe1b787027fd9ee67f29de64cda0ceab142a70ac82a691f48f723c88f66fe40b319c883e200942e02c48cf1dca1311fbc2e60f3a0791ebca7a384476b00b8812635465f11184a6a6940933b386763a78e8a1da4033197a7f500bc00e024803200b476b3b3804694340331e480311a9c046a7e40332da8f421eb803229180321fb8b6a3d087ae3e1978e1a9878a71b46a71da95ea0a2878a63340332daa3362ef8bba3d08a221a9877e00c46a71fd9c6e821a79669993fe3a68e8e883aa0d00ccf426998a223a987ee2daa3362ef8bba2ed8f421eb8a6a6888ece29486a600ca476a4f8dd237c8dfa3658a760d188ce56995ca55e9ef25764a232da8f42a789a651fbcb6a3d087ae1fb8a22291d78e217877671b98cea9295e91fbcb6a8cd8bbaa7e8bbe3d08a6a6888a225e3834664d87ee64c912a5fd47ef1fd9fae8219932a4c84c28248ec6a5b87ed288cb6a8cd8bbaa7e8f4269948933b78892274d2f61f8cf321f88c91268cc02aac48cf0d1a362a92902262da77e63147af2f98bfe311a366688476b86d922656946a720d8842213ab8a63a402f1df802d1a3c1ae74b430f3dd952d00bc02e024800e1e287921a3876a1eb8bf23dd830e651917e6ac95fa213aa490c3d2c21a988364d3830e4a847af54887ae5c6936e1a947af6e9884e824901a40781f2400a26e43395ee63488de0a2837208283051a9cb6230a8ece721a9e25eb86a51dac68e5e58b623dd97a2494930e3b39c86a7886a719dac011a3dc6e5e3951e1a39b3a86f99311a3d92a57882da824a1be4078eba68841d32d0927d00bc092074878a1e4802d19dcb623a58d4e3c344d3369aa1e2eda2022b241eb2d88f0d00bc02e07a84d23dd84d245f95fa2d29ab20a2a94a25644d369c95ee2179ba6634aa4aa58932e2d483132989a0507ac02e07a9795010ca7e681402f1df87920c49c8637e8e024ca8ece30a8b622a5a9e23a28e96883802e01082fe2ca8a7e25b43134ca8ece30a8b622a58e9e1dd8f0e8bc878e353831200b80420bf8a5a4c44313899868ea4f430f204aa49))))) (q (q (q (ReplayFast.packedGroup 6 0x29a8a5229d82621308f4200e8a2e0f186ee30087220b28c222a58bcaa66a972078865e00788360ea8f5289988aa6018d0218984a11bbd5d668699ea64b9865197cf4213081e20e88b5a29a8a76300a972007a1663a48bca0038a523bc81da00e82ca19743c760d991e649ac12645403b00e8f41098cf4228b800e3bc8a5229a81da1308a820b28a7649b944a536951253982a62d583c62ff87ee52e827a07883a21bb8f1209885760c846ef2d68a6a29d8c028598e922f28a823d08a520b2926e0a98ef2076865f3088a969438be28a68b8636292e68598c022d687221c185766a244c32a08a762948b5a29a8c020038ef201184c20f4865e1bba502a4f8eda3f146ef00386ee22fa8ee4da88922bd881240898ba63298c244ea7d5224c00e2248ec286fa0920b69a1a5b899e922fd7865dc977ab049709224d7363f7991d1bbd48e5369512546950aa3b936a3b082da2528b4e2eaa7d5197ca762948b5a29a8c023088a9686482eea218dfa25b8012009a13eaa5a8e5130c00e3bc8f4228b8795078ca520b28a762d68a6a3008bcaa5c801e280403b3008a762d68a6a2a08a520b282a638188b631a803a007840e28691e2a3da13e38f865207883210f1c83a21294ad0dacf72003431b0a28bfe0d1a3090bad8f28249745076ca963088c0207683623ca8be222981420f1a6462ec42af89ea7b9076c3623caa2d628ca8c102cc33aa57400f003802e02c9a61032c2da89da09102cc0ca02ca0fe076802e64682ea0f48b3e29484c2650831a0ab8d5a23e865e86fa33a0da9781197c0b200b88cd0c6c02e032991a02ca0fe0ba83da0f48b3e29a8a76294831a13086ee076865e0118edaa4f46ef00b81da650995e2b2465f00b80b283f82ea3008b5a3f144c300b80b283f82ea0f695250bac02e032991a02ca0fe3008b5a07686ee07e83de29a82ea650889268b84c222f83ae2ff815e69d998257c83527f582d622a8ffe189865d0bac0b22948a7629a86ee00b80ca64681da65082ea255892a0d4802e07680ca55380b23008b5a26d88aa8ce8632401985a55fa26e55849b768599e6574a08a618492b00b81da032954e02c8c022d6996624a9841255c0b229482ca29aa0fe07e83de0328c022d6802e22d8e060a98a1a4e393da189883a22a492b18c88a915dc66215d47ef58ca24115dcc022d68722859a9724b98706005858a15d8dba13942a722d8e0698982a648842eb076802e1e540cb1bb80ca02ca0fe076802e29a8a5268b99421fb83d20ba82da69d916a69247ef00b81da65086ee02c8a6a68b815e29d87ee2369a0a57c821a0b5a1f28a547ef00b81da65080b229a9a2e29d86ee1fb8c1a46e8ec668295f225282d68a58b523f98fea45790022e7a3391fbc02e07680ca65086ee02c8a6a68b815e2ff8a523008a762d695f66939a0e0b5a2962d480e63fa910a4008a790f1cc022a58c222f881421fc83c61fa46ef1fb80b1032c6ee07e802e02c81da94080ca62298e25e683466fa815e233ca6a68b48ab2ff815e2ad88dd032cf2a83f8c020f780ca49246ef02ca0fe00ba5021bb83da63894b602ca0fe0f6802e29a950e2948a7623346ef00b80b2076a50230086ee1bcdb363d046ef83f8a6e03283dd0f1c6ee1bca165032c3623008a963ca88a626d8efe1e58c223008a960d88f2a2f889ba26f88a6acaa50a2d683c68f3804a8fe80ca6f5a4661a3cea2a3c421b0398219130c83a45299850cec7020ce41db003802e0769a610f1c2b224a41db1a381d90cec70685941db02c8b5a300833a255a58222aa2d6075a8f60d88a7600b83c629482caa2382fa5499a2e057941e07684c24ea832218d95f22c49a0922ac0b200b833a25583c622aa88e960889300b9a2e00b952602c8b5a3008a7683f8bfe0579a7646e998257c9a0a0d48f1a2119fd62d480e63ff910a3b488fa6a99a862b3a60e2bb44c30b28c022d68a96308865213089d29f2a636224a952338a8d5274e4a60b2a872a1289c28a041db8b581da075836222a82fa3008a963088682a9c8e923a889d10f1c8aa29482ca0be8c020f483c69798772a048a76528a47d255ca360ce802ea2389560ba8a662049faea4193a9255c0b22948a760cea88e28d802e2cf89560c68aca299c0b2294802e2994acb5dd93024c1948a5e7976e5e08bfe8ce8c1a3c689ae3ff900a4be90ca44b91263768dd62a38a929f5a69eadb4ab743490de400900e29ee4360dc431b0c694e1299d52668b8e66692433b003802e0ce9a6128dca8202c47a34069132914433b0ce868f29a80b10cec02e62287a200b868e0ce99191a3c68e1e880b200b8a2e28d9a3128bc2fa28b4a370be80b200b8a762948a3628b863200b9a4eb039a0d28dca820be952a28bcee622ca18e90e8bde9f883c91a3c7a202c802e1a39a325dd8a5229d8ee60d18f4268599e606e894a1daa4b51a3c0b22d68a9600b8f4229d8a8229488ce18c815e1a3a1920bb8b3e2519bea4ddaa465e048cf00b948a5419516) (ReplayFast.packedGroup 5 0x9588fea40083720578a6a68d481309e868703692c919fc03a5fd803a19f834629a9a22294815e68e8e6606c88da884467f00e802e3e08a6a688978e69992c62948a7661e899268e40b300e80b21a18a82547803a02c86862048a6a7b59a2102cc36a02c434f846a29d02cc02e00e892602c89561aa8eae204867e0f4834e20a9ea9255c6aa2a0a55919fc9262a0948d0d3d8e205cca8254b40b3003803a00b8f822ce8bfa0a58e7e204915642786aa0af89263ab9e1a1e5882a20c872a1e684ea7698172271834a0f5a19202c434b864952d05ce686a7c834a0d3806205c8fc240d908a9ba8c4e19f49270038f7229a892600388121aa803a00b8eae255882a26d829639f9e1a0ca9ea926dc6aa255882a00e9a225e3803a00b86aa3ab88120f49eaa6998a524b18a7668e9876264ec1267e4957204800e255a9f20579a366389779255c03a5e3803a6389a65249ca6a00388121aa803a00b8f822ce8e7ea7ca6a60579a36249996924ae44635649278648795247c02e1e5491b5fb9349244cb5a300a60e06388ae4b948d3022a78d233c346a0248ab33d8de51c2c70a24948973288911209c8f229147e33ca8bb11e0c0568ed471f2728f55087c21e4ad46ef2fe93551a3cca64ce4687872800d1a0c08aaf8465f3de800d00bcef200b457737e8df238082ca32444c32d5924100ec03a83f43c76e797220819b8d0c6cc022d6858a15e812ea3d40b30c695f900ec00e3dc803a02c83d25e88346268952e29a83c62949a3623488da694815e06ca8890f1c03a02c83d25e889a254b8a6a2949a363999a51098e072a3d40b30038f723d080b200e998a0d48a5657e8c022d683d654b8a6a29d8a5268d9a121e08bfe23ea43248f41db867871e24640b30038f723d081da00e8c022d6800e0f5952e02c8ebe65182d629a8a762949a366848782694a59e23e8c16ab98fea2b38b9e400ab6102cc03a0f5952e50c81da09880b23a8868e9f288fa2478a521e041db003803a0f140b30d88c022d68c222a586820be889602c81da3cb86850f1cf7257e42630988f410c6c00e636917e5e8831a68d42630f58a6a00e8aa60038ef24ea8f7229d881257e952e68d8a52684828a2ff8991078e1965ee41db1f88eea209403b13087861308a762948a6a0038ef23d081da28b826200e83c61bb8bfe1978b56078827a1fb996265cac1261141e3130800e3bc8a5229a8f42076803a29d81e215d9fad197d5de573ac1256041e30038b5a)) (q (ReplayFast.packedGroup 4 0xadb88fe43a472f4b188b694089b62948e0688aa2f61cb82ca3b88eda1898636286832284ea806391472f4b181faa238a6a29d872e56aa8228d4472f0d488022fe962e20ea8aa05795d5084c2122948a6a29d88bd084c0b2084862618c863623698224d083220f298461cb8786560472f0d48bfa0a3923e1cb43cb3caa41a4f88fb286488a60d8943e3b68df20e08faa1f942132fe995a0f282e60f4a29e2ef8c068e383ba20d81a208488de200909265a89262948a763f299725fc9961084d0d243690023f48212085815e036996aa5d92c90f2d95a0f287f62009fae6bd8ae6424a09e4e5895663c88b2a109d0637c8dc210f8991255e1863fc8fd224943cb656895626e82fa3b988b2a10a18eaed8bde29d83ca8448c42a5349bb60d98f235e95a9255cbfa5f3958256b883e0d4a8aa057895526dc03a56ba88e63c8a6a0b58a76a259555249ca5229a99722499969264c6629ed495729a95d5249c1b68c046875e8868629588da24995faaba8a6a29d8a520689a36684ac0a694492719f828e29d8a6a684abfa68d4687003867e2fe8b3a24995fa29a8a762949a366849a52057897623f827a1a19109249c67e249994602c802e1db93a9249c00e0a38b3a) (ReplayFast.packedGroup 3 0x86f876e6514687084867e29a9a3605783462fe8686295998a210a8a91a1c21219f8f1657e80b26368772084867e02c98da1cb8bfa6519a261a183211cbc21219f872e1d186322368a5261b8a6a39998651d1c7e62fe81fa294936a0d188220e490223f4874620089264244823210a9cd1f9cbfa864a8ee0d1838607e80b229481ee4da839240690224008fd24ae83221989d260f78a6a1e1a30263047470d181faa2a8822057936a06b8a42619472f08483466238a6a1d19a351a1c386a4199461e1925d084c67e1a182121cb8a52940978685197460d48a6a5dea33a4029126))) (ReplayFast.packedGroup 0 0x1a1c21202c98da29a9a361a188da)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,31490589),(11,65307165),(12,917737665011197660434566),(14,30254858781),(15,32945579709),(16,30102831176),(17,66975412),(23,55399466),(27,10492577332614666),(31,16313948932745),(36,8989158971638946),(37,28507736741),(43,14588946967061),(44,30216055325),(47,8385998717784711),(50,2127990276307303965),(55,4584082397619377831),(56,5782654703653),(60,6836920374334601),(61,14864921995399),(62,15971962423431),(63,11760318273576465),(65,8176610605353093),(67,17004902058137),(72,20493046666767),(80,27702433451),(81,7118946850904203),(92,34150349840),(101,27425579149),(103,4511425704497862283),(112,22347949590600),(114,4602061611485199522),(116,3417908944058902),(118,14664815966901),(120,153672239097225821973364169327766),(122,17144231350485),(123,14179607584911),(124,211743),(131,9575169089870860),(132,7925151106087441),(134,9575172178977292),(135,23123008137),(137,12186476158605),(140,31859231276),(142,8987432653766296),(148,8315423142519433),(149,3699591022661129),(151,30783392300),(152,1182643180091755008696461),(156,1995605454032688198280),(157,12252775786643),(166,66968787),(167,14328713020230702),(169,4601179247090680991),(170,1968079205579958332047),(171,15490517915813),(174,1144937565420602396853388),(175,28501422229),(176,16449638321798),(178,105667),(183,35880720423296479511119624025877120553988),(186,5158674795088606237),(187,8986886527348377),(193,37587527688),(194,3443991207833516569),(195,17474099905040),(196,30118559816),(197,16309915047562),(198,1116557592922965950154896),(200,88108),(206,30254922421),(210,12875141807120),(211,7927500217068686),(215,33344812727),(218,33325597),(219,3697732239498765),(220,19524392069132),(221,9998206727893516),(224,32125832847),(226,8987433190112920),(227,19662099985430),(228,19662099985422),(229,19662099983374),(230,10066995192540174),(238,11016497343630),(239,13078217176214),(240,1792763079285815452804),(241,6203463699599377),(242,4600510262984923807),(248,7894381188948110),(262,16448965138055),(263,39209687077),(264,28369562249),(265,25412061740),(269,20149733476396),(272,15692245060228),(274,941830685995842686474),(275,20217228447238),(276,20217230544390),(281,4295567516517883562),(282,15829952974470),(298,455436076311765726140593711),(300,17548610459295),(301,10492234943715371),(302,10492233332577802),(303,10492234943190538),(304,7444210364093853209),(307,2236207379969595496098),(308,605617366651361624988160170),(309,12805221734026),(310,16105367754923),(311,16103756617354),(312,16105367230090),(313,16105367754378),(319,31854512684),(320,16241463478412),(323,8316454741559341),(324,8316454742086796),(325,4402140014942677037),(341,31859234348),(343,66711776),(346,10703683565133839),(349,17556010027170),(351,12804953034383),(377,25682068111),(378,30248877721),(395,23098318353),(401,20280848440336),(403,6673185126937),(406,16860607194684),(407,25461277),(413,33484819157),(414,9612492237738504),(415,15478815752733),(416,61180557),(417,8952309321316881),(419,20080192932365),(422,34150131796),(423,16655125670067),(424,16654588274322),(425,34290886831),(429,30114923151),(434,8597929985124405),(437,4263158111562269),(440,917867026478157557998724),(441,32528492181),(442,32931145362),(443,23376048437785),(444,4601603250564724376),(445,32939009701),(446,32931145365),(450,25011716669),(451,15420031540807),(452,1425851704158207514),(453,13010166950546),(454,17144227412181),(455,22279759104525),(456,3970782161138707109),(459,7928457837427217),(462,21311373730854),(463,29975465615),(467,62233132),(471,16243075667108),(472,17277631692471),(473,34291142295),(474,34291412633),(480,20080191621641),(487,8316454741559356),(488,28602086997521),(489,11052161512006698),(490,13080230441617),(491,8987709011484322),(501,4006951489216804523),(502,2697482941874087938564),(503,1755833985930919228562),(504,17548612031647),(507,850137785505498280468),(516,15483263003145),(521,26218415263),(538,12803062398519),(548,499042648402324132900649489),(549,11406963394220548),(550,1118156606040701152273),(552,572496128179279692062239),(554,12885122293981735),(555,24199113355),(562,595841864647711284180635286),(563,1425851493431651345),(564,26478713482),(568,1750391454115050006),(570,2346418484058844080669),(571,16451656322694),(573,62490254),(578,17484865378369),(579,11406618723912196),(580,2079102966554844799117),(581,11406619798702596),(582,2079102966554844799113),(583,12531143836189),(584,8599858837792901),(586,3066220260354525272588),(588,4494255456309579973),(589,14595962014357),(590,15695473642116),(591,7894173419909270),(592,31865277069),(596,17999170370864136937159026613852957728838660),(598,9999035523676692),(599,24199113351),(601,8670639898832007),(603,15833181032070),(605,1533938094539286545),(616,30254903953),(617,8777914221419170),(624,16108059989642),(627,3805763695317524),(629,22829382010892),(631,16311525660298),(634,7259960962522765),(640,17554119163042),(642,7516304312079519258),(643,22967089927238),(644,22962927864846),(645,1984368699292531217),(647,11759150042745870),(648,3429116191114818608),(651,17553721487007),(654,16383071587470),(659,34274623121),(678,2200047870881323549),(683,11970670340647492),(684,1163827537165161588667027),(689,12806267371039),(691,15147331848340),(692,16796599294612),(693,16796599290004),(696,8811376985584781),(698,34271477393),(701,19662099986958),(702,7642263195390348310),(704,17209454072986),(737,27295046827),(739,2356472131058493308430),(746,3091958432413905595406),(756,4601706463050155166),(758,17551295594137),(786,25028546304044),(797,4294052922707957263),(799,235664048336832085786939171978),(800,16317298068616),(812,849723348855925258764),(817,7497010912777),(830,3392346054689053221),(831,2301059710283233208500),(843,4494255868762229910),(844,48349893192),(845,213845),(849,8777844839788755),(850,8777570231616674),(853,19662509981198),(854,30254925972),(868,1178151740606210692957338),(872,27291900075),(882,2115545107720338216068),(890,25168269057070),(891,2346453594199646020111),(902,12942928595084),(907,28367211157),(910,20218437193225),(921,2784864855931409),(922,17212950832818),(928,4041781941740272157),(938,10492576661261834),(939,33350330548),(941,16863704746628),(959,7261060746520208),(965,5849887816217),(967,4602448908813686955),(972,8847113526539938),(973,17488500085946),(976,30254906520),(979,7259960828305030),(982,34291182830),(983,34291182782),(984,34291178686),(985,34290130110),(986,17557085609150),(991,15486082953365),(992,17070924277789),(994,203559),(996,5496716052830620676),(997,221977),(998,7498148007314492438),(999,191269),(1000,219983),(1001,22620525571080),(1002,32122936969),(1003,203529),(1004,34274623118),(1005,207625),(1006,4229353630354959),(1007,201485),(1012,217873),(1013,3140005337042775218761),(1014,221969),(1016,27432946341),(1019,1533935066317859857),(1021,219929),(1024,213789),(1028,221981),(1033,2291114748952093),(1034,221983),(1036,201509),(1037,203557),(1040,199463),(1042,10387031881973294),(1046,199467),(1047,17548748612767),(1050,5786496469535839246),(1055,17557083483807),(1057,22280833894933),(1059,28940715438600),(1061,215861),(1063,4263158245247005),(1064,211767),(1066,215863),(1068,211771),(1069,213819),(1070,17140322218133),(1071,32004692529),(1072,222011),(1073,204607),(1074,7444245549811274778),(1080,222017),(1081,7473129860442765),(1083,201541),(1084,11442425605167148),(1086,207685),(1087,5782117832741),(1088,7732335187937758230),(1090,850138279326084241416),(1091,215881),(1092,44164196360),(1095,213837),(1097,217933),(1098,1172757472211851555857),(1099,211791),(1102,217935),(1103,11687544348772364),(1107,215893),(1111,7444104811786046486),(1112,7588219999861902358),(1113,7786378383466204182),(1115,215929),(1116,2996110820121608),(1117,7083676930625537058),(1118,276136600307031751799606276),(1120,33479017104),(1121,208745),(1127,10488935200871949),(1129,208751),(1130,201581),(1132,16448427742887),(1133,22279762250253),(1137,203625),(1139,90668),(1140,26737793322511),(1142,47270115401),(1143,34290884255),(1144,8600685085300936),(1145,208749),(1146,17075365308565),(1147,8636282449259699),(1148,4087236653235737),(1149,3419214215659033),(1150,15413597209112),(1151,4439367835572841607),(1152,4241209726855632538),(1153,32936921749),(1154,3418935574931468),(1156,1533938094405071377),(1157,1792762621681473227908),(1160,17555460275854),(1162,2180937797416389265468),(1164,7499699213837),(1165,24753123380773),(1166,34290919625),(1173,1118157802722487996950),(1174,8776878598490248),(1176,4294053624159434799),(1177,34274623647),(1178,8385585190298159),(1180,32126883471),(1181,2198338930803937926692),(1182,20080728492553),(1183,3418939736209942),(1184,32945055924),(1186,4263158245244445),(1187,34123055644),(1188,5232362018853),(1189,1895105604241869333),(1190,3536461238472030737),(1191,17546996429457),(1193,20905635635756),(1194,23130348169),(1195,1389223393586586120),(1196,16243075664012),(1199,8670640303853191),(1200,34290891956),(1201,17553711513241),(1202,15483263068296),(1203,729819512375332320273),(1208,12806283623967),(1209,7931148401453197),(1210,8949636802314815),(1212,25146769041),(1215,7634449865225),(1218,4261573797884436),(1221,2995972839059985),(1223,15594727956),(1224,2300987440822071679650),(1226,99985),(1227,30118296093),(1228,51715725),(1231,8530729332988974),(1233,17548074113195),(1236,849723348854041228305),(1238,2784586084132881),(1239,19257708261908),(1241,32121888397),(1242,14179603856911),(1246,6674118883865),(1248,33483748531),(1249,2254039801739206746124),(1250,2199420568770440624173),(1254,600638189470321220616),(1255,14595392834112),(1264,34156429377),(1265,25144677932),(1267,23380213668425),(1268,6677217972756),(1269,16860476164749),(1271,66684513),(1272,34288006815),(1275,4402140015747983405),(1276,12389946041481),(1280,34290890415),(1281,28501420683),(1286,23124058253),(1288,28367202957),(1290,8315629300946988),(1294,2198555455842092605487),(1295,8984889763648671),(1296,4602058582185825935),(1318,3100489519739412),(1319,31721578089),(1331,8987433185915024),(1333,7893898542003352),(1361,8987433190637208),(1364,8989228085100184),(1367,1478410587986780762641),(1368,19251265810961),(1369,9293628614382084),(1370,850138490570293909512),(1371,28501420679),(1377,8809037428513439),(1378,17553713610385),(1380,1984368424408850958),(1401,2182526808952676878),(1417,1737062235410834150415),(1418,17553719389855),(1419,2995146326817305),(1421,27425580685),(1422,1737170469836129591343),(1424,6415521649802780),(1426,3826243863183645724),(1429,7262022815260301),(1433,16662251265698),(1434,4261576751987225),(1436,4583128694715855381),(1442,8531072650925706),(1465,8985096729483423),(1467,19664387989023),(1468,16317982791825),(1469,674479280154202090513),(1470,33484296391),(1476,3665026476184084),(1478,17484859605558),(1486,2254040225876890908720),(1514,1984368424414622225),(1517,3392911073634973741),(1518,2236170012927875173538),(1520,1390112808202592697209865),(1521,22279223282185),(1524,6039088861708323908),(1525,3418938800881181),(1526,1750498178957590033),(1527,49007581221),(1529,4185966812435077645),(1530,2143215223620707049517),(1531,7049264363806857),(1532,28391767314958),(1534,2198555242800705986090),(1536,4087236379032089),(1537,2272956331818542517910),(1539,1206513735508808806535335),(1540,7261129466519695),(1542,8054284504591),(1547,4041640791935057439),(1557,4581787969412429343),(1564,16309646347919),(1574,1895035233745506820),(1591,1893767016747900937),(1592,17553714658969),(1608,1533938090377750545),(1611,2182526808958448145),(1618,6625951445448740),(1621,4582205921134403103),(1622,34284598943),(1629,2356472129820057943578),(1650,17072550619200),(1661,5849216727577),(1694,2253715536025596480021),(1696,2253895473235128244773),(1698,8316454204688524),(1700,7859057902819373),(1701,8811305308611754),(1702,66704096),(1704,10492578541099051),(1706,4583553113752922176),(1707,17484867479616),(1712,1154492870975979347059765),(1717,25011714612),(1723,4439155489703537726),(1725,48842301),(1732,8318861535430701),(1734,2309849960703451027098),(1738,4259573763872444461),(1741,17553048041119),(1744,17548748609695),(1745,8984889764174495),(1749,32123213455),(1769,7893681755683357),(1770,4401293662086260232),(1781,16935246204054),(1783,4294123993434185224),(1785,20217631100425),(1788,10505161318356519),(1790,16382399448718),(1798,10527631930857516),(1818,10105486971788831),(1822,2356472129819516875793),(1823,11760047558003726),(1825,34290916532),(1843,617441663919891172658273837),(1857,8987709009642655),(1869,4582389966818061454),(1878,4294686944065830032),(1890,3212344186721561108),(1900,2003120250418372100),(1904,33344805934),(1921,65126595),(1939,8596278272615957),(1944,435169089192308847686673),(1945,4293630999377502255),(1949,1117616068118112386577),(1983,27418237575),(1986,34290916542),(1996,1116363450764034433948292),(2022,2309849960702902877839),(2027,23102519837),(2029,8987433185910926),(2044,4258096021861596205),(2054,3736558744915471),(2073,14038809516682),(2074,20079520532996),(2075,16654588274325),(2076,8811378329066123),(2077,19670830431773),(2079,12874072011406),(2080,7894094072543773),(2084,19662508932637),(2085,603204246493442935081223322),(2088,4261783715721736),(2089,3098358543817736),(2090,16448965138058),(2092,34288008379),(2093,181021),(2094,171853),(2095,1172955806864139891208),(2097,4439367835568378503),(2098,181077),(2100,1718830891783182103056),(2101,15147331818117),(2102,17271987721866),(2103,12186336434820),(2104,217929),(2105,16312200418959),(2106,7642503203337),(2108,203589),(2109,166669),(2110,37740656665),(2111,59091616),(2112,20898921077804),(2113,3697732239499279),(2114,20280848440364),(2117,13665638520768556),(2119,156453),(2120,15696548432516),(2121,24755146904164),(2122,33333798937),(2124,34273585311),(2125,185137),(2126,8530935482505890),(2130,12393570708109),(2131,32677140652),(2132,151333),(2133,3681070253720017546),(2134,49637421),(2135,4602448914733434018),(2137,32808217236),(2139,20493313791503),(2141,31858448013),(2142,20899189513260),(2143,11842739051140),(2144,12814753951930405),(2145,19252876425753),(2146,31859237420),(2147,34291150495),(2148,66942647),(2149,8142874722520726),(2150,572219426876885858787854),(2151,28642218644),(2152,13078217174155),(2153,6678143839240),(2155,147229),(2156,6677212183065),(2158,1425428596998037023),(2159,1389399799974607377),(2161,8989158574228642),(2166,2898338761752727808538),(2171,25146769567),(2173,15695473642133),(2182,16868813678772),(2183,47270083097),(2187,34273574542),(2188,19734307548180),(2189,22967089928774),(2191,9893138809500692),(2198,47270115416),(2199,34289608370),(2200,7190004537305741),(2201,8989294401258658),(2202,8777913827689634),(2203,215833),(2204,181017),(2206,26488166565),(2208,566865534806481813436712090),(2210,5660817893913029149),(2211,5588725115503012374),(2212,19252869607958),(2213,19251257945105),(2214,8989020060222626),(2215,30256742041),(2216,7189451020506249),(2220,577218187818277337052182),(2221,16447350317199),(2222,30256742553),(2223,15212555105970),(2225,4439367835581754505),(2227,2784860963088401),(2229,25146769038),(2230,3843905110712587398),(2233,4041922344110338198),(2234,34291184318),(2236,33484295896),(2237,34291146399),(2239,11547632702624264),(2240,9575447057932814),(2241,23380884744733),(2244,4602449325162325154),(2247,9998210895723034),(2248,8386961865793166),(2251,7982875423254),(2253,15491466869912),(2254,9997661133616145),(2258,2113058550847496),(2262,47385421832),(2267,5438644695569),(2272,10915272581729305),(2273,14592728181383),(2274,17553579360314),(2276,47270115353),(2279,8386479889661582),(2280,22971519112262),(2281,1965824610516869124),(2282,16448428265094),(2283,6147068119103343638),(2284,23932512403),(2285,20080191621636),(2286,28391763361297),(2287,22962928651278),(2288,1893767016478941188),(2290,4185966121084811273),(2291,6836922120737924),(2293,19657938711054),(2294,14595962014345),(2295,6507216178322113570),(2296,22962927866382),(2297,19257708261896),(2299,14782874519350286),(2303,11839786261130),(2307,34290105531),(2310,34290103967),(2311,7047339143139972),(2312,2254563516367642835468),(2315,8847524772546700),(2317,15147331783189),(2318,34288004767),(2320,15695473642125),(2327,28397673397774),(2331,6132957785691273),(2332,19737279241742),(2333,34291184366),(2334,38545963096),(2335,3500961729889246852),(2337,22967089928777),(2340,19661164658193),(2341,17556546614959),(2342,11839114910340),(2343,17281938999476),(2345,33350340276),(2347,14503119956511812),(2350,11757019470249489),(2353,13237654558633497),(2354,16313948932740),(2355,10068163423644689),(2356,2784860963086856),(2358,15692245060237),(2359,16310720350861),(2360,19661701529105),(2362,4602343361617167522),(2367,92324437),(2368,66942639),(2372,572219120138842524627478),(2373,16103756617357),(2374,9857682921239062),(2375,1172794100384710537745),(2376,11841933744778),(2377,7047339142091398),(2380,9857678894709273),(2381,34290105519),(2383,31855302285),(2384,8597929985130549),(2385,3419216088935441),(2389,1755833985655236539530),(2391,23376050819604),(2392,19253279076884),(2393,31856872077),(2394,7223261002009732),(2395,16860476164740),(2398,6414433838246534),(2399,6626779440683053),(2403,8322989976095),(2404,6626916073285685),(2405,1018473647945519507741355025),(2407,9859949053882897),(2408,19662099986969),(2409,20285678963209),(2410,17555202859183),(2414,2114708356470792),(2415,6697975103970989),(2416,4602378266265078434),(2417,22967089928718),(2418,14038137640073),(2420,185097),(2425,25543392915),(2426,38545963033),(2427,15969947823752),(2430,185125),(2432,7259957204163206),(2433,2180902050222632630281),(2434,1737170462540721839661),(2437,16314218419850),(2438,1483949446017395831098906),(2439,2051487103508289498246),(2442,8671741968485551),(2446,4476100113207472788),(2447,17075377134260),(2448,17075375794355),(2449,4475501975794968216),(2452,2309849960703166847620),(2453,2356470166586377715354),(2455,15147331832453),(2456,16248989376655),(2457,2180903036496937820303),(2459,27417975433),(2461,1356409523169436475604502),(2462,8988400770710690),(2465,4263158245243418),(2466,2309849961116699009165),(2469,16448965138603),(2470,19318233638924),(2474,17141404625556),(2475,2356219445641125912720),(2476,4185967232828887085),(2477,16447354001037),(2478,4185967233640484909),(2480,27425327757),(2481,2180937797416389269156),(2482,8316454739974189),(2484,17144229513944),(2485,2092666194026312209),(2486,16860746704530),(2488,3908838473080842),(2489,27432143497),(2490,20079520533005),(2491,3912690522147341),(2492,7634449866765),(2493,10316525698324524),(2494,20079520533001),(2495,16103487917711),(2496,7258857692533897),(2500,20218436406790),(2501,29979401279),(2502,3356245989398175262),(2503,39489129999),(2504,24753937369160),(2505,8353566621796488),(2507,17480428375710),(2508,20149464254508),(2510,4582212389222514231),(2511,20218436406793),(2513,12404565781003790),(2514,7472843820673088),(2515,8987432653242008),(2516,10700453749726733),(2517,12814753958238252),(2518,3717098077903404559),(2519,17488091896878),(2521,10492439491008010),(2522,4438240076619926678),(2523,30107057301),(2524,1299467442984063494),(2525,10310672439315460),(2528,12805221734029),(2529,14959690683811852),(2530,20150940388452),(2534,7258844643729935),(2536,8987433730130584),(2540,17140733544596),(2541,2180937797416389270180),(2542,15490522110117),(2543,1201717365877137086182554),(2546,32808217284),(2547,19664389037599),(2549,22962928652814),(2553,17556665624210),(2555,46473772),(2559,17070931634752),(2561,17557216396450),(2563,11978433175173),(2567,2356472129819114222609),(2570,28388538203665),(2572,7189454645172868),(2573,16310720088708),(2574,11760318274625041),(2575,2356472129820053744654),(2577,11757019066809873),(2580,6132957785692806),(2582,27425587853),(2583,295536007888346133676176406),(2584,34291182829),(2585,7082935832089734),(2591,2183831177381321289),(2593,34291178679),(2595,66940591),(2596,34291150511),(2601,1551190607772769962725958),(2602,849723348854443881484),(2604,1182495317449808838210698),(2605,1425851497592925201),(2606,7895892067936864),(2607,16315023724741),(2610,23029765142576),(2614,8386960926004239),(2615,30254860821),(2616,4439966383031819926),(2619,12530315722271),(2623,6133578140294794),(2624,1182753896725525078029453),(2626,11547632702624324),(2632,7473132537416208),(2633,14595961948700),(2636,24467488279),(2638,11759150043520543),(2644,16317309628629),(2645,11546531981461512),(2646,9997661808900634),(2648,3100492473055769),(2649,16930540701334),(2652,3970782161138690180),(2654,188199),(2657,20080730589705),(2658,276136581482163432424215556),(2661,11972938083379780),(2662,3970782161138690185),(2663,4602273061315110050),(2666,14536584854256145),(2668,47270113357),(2670,185157),(2677,17143954774676),(2678,24268597922830),(2679,33484826840),(2680,34290919640),(2681,28367743155),(2682,16868814727348),(2683,15692245060245),(2684,4263158245243404),(2685,16868808157349),(2686,34291184303),(2689,34143781448),(2691,34290916539),(2692,34274574390),(2694,16866929109171),(2696,3392346048108444177),(2698,11263474171665937),(2699,11407241090701833),(2700,34290130107),(2701,17557083487415),(2703,32943220404),(2704,12390349482628),(2706,1659510224232135193),(2707,2236315609435543001762),(2708,17273598859435),(2710,1660425014953128468),(2712,2473829706062095981060),(2715,17273598334602),(2717,3392345773231579661),(2719,16861284100275),(2723,16105367754383),(2726,14179604701327),(2727,16863704746637),(2728,8178677567555720),(2729,13150431831698),(2730,7259957204163209),(2731,47270107673),(2736,17548748608671),(2737,39222266389),(2740,17556950864097),(2741,8989158037357730),(2747,8670639495398041),(2748,8989156283858585),(2749,17548607042193),(2750,10103764011989530),(2751,7572182309449),(2754,17144231342185),(2755,34291184335),(2757,30924181129),(2759,4474615962535234112),(2760,2182526809497419281),(2765,14039614823044),(2769,4422092722547561626),(2773,2180107296821870860808),(2778,34290890399),(2779,11686650724760081),(2781,7191376240384649),(2785,2301059780858538460322),(2786,34290891963),(2787,28395928590921),(2788,3876132708717076),(2789,11263474168257053),(2792,22967089926670),(2793,2291115287666719),(2794,595841864647958121852769412),(2797,34273575071),(2798,15487029034641),(2799,27418237485),(2801,4494186187607598738),(2803,4229353629568518),(2805,11839114382980),(2806,16797136160921),(2813,3418942829521433)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31040,get4 s31040 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31040 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42d913a42b874a16485aa1699c7e1ec46ff30582d63b08b56483921a42890b23fd874a8f9844616480da1ec87e62e68d661c3915d196c4ae130802e00e810a0038f7a032993e0d698d20c0962e3e0883a0b58ec25039e061578b5643390d6428910e89b87421d2a3e6958866e11180da09ea25e1f9a8063548d6615d9a063d6a59e2c295222b58a5a23ea90a69144af130803a042800e3de8662032993e0d698d220e880213a8ef612b9fee196870277d44af00b803a770800e3de80ca64f835a634810a20e835220086325488a5a691804230582d63b08b5625284ae8f98fe642890b2457874a2e6a61912bc94a3058d2613a80da1f984461d290a642b90b63e891022e68b961ec8a0e12ba6e1196c2d63b08b562379fee6d69b5e43390d61bf915e89b9efa33ba3e625f9295130c02e00e9dc20038f7a032993e0d698d2042883a0b58ec20d488022d58e6e1968efa483921a48790a242c8ff6438874a8f988de111859203686321ec87e65488b922e68d6629684c2681894a691465b003803a3de940e032993e0d698d2042830200b962e3e08e921578ea215d9dc2198883a0d488023498e46371932e68a865a7989521196c02e00e855e0038f7a50380ca64f835a634810a0c0962e3e08e923a885767819dc21988d26391a13a3b88f5a3c48dc668a932e1e68a0222e82d63b083522008b562968a7e6919a0630589ae252a85e19683ae1c19b4a6de85b66ad435b20e810a0b5800e2d5a5110bcc2f20d6a2e51f9c42a19884a1032c00e00e802e0328f7a1cbc55e940997d032c00e00e802e0ee8f7a7819dc265f87e6207810a00e993e0b5800e3b0884a198842a0f297960d1a092032930a407866e09e916e89b90aa1c9a3e61d28e6e03684461cb84a11f9c10a0c0891d1cec84a1d0434b3e78e85042c65e0038f720d2810a00e87391e9c4320c8474720b83224d1a609042c10a1e18349042c10a0ee80461f9a8921d1a50200e800e1e9993d1f9c7e61d1800e00e802e60b993e3b082da82490264079dc254890aa1d285aa2969a460108b4e99d472f3498d663be8b4e681410b00e872e820803a1d1810a1cb834a65f88221dc993d208c03a003a1be68a8a426918a62ac89a05042c10a1f9c77a0d2410b1cb803a042800e64f97961e9d97e96398d11d1c03a04297951cbc72e00e802e940855d1cbc03a0d2872e1cec7866e9472f00e810a1cb993e00e802e770979618c90251cbc03a8649a71042c00e3dc810916fdbee07f9d55042c65e042834a0c485be4a7803a54845bf0d2810a1cb831216f87721ce874618d815a205803a64f9a5a65f883a2fe8cb11d1c03a2f682ca50382a51cec8b613a96e516fc34a042872e0c48636056881613a803a003802e22d929e30b88320118e061958f6a7308b0a16f46e30d886e11cbc65e042834a0c883ba2f682ca22d803a50386523818a023708d52391410b197810912acd7e0298cf6170838f113a97a378410b042834a0ee838e0b983ceabd803a13a881600b882e77084aa65f467f13a84ee13d9e429379c5d0e3c10a0e3872e0d2877219f472f0e3810a0ee84ea6d086871b784b21f8438f0ee810a01184ea0e3a18e19f45bf16f8eaea2e9fed19fc03a54885df205803a00b9dc264f997e20e83522a68b8a4d445bf0658c0a9a2438f0118362229883212c87e9042c65e042838e1dc83490e3c10a84c831300e9a71042c34a0c4838e1e1803a64f85be0f3810909ce87e5f4a485042c00e00e8e8220a98d219c86d67a39a5a042827116fc03a65f42732d982710e3c3120d2803a64f878600e8e82003802e77098d265f952221286720d4863223790ce43490a242c912e400a28e1cea28a1e9a33a2bc85be1708ba268a8a1e2909a450c4c34a0c4803aabd838d0c4c32200e993e00e83ba2298f2a7ed8f6290681a23748e023bf867e9f9943e62184a65489a46212863228585de68a906e3e8aba20c4467f41787e21fd84a66219522212863241a88dd0eec03a0e3c02e4f0434b00e800e3de95ed084cbfa2ff9a2105ce3da24d92c900ec00e3dc803902cc45a5ee403b2a082120d2800e00e8172307867e2ce8a8a294a88e54694da3b0a0920b6901e458894a02c434b2a0821252e803a0d18a5229a951a544871202cca76542403b02c821219f8bfa0038b3a00e8a825238a5229a82e60f4951a8a7951229d8bbe26b950aa4883ba068a3e245c91320368d36a6592c902cca820d2821219f80b251294ca1dba0d10d2ca82084834a02c8786532434b003867e2ce8a8a0d28c1e0d18f1657ea1929408a52a3ba93256a95de0e38ec240a91662528a76573434b084867e2a2800e0d28686294872e0ba955a5cd97868618c163f984c22528a7e5dc472f656948d1a1c21219f952e29d8a6e23a434b0d2a192aee97a10bac3d64994213084872e1a1a5020ba88da0e18a52a238a6a29d88910bac386294a88e1d188020ba997240881b229a8fd28c099691d1cac629483464b39972ae99925) (ReplayFast.packedGroup 6 0x4ac4ea7f98d726d39b521e792b204b822a15f9f4e255a0da9e08be21f5812a0d8a80d15accae9bd92790a4c7ee4ac89f627989ee271829215a832219788021cd9f167c4870e750473714788aa814870e812456b4ac89f627989ee27184ea061856a8159f1e81389864a442931fb92b227d89e627b89c62108322200865e0a49f1a7c48d7232a847e7af8e3a41191aa36b42930c892b227b89c6015851e22aa04a028820632e847e7db8e3a76c904641486aa43b8fb624580ea2a983020a482be784465f0c888026c4879e4ac812e08a87366c09f1a15f8d727af89561978a0627a47370c888026c4879e4ac812e015851e6db9b726daa04a32e857e7db8e3a197904628190ee243897a26089ea38e904e43185aa06883224ac812e17e89567fc8d6e26c8dd623584e28f8879a44d888e22282da1cd916115fc57e9bf891e0d89201210c7ee4ac89f627989ee271879e04b84ea061856a8169f1e32b927a40b903e40c904247990763128db635b884211f9f71210db7e6e080a61138926163a0421f584e515ac4ea1e792b204b88426c19b027c69f1235c8caa36d91d647990424208e3a15a92a67af9d4225f9f0d210c4ea1e792b204b80561f6902e40f903241091e641d8e3a15a92a6210a1826db9b767dba03e25fc91e17c87d6129c3b2129470f261870d1fbc7ee391491f17ca8fd1fbc7ee4ac48231a088222474803816851e7c747ef1fb880224788bd255ccf616385fa9cf904a7fc49371038f32a9b491f24783221478935197c3221e789568168e3a16a865e4158d6e46984de37a85fa3d19ff1255c51e7c78d72197480302986821e784ea2089ee27fa80561f6902e410a71e9c49d561749fda2009e79208c4ea25f89562629d767c785a6208805684787d9262ce3a411904240c907249e856a750497f8169f1a38e805685487d9255c4ea2559f127c78caa35c8e3a41191aa36c495713a879e01587da40b9032410907638e892681088027a9492723585a218e48932249ebd1fbc7ee24989376528195249c7ee22f8322147891f06582467a848eb0919e7922fe85a79e48ab755851e75c48937d3851e7db484375a9d7675c8cba9d54823081863d205c41e84792a5200c5fa08a812e0eba1551fbc4ea11f9ebe7dba0ea7dc45e313a82067f9a0ea7fa45431788d9a15041c307097c5150c54294547eb164844d1dbcd163668a2a49c83828648e211d1d7c6a6ea7211ced0f25f143370cd83f11cbcca633c923646f91c24109032113800281a471f01b800681a470f0168ca2559a5d29c846ff08aa665197ce3aa5e88a915ac20615a4177019852a272871e83d817505accd2910411b04681fe05a465b22d8e06488462b02d80769808a4a90745df591945e06d96990d3c2e60d3457b367aa8d06bc57a9d681ae06e94f115ed4865d581b65c044d3130946a06e9451130c1ae06c965112bd47a05896c1129c57a9ed8b8648043bb326abcd0e2c00e2ff99b104fd68a366813e9ef436b003948605797510d2dea233e9e4104ac18a04b812a1fa431339999b9098dc721af9cd9056c00e056816653b423b2a58261054c1ae37b410b53f897666840cb39999c5010ce66670403ba9d9c5d00bdbc25fb9d8d003c0427eb865e010800e00e810a0c083860f9832200b815264f83ba032a192a23882e7339885054c00e00e80420c88346824902640686364009522a568a7268a400f197803a5e5810a0c0803a00b815200394d62f7a18e157400f01081520c888160038f7a042830200e802e0ee834a22d8f7a1cb882e64f8aea20e83f27a541530c48042042800e0c0803a00b832220581520da83223de855e77080ca08e862a1d1436b3de879a03241530da80420c888160038f7a0428b560c0803a00b9dc2177997e64f862a5488352054883e3b082d658b8a5a2e48b8a2e6ab963e09a461fba8aa433827a059915e68a894a8679a050dac0420c88816003810a0c0803a00b879a3de855e770993e55188a618a884a288431319783110d6cec20b587390d2c38a5e543130038f72042830200e802e69c97960a1c046554415320f8a99010c65e0108152a2383b9054c0421db815109fc2fa22c8ee69da415304281520da80420038b5600e802e0c48046770a18e634883ea589795054c04200e802e032e38a15740430038f7a032835220084ea0428b560c0803a00b855e781993e50294125038ec20b5962e20e8f820d698d2010858e0a99796824a0a24098822526901a407952209f828640090aa29c874a4cb9a2a029837e18f81523e4404300b803a770800e3de80ca64f883a200865a23786325488042003803a3de993e12b810a03288020d4883a0d698d200b9dc219688de15786325488a5a69186fe931842a130830258b8f820b58ec25039e062d5894a1c38b9a8ac866e0d28b821fb434b2a38b9a09e84a66c38cb60d2aac5129e25e25c8d42a018d52a67a13a3248f5a2c28ad613488fa129898a1ec90c2445470f3058f9a2be9102)) (q (ReplayFast.packedGroup 6 0x1229f4e6fb8cf234a91c20ec8fbe730851201484da49c84ea0469d550ecdb4e6d4808625e963a25981260ec8a332b8818d288c1322228a160138176ada8792287c3e679e4a0f3588a15281ccf234a49d3a819a05262dd567d3963a02aabcd16fc5be730496f3328cde7f89fee3bd96d9259c97a08a96391d9c6ba77847631e792b2037812e97284a1184d2b2177c2421284433101840e1e741771e78d9a48a413304c804e2a081760c6ce06222417704c86122968a722a08a7e358804e222965e37c813e3f8878a4b0846e05d851208a859905dc48a011879235881fa25e831a0f99bc27a79ea27179e9a26181750c6c97a122840637e8ece37c8c2aadaa696139927210c802600d825a15d896eaa983aa2a78e6a3c28b2904fcece30a879e4ac922a0508246090ab8a3ca84a21d99aea1f598062d88c0d04cc612358804e0c6813e3828e0637f8df60b2888a29a846e1228132144860228d41332da8c221018086065818eacd84ea10c812604c898a30f87460bd413f0c6804e1778a6a294846e122813e37c965e1d885122498a3504fc612013831a177878a11b879229d8a6a3f88a522da8c2259787621448d9a0508e223168c723438d12274a2f2a8f8b2a9eea0fe29482ca30884060f78c3e04fa65e132a3cd1d8c08625e818e0498599177c31a1848d62013888a3b3879238083f21e292c211b848a597876214485de247a69616089651d8c46e0118e020b28c2a101808625e859a92681268adaa9a10c818eada83b2aa9a99ea8f8ae10c6c612358804e1e792b20c68e0617d888a1288a6a29d8792add431b1e792b204b804e3668612358922a9ad85de29a8b6a1df8a520c6818e2748e220048076ae282c212845df2228ece1e48e02ada891e0f79d2e11785de18c9475184ca16287804e28896aa235861214485fe17d86027389d6680f9f62123820214a8a05184ca82021804e37f8e06382840628386360c8842a10c854a599846e1228a7629a818e009812625b86121d18a9e3088c4228a8e5e1d8aaee1e54a232858a8228c85120138a223808df228789261228a37160947528cca162a0804e287897a021965e285846e166812629a818d28acc2230f8a6a9944a2328596aa28886322a08a0d288d65a3dc9661287ca164ac879e04b804e3668a1a29a8a82294818e00480761288d1617d80de11aa19248a4a1b38a804d285d6aa5b68f7a5b54a0f51c947a3dc945d281e10680e49d331c8d0e1e28cfd26fe19249c496713a82f77a79e5a8419d2d03ecd9a1808f4e26f8e220bd80fa30b8d0e2598095223c88e23f9aad26ec9ba81149bf180a2b526edd6a8419f6526dd2b22a1a66212285820c3d4fe0c39521264c1ae74b498b89a8c923c38a9ead1498330baba925fd3de505497b152a6b504ac12a7c547371cd94fd255d34646c493738082ca37e8df230a85768a6a2662a7980d249c2ca1019b56970891f07ba41a49c459b1669d521649d4d166c59a58949177509d621ae9d191d1c74674b490f7af9d427c5981a7c840df3668d16037490b1229bed23cc90a66c445f58084c2514438f33d838d072cf2a3c9a266072845e11688b903bc05203b48eb73c85aa72448e7348a4e922ac136247434f0f4834d223ea06666488b5aa88435b58f765b7457f15f9f721699d75200db9670389ca70145832009b960809ba1144c5821444817ad59b95200c2060829c311fbdbe213e9c0d013c04e1238e451f6c3ae0fb47536f89c126f6859218e907a41c8f8a4169bf11d1c2066f047375498f7a54841236f89c0e0489ba1147d7fa167859a75d44a77ea9c0a8148cc675b412b147a051013c12a0139bee12984ea4ac92aa1e744a74ac812a0139bee01d9fe67fa8d727b8879e04b82420638cae27189ee36d97de7f744834a99f61013c12a013849e704404f4ac812a1e7804e13a84824aa9bcd120c4ea4ac879e14792aa703407332e8072243a9ba48d404f4ac804e27d89e627b89c604a879e04b832206187366c19b027c69bce7c48d7232a8db647591e641090824a99f0e1f584a6750a71e7af848239144a717e84a691b4737013812a27192b227b8736127c49e39147377039c065f7a181013c12a1e792b204b804e7048076090818d013c12a4ac804e09182426f0404f04a879e4ac812e1cd84ea063804e01d808a6f39c0e1f68d7232ba7311cdc322a0c8076197dbce1479c0d15fc5aa16d9d4d15ae13618e43f79c7a15210742937d988167d8412b1fb89c64ac89ee0a49ee27f99fea7f78cae04a9fe2261874504ac2924ac87ee27989f67fa89c67b89fe635c856a04a9d5627b9fde2398cae01583f615f9f4e33da71e76c90461aa90ee45d89163928e762a9a21a7fb457f0a492b223a879e4ac87ee27989f60a49b526d389c67b89fe67fa8d7215a84ea1d48d0a04a857e27b9fde04b941a8ff9de2197903a43e90867fb8cc224d87351d4c5ee1f5a7811cdcf6229a9a99197e986ab186aa1ae9fee7f187529b6457f23c9bf9) (ReplayFast.packedGroup 6 0x22c022021800a0228a72066408b3588072049859a770812218640230028072184800a01c879e4ca812e10c8d6229c963600880f20c8808a20888bd008cbbe9ad400b01c802200b818a13a854a1228086013800e002811a049933206389c6125844e16385a21648bf9113c0a618e907a41d8f8a46a9be61138c4a81444977f99f827f89fde3268d761ce411b021800a16683ba7f99d567e09fe20468c9a4748d7684543bb2f984a5046dfe60468cf27f8418b008802e021818a926812e122834b01c859a0c88e460d280a60488ef21e283ba11084a6325abcd0d2c7ee6fb402f01c8e46013800e1e784a204b80da9728faa0cd8a6227b89f6290834a15787921df878a5fba7b21a69e9a6aa8aaa00b434b013800e38181763ec8991008c48e00841231578e06770400b6fb9c0e6f8859218e907a41c90763e2905a46a81229d98126002818e11389c6312402300881c338a8072127402301c879e3588d5210c8022070860249c9e061578a0238088a607b41c300880723588d5210c81c2781855e7708a021ad9261070c79e3588d5210c85fa78187ae157402338a8072008834a07081320fa8d62354843223d84961579dc2280857e49d88361788c39125cd62196855d10ddfc61d99ee10d2c07200884ea089dc0e6f38cae38a86827049c0610d841d070cd621cd40231e7812e3588d5210c819606280221cd855e2808a4207085fa27a41c304c83ea6d0865a9e041331d19e79022c65e6fb407301c9f6e19883220228486247408b198865619a849a01c9f6a6c89b1e06581323688542837a782022807629889f628a9f666f687d626185da2744133198832201c9f6e121813101cc66a195866201c81c2089834a6d585e628a434b1219d7273b86620c886561259c0e07f85d238c8909089c662070807208984866d583224e284960d2422701c849a1218225136c5d6af3422719883221959b2a38c8ab602a8b3a4e2890a35c838eaf38f3a2e241c301c848616140731988322195849a06589c6070a782368854204ba0de948808a01d89f629089ea28a80720899c0d01ccb922598762136807275b44db17385d68109b821f542271419c0a6e885d632680aa2cf41c3198832212684da08981c1136ce321988322195849a12184d92e2cef29d745e72e285e67a84a9b015a77649e45d352c800e51445371079c05141c5061509c110d2c53602985d20d28a9914ddbce14d9b95310c0ba831459b166963904adf1604aa6f92fec59a79a8bfa7e843bb7f99f4e6fb9fe202983b930ede7a75586b67f64c377f99bee7f89fde301cc9a261805a6264bfb99898112f9e10a6f94bcb7d39f6e2248bca7af48234ac8a722084bdf7f98cae7fa8a7208a819a75584ea969a71d174cd723d185d20e34bcb015a3a52efce0615740ef02980ed2edcbba90b4bb302b958d2ebc00e643421f66d99aa3db99ad070c196271821e926850602281c1007c01e0634ac73238c864cf45db7dc8ac67d885da7534a57029abcd291c0c63d34a2b2868a6677047636c79b026d89b6601cc98601c44db28a8a46295876202a8b3a2cf41c32918a561368b3a33c89860704b976828f7a6814b938139f661759d692e2e05a7db85d280f4b8785b9d41136c4da8124b8370c9d4e75b8aca7504ae72b99e592cfddc23bcabcd2cecc9a3299f19291ca4681445076f39c0e1419be12c4dcf272485c27294afb7c79d421769f0d2bbdcf271c8ada6e54ae77178aca7904ae32b8a056174a0392b8cae21749f1e2b29cf12b8df0e2b29ce12b6ccea2884acb33c8ca634aa5fa9ba4ac782c944115eea0e15ea4752addd7270c85367504a9b7c3a03e29ec536738490b242896614da05a1759d710d2c5e60d24a67a838f1d295c1327db4a477c585067ea4a374da970928add7275085067544a23329a78a1e04a1b61498863dd988d262ca9634b45bb286898a7dc85ba7ec4a1b7e8a0421709f61283ca4aaaa498b17485c67d0497b28e925a2a1496f23f869925ac96a2a149677c785d6750491f72485367af490b73c85d670c45871619a891d8c7627dc9f421729d4d1d8c76231d85c275d47637ec85d675444db7c485067e941337af85067d0411b021a6c2065818e7e084ea0498d768069d55013c11a04c9fe60138a1a7f88a8229d8a6a136890a1d88fe2259848a7f79cc26fb89ca26196ad242c04e1368e0637c811a2868a520b28a6a29d8a8204c9fe610c876225b8fe28a69fde2429cc214489ca24796b6593946606d9d55242ca7629a8fe27f78dfa29482ca8998e062a09b4e6d480869b0818e28a812681ca0fe30e964a24d96391d8cdfa381879e4ac817604ba192063801201d846a12844db04c811a2868a7629a804e2a08a5213687623f89fde7f89fe62599cc227296ae2618909259c0869b0818e0498ef27f98c9a11b8989136d6aa0ecd28e5b6431b53f95263dc952d046c04e0c68a2204c9fe62228a160138df25978a0e7f88c9a3bc87921e28a1e01192c2ada846e))) (q (q (ReplayFast.packedGroup 6 0x4a84f635b9f427ec80226f8438f73c9c9272984aa6e54193062822a0d2413f04f9f4d062c34a157800a0078cd6101819278187362808e36062832228586b6a88418b33584063718dba8a6818a3d68a2689989622a141c30709bed064c08615b812627e81910d2c0fa0d2436f38d800904ac12a2c484f60e3417b730817a724401f03e8e1a007836e35885dd0e8c242320438f7d085aa7ec436f00780fa386822a0d2c59a1869dc1062e29a239413f7e09fea12a9bed007c18a03e8e1a002801e358a4761e484a227e80760d2813e283a41d04fcbd63b3829a30a800a16688f604f836e2dca2c50dbc1122a180c228e434b01d861a47780be0498257a19a41d007c0fa002801e0958dc6770873618b8129095c01e03e8e1a0029dc2166a66e095401f03e8e1a00289fa03e818a386861a99b800a781834a3708dba04984a200780ef8a680ed0d2c1260648076095ce36128418b06280fa3868a1a157859a35884a21e48629062c0fa386861a049800a1578d6212889fa97241771e29c8504fcece2c38b229b48d222b1a26504adf4e7e085c27fa40fb38f8009004c22200440eb167863a41e907240d905a1c74073001806d015c43616d8915014ca6617b9f0900ec03a79e404f1479439004c0c60eba851002c00a11b80fa0148e06002838e25584ea01c818a1db801229c8a7e07e8df23808d16013800e4ac817609182423eca19211a809e04f92b2015a442aa78c96095834a192907a40da6fa04a80ea7c8434b7f99ee228783022a642577029c1603acef66764057037864a41e90363eb80f2095830203a805a0159f11095c7961aa9ea2a619e41037dee26fb9fde070a771004c0fa0148e0638080720028d16013800e004876e095a22e3ec841a11a401303e805238082ca38180720028d16013800e102879e14484720219366095a22e11a80260049efe372842a29889e627da26628089362c083a204c87361e48225014c07200280fa0148a5a0378349014c36e01c80fa013800a0e3876e157847a014438f01c834a002436f01c80fa00285f60d2c46e1e742570fa8991070dfde2619fe1062ce2a03ec00a01c847e391408b26f838101cc4760024013004abd500bcfaa391400b0228ef20029f6e01c9f4e013800e00b85124ac9c9214a81c27da80fa9d4864a753820a6f69e5a3ea86b61209f7103ecc9a062402f03e802e070cd62022418b41e907647191aa34c8d2a25c8256312408b01c808a062848a4ac418b022818a00bc242122802d062c1c2022c00a7db80727d3804e0039bda02284a27da80fa724820a14a864a41ea0f2a8b9f661cd8a7229f8fe103ec07202284a2021800a7db9f6a3269bda7d380fa7d084fa35d8cc6753812608a93320639f66271873903ee6c229c80f9022c0720628089095c9c62728fe27d9418b0029bda01c9f4e013800e1239ebe2f288920819d4e79686b638a86820a49f71060c58216f411b0118f5903ec12e152a52103be8063d640a7057a9f1014c7921df878a0fc8132089400b01c804e00285124ac80fa29f80523bc8d623918a723f8848a07e800e30d8182062823e6d584ea192907a471a0f23eb80a603ba606046a04633c8c9a34a411ba8b9e9d029dc0a7018cf23288d29014c07200292b212280fa29f81fa01c800a4ac8416144804e003811a3918a722968d9a3f88c36060818a6d5860249c84ea10a864a41e8f8a83c8fae09580a601480ea0c087961caa1921148ce638842570039c0e2009c0646d99ae42798a5062c182003818a26e864a019907a41d8fae3ef825603b8986814aa6275b4257702836e6e8418b205852a059a05275ca04a1698255060dcea73b9b963019ce505ec8ea1919b9638e9cf103ec07200292b212280f9048c00e53d9446547828e4c740fb01c800a144811a3918d9a4ac804e00380fa2988a4204887921df878a0fc822679e8746180892657189d20399bc1048ca421448e4636692b205e8736048858105eca421448e4636692b26fb9cc21cd81fe7558123180892615740fb046807200285123918d9a4ac804e048842a05e81821e4877e0628a4a2dc8226160860224980f9089c00e53d94c2511864e534421f83ea531062e6ae26d418301c800a046817a4ac85123918d9a060818a2928736160820a180892603e9c5e2dd83f1062c0729ab855d060c04e1448e4604884ea36692b20039b96702836e6e8a66218089262a1821e03e899e200417b4ac9cc205e87920fc9e7905edbee0149fe27f98c9a013800e05e8972626815e66c417b013800e9ab8fe2087815e30d412300383226d5815a70c9cc273a9b9616085a6637411b01c800a022c48e4ac4023029838d002c072013800e00281fa29f802213a8186022854a3f8811a1bf82421668c3612983ba8419ba1046c48e022c00a01c8612002802201c818205e84ea0908e2a02240f314d9bcd022c08a2088225022dee22f79bed008c00a0088086022824229c822a9b08349022c022002808a29ca6c1) (ReplayFast.packedGroup 6 0x659f0a00289fa23c897e00e81263bc801e031840a13a89a684e80261a6894206288fe2748b72292a5ee3c381e639b83f20ef888a0d0800e048a6d65714057007803a17c846e014c22a386403b007847a00e404f316805500ec01e11d80a200280aa94f803a0139dc2028800a02aa53e00e804e23d8052007840a0198c2a3b3a4767c2aa320a68bd63618f2235289fa1df94ba22e81320ea88ca2c18b7205a8979019c0a200280aa94f803a01940ab01481821cd803a05d805203c40a303e801e02a855e196847a01487360fa8131008c0a29ae898600840f3060830d02ac01e11e80a9037c96e27440ab0db801e116803a037800a102805227e80f202a918204c40f323da9fa8578bd6334811a25e40df014803a06080de7c2830d037c182002801e102845a00e88f617b8e1a335a15e02ac0520c340a30909bed019c04e286405731b8dcd014c01e11d801e0028a7229f8056014824605a8066363a53e85d8dce9408cce15788f22749e9a1e2879225b8b628988ad501fdfee6a09f21019c32211b97b5014c0560c8803a0078a7e29c846e07e800a95f8d8e0148cd23734053002801e11b832295f8d8e11fa6b211e807e02880663738cce1458ef606491c23ef90ee014855e02a811603788966fb851a6f340df01980de0038b9623f816d037eb1e66c40530c880520ee40a37309c326e5870e73c407f0cd9ce5015c03a007847e29f8a7211e846e07e800a13a8056156816a01380de01f40570028dba370803a0078a7e29c846e4ca840a38680a224ea1f6a2f801600680561578a028a6aa3217b84e5015c01e11b8e1a0028dba11f840a1e287921df89a6009a13a1a8845a139aa0e286888a00395c662c80560a29e15028c01e11e825a0028dba37084ea00e847e29f846e4ca81fa10280a21578c2a280a29a0a68f5a89981ca34783ce0ea8b2a2858b7e0038aa603c805a41e864a7fa9cc27f89ee26fb89869bb40a300e878a721803a007847a4ca825a29f8a7207e88f202882930038841062e04e7c4a0462b69c05028c00a274801e10289a611b8e1a13a847a11f80f2062888e23f8026028a13a9cb8d1e30b83aa26240a303c805a028907a2be864a07090fd090dbe213b9bcd008df120089fdd064cca234c8d2a2618cea704418b3718dc2102845a17ba13a99e855e23c89a6009888d03cdce67c4a04604a9fdd037d07a41c903641680de107a04e75aa16e7e940df7c78b867b240a3016907a01fc63e7559bee02880dd016d03683c80f201f87827c4805a225412b018a3c1046cb062c7a6d1040c46e00740ef1e483e501fdf16107a04500ece26002401f0028e2600740272d88e8a3c3402313b9fa5007c01e00280261538cd603e8022363810602a8dce005812ea0d8a721e2807e1cd4027008801e002802604d810637080a9009c00a007802203e8d8e10388f603b84a20098a7229f8242093810207ea4ca00e84ea062403b0c88dce00ea6b1009c0fa002801e1038d8e00888f603b84a20098dc2371a29a3d6812a89940271038d8e23d80ee0c880aa04ba6b2009803b333803a3bd8515009c0ee1288dce8a68a623d680261e1804503bccbe03b41070419e0615e85fa7c24107363840e8a6a67aa8ca0e502ac31694089dd01fc48a060403b9ac8c9633385160d2803a7d39fea75580aa136403b146890d008c00a0078d8e0088cd615396f203e801e00280221538cd63638dce15789fa1e4848a157878a1df888a0fc8039008c36e002801e01f8dbe371832203e8a722988a4227e89e227c9a9200884a20b28d8e103855e89a8792009831627787d6188a7020d8a28224f8b223484027009a52501fc36e00280fa128811a13a810607e8a7e093823601f818b0bd9f4e7b89fea75583f67f74107002811a370801e15684ea03e836e12880da363840e1578ef21df879223c897e269812a3248a9e06483ee06283a20e382022e081361f6810629281de01f8a1a2b89f720a49ebd041c4a22a1ab160418b72260438f0e38bee548418b7309c9271c9cea23a818a3298a1a25c8fba2a181de2e041933bc81910e8df4e7b88aca7f8411b03e836e128800a0078d8e0c88dce333811a0e882369ac85160d283bb23c816622243377f7851a7c4411b00780fa0db84a20cd81190e3d4fe512971a0b5a1a6548411b0468322717815a222434b7309c926069c31064cae67a7418b7309c9271c9cea23a872d04acd222668969046c12e8a840236c09b4e1469a9d007c01e12280221e29c8604a84ea002801e008836e03e878a95987921df81920d2818a07e823e222800e0469e790d2c61616e8a19064c59a1868a1904ac00a007802203e878a95987921df8322721812a286861a185818a08f81ce287867e79a418b1f6817b222803b00e8225046c17a192875241e8f8a0469f727eca0561649be504fdc4a7398aaa73d411b9bc97c1008c0fa002801e33584061578f3a0d2818a4ca819208d8a72008842a36ea29a04640230e3813e0c88dce)) (q (ReplayFast.packedGroup 6 0x5918ec20b6887a29d96922d3894a2eaa4b90aed642062a3ba43388de18c965d09cc01e8648ef204892660f48795070c87a2ea413723f8b362528271048ca820488a5204d82ba29d830e5a396c659796b25aa83561c441370078a520b281220e18e060708136ab58e4275641c30488a76007a88e29481c25aa42bb0078f2a0ae813638aa4750aec1220078a5294084d28648a760ae81c35b696c651d96b2070967d0aed6a651796765a481e65a641230ae96222a08786007926604842bb0c983d6588421706da3e63f98ff2428912e3f4805297185aa085427f0078a520b2827e863a43a88ba88e1028d160318a463c8a60210a86620ae43270c996220f48123007830e1fd96aa4b792d62948a760cd81220a996cd0cdd53a5aa94762948a7606281225ac865a03981a245c4327207801e1a181790c6c13687187061b7a25d0c4d7f24464117ae380c9042d1522e9a78503cc00e62a8e665c5403b0c4951d007c01e1e4831a2a0803a29a87f629d83260428a6a0c9883213a800e1fd8a5203c94fe00395c605780e6003a5ba62c40f3045800e03c95b26289992057828a0dca422401900a39b909644986da43fab6d045c00e62b95be547999603992ad042c116042432700399b10c6c78a007410b003810900eca8200e40232cd802100ec03a00783171e49539091cb523e9a95500ed476007803a1e2882900ed6aa5b7830e00e962229d8a525aca51e5b1403b0c3801e0c5883259b803a30096ce4c58a765ac403b59b83624b592de0c08a6a30887f629d8a525ac96c64c58b5203989ae25296ce2a5891a24482463a28e9600e831a0c9833618c9322597433782f88de59f90ce8b5912e8e843274b58836235885a3d1965e5648652599a8d90c6ca9625289ae0398a520c08a6a30887f636a856236e8e260c6832623e8d5a09e88ae0c189c23f9a26e2f8912e43587c628488de0809b990c9c94a26b80e642390d644d91222378a1208089d50c6c8d63d19bf50c5c7f6207877629d832259f96b218d82d621496f50c3ca6a5af41172a9800e0a38bb1044d11a44f401f0078a820c6401f29a87f6045801e04696a666b811283f83d25d88e6629499c1044d9de5a999ae673830e5d88e660d199c28ce912a401990a4538a4a04487729ff430f5a9834e0688a76294999e67088fe9f5a0baadb401f046801e67842f70c9a999032c15e3ff911a0dca8deadb40a768898a64a29751007c11a0458a6a1fd801e83f83d25aa99b25d98a52032401f0468a6a1fd80a629d811a0458a6a1fd96aa66c801e5d9834644a80c31dc990d007ca6a0d3801e29481a203680c1029d6aa66c99d202998b10a6ca4a06242479f2a16623e827a444a955049d9ae5a995c20a3897629d999d045c11a571811a29a87f604596aa66c98b2057812696e42432948189045c11a29a99b21fd811608ac33a00441175aa815e04581270398a7604941e72528b4e30782da3b0a5968fb41c32d381b286641973e096c9064d6da00399d9062d6c600399c505ed766003962105bcf825b341371c1aad1016d2ea01641276689a123dc9a09048c00e5a396b254e94765b1965e039883e18c81b64e6411b00383b1044d9ae66793ce67340c367499a2671917266c40bb2d6a0d604480ba0309bd5045d5c65aa828e8d241075d6800e5854103521800e51340fb5d3800e58240f353a800e51840eb21d88725c040df7939e921b49e3d02aca6e53f405b016a73a64440a35d98882643405b4b88059022e5e60f040570b58055016c86a5c940570a3a69a8a440533b0a38100ec7ce6c640232fd9569007c7024b240133e0969d002c0fa0158022007803a031840a0028102014805a386a852980855e7818e022928a4290e816a11a8c5a31ba67a373801213a8a160039e4279a9e7a7a99e9a32e80e901fc01a0209ac1014c102015803a007800a014805b61c8dc2157808a0414057007847a3588ef2008801e00e80c6002846e1e287921df838211a8c5a31b8c723398d1e3468056016a53ea1489fa9808c2e3738a4a13a816a06280a201f898a0ed9f0a28689d28f29bdd01fcd623bc818a1e28eb2a48807ea83938202a9bc28f280de7f88a227b840df18ca54260540ab02aa3ca66840ab7029bce6fb9be27048ca203a40a330b87da0e99f0a262807f03788f1016c01e00e8382031846a3468d1e316800a386810629188aa61c873e2908a4a13a88f201f805aa2f407f2748ef2062896e016c98a0e98179015c00a007803a0088d6211b877e0e080c611a8d1a3478c6e3168ef207e8a7229f822a08f8a5a3738e1a13a81061cf813628688f207d8056a2f898a0ed888a0039e9e79e8aee192907a40d868e7c785b27c3405727481fa06288fe016888a41e800e19281c1008c01e11e801e00e860618385f2102800a015847e11b855e7818f661eb8b0a2c78cd23338dc226a83229ae802201f8b963bd999d019c55e7818a01015c056007845a00e860618385f2002847e11b879238689fa) (ReplayFast.packedGroup 6 0x6bd9d0686c8bad0dcc00e674436f00399a10d2c01208a9b420d2422b30c82290dac00e571434b00397e20048c32002833b003880a65443370048c5e10f8dc29ed42bb2c582b90c9c0121e540273b280250c6c0121c9430b00488310bdc01220a416b27f81690b7c01250842a720982a50b2caa22ac42bb2bf8d450a1cb1a364428307782ca91f427f9f585d6abf423b678800e5b74013004801e08ac78a15741db007855d070d906003967906fc01e22240eb21180e9065d75e0039619004c78a045801105bddf27fe8aaa80141572cca749053c41210387e24df40c3485804a06f83f286840131e299da3bc81160048105015c4461f940133de96aa004814e05e805603098522d197d5015c0123bc985201583222079952053817a5aa8bf247d95c5053c7863bc96aa015832220799520d48bf200787f6571814e53f83f2aed990e0b5a54623899a205b81da66ca33a82daaad053cef201583222968666062814e643abb608fa22d053cef257196aa015832220799520d48bf21fd82d6238816e055827a053415788f935d053e21e3bc80560c8842a0b58012614881e65488623b093b24ee8b464629192428910e89b874a1d0a3e6111866e03684a23498d52359a8061c1a99e6688f5a2528b0aa2940130078012048c12267540133de8b463bc8012015832205e881e5aa9952049a88e64341270b6886649f4013007801200396d63de8013004810700799d5004cef201597e26d188b61fd8c122d196aa6548bf20d480122f687aa06294fe896918a46391924008d360de837e8ce827a05299b204999d21dc990e0418aae23ea2f63718bb5041d6aa0a08a8a2aa8e7239e96aa055814e443912e0d493ae4ed858e1fd8ec20658ba2254894e28481fe2638105065d0b243289b20b7906212e87b61ec8732a629161049cb661c18ad1004cef201597e26d199525aa83524ec93ba00787f6571a74e64382d623882a6004412300396d5015c056045c00e029410729899a1015c0565aa801e675976613a882e2d1a502864985203cd7d664340cb22ca96674140a70078a15015c4ea1a1882d010cb5e248403b2ee9c79007c12200781260118056294800e29a8c221fd97e20418b6e2a0819602982ba03c811600ea0fe3008a760bd823a0328792010411703c8a82294800e04580424b086a620d81ae0d1a31e86b8af5045c00e1e49761029c12604181960078a822db812200380565f880462948a6a30887f6029822a03c803a83f8c0229d82f608e80ca20a8a52003a19294081ae04594f253a94d252c8b4e252a7d60b68ec207041170d1800e399a33a63f984ea0a8ffd032ca760118a5200397560da810203e80ca045912e374a7d6a218f5a06b97263b6a502194869e5cf86726e4820672f422b0118a5200399a653b975206c834629d998e71e81e63b998f9029c12604181962a0812229a87f62a980a603c82968c1915a404928a0da8371029c00e029419700798e220a41070498122003801e1fd82ba2ff822a09f8f420a1819656f810662b830a4b04287048827e08a82ba049801e294800e1fd82862da92c21a9883620aa192a788e6e0c6954a03c95ba56895720d182da06eaafa0e6431b60081790a1c00e5d899f6570427f0078126011a18e1e5801e049ab6a20a422b048800e00781260118ef208a80125548f4108acef20ae8122049801e1fd828608a83469a180f108ac01e04881260038ef20a1954a3bc801e20aa19284a4127048800e04993b20c6412706487f6048812608a834a2a0812200380565f8881e2948a6a669994e53b8a7666387722d39e7663e422b0e1800e3d08f8267d95c5049c786048800e08a812200395c60ae817a2a0812200380565f8881e09f812200399520d4990e0cd94fd015c05685640f3294800e03c8a82530405713a882e01581220ae801e1fd81260c998e20d28339010c00e01094f90c9c12200392860c695c1049c056048800e0078a6a0c0832604981964e88319049c3020078056048800e29a87f604999f60ce41270ba81250cec12200392ee0c69761049eb6a04994f9015c4ea015882d00ec03a0414057015833a0ae403b00380390cec01e048800e1fd833a0d2ca52003818a39983432a094fd0cec17a63895c5015c4ea015882d0cdc2d63fb40570c08ef20ae8122003801e29a87f60c98012059a1920038056643432730086f10c6c01e29482ca0c642bb048800e09cca6a66c41232a08272048801e20aa1920ae832651c94564b087ba513945a517884e2da9246493a31239b809254791f21e494350c9c2720c98a6a007812220a82ba01187f6294a5020cd833a13482da0d2887a92481f2433aa2a5a983425a6434b59696520d0cecea0f433b0078a52048882a94083260ae80461fd96065879612580a47618c884a06d8dd2a32a5c50cdd69658396b6593863286e4327007812220a830f864967d0aeeb6a5b64273048882a51d801e8648a6a1fd8a5294096be09c962213082ba59d969a)))) (q (q (q (ReplayFast.packedGroup 6 0x782aa29fa1f607842ab0fa9bba7929e364bf9c55078c2f61e68e36389855608c84e600781fa29f81de078905a41c829219041e346784b635f9c81077dbc67b49ece26189d1075cf5a15741cf2d88b7a0af41470519f2a1b09f01051c6d21aea01d04eddfe76e86be788408b0d882f5010c2f6010889e155a18a0228e26187408b00781ce0778a85010c3e22d78a960bd83622278c2e155a18a00483f6022a07e0b982aa0758bba1fc813a1a48696010413b0f381e211740430fd84769b68041022c3ce1328b5e2a582f60d8889e30b855613980120fd801e8b994d60bc8b222c9813a1128bba1fca6da11980420518089119cb5e0ad8abe01ea725112c36230b83f61128d3e37fa6290f8c2f60d8889e30b83f60078c0e13283ce04e844a31c846504eca4a22789c204e8a7e0f844670f3855686283f602c845d075ca4a0f384ca0d8889e30b855686280120fda07e0b98b7607589c21128c7237f97ba119a1962f3a9e61fc458b5a68116584458310fa49515fc1165a8457b007977e04599bd15ddd121ae9d2915cdaca6ae86ba6b7456f6b39abe1ae9ae1152dec276a86c27ae41bf6ea9bc9045c1161e682f5045c01e06f854a3de81be04598f21df998106fc116003801e222800e0c34117045800e06f41170458012011800e91d8dd215b82f6500ab0e597818a71a96ed15bc00e00796d5119c4c20fd8556119845d114c092114456786482f5158c01215898b108ac9ae2738daa08a4563003801259b454b00396850cec33a152455b0a48553222854f01499d5152d6aa1ff968d13ac55e96a9dc112cc4b2ab043a313aa14d0c8c3a20c8437b13a8379151e5be0c841c70718321013c4ea013405713a8055150c4eaa7b42af13a82ad0f2c3ca0c8403300c8321127c49e0c8453f561832114dc4ea439452b13a9635149c4ea4f542530948321117c45e0c8452313aa279147c4ea93644b313a84b1146c4eaa94444f1138321143c4ea368450b13aa56d141c4ea95544fb13a9b5513dc4ea83644ef15b832110bc42e0c8444313a8441139c5720c844e31598321137c54a0c844db1548321135c55a0c844c71318321134c53e0c8417f05f8321133c4ea13544cb36e8321130c6520c844bf13a8dcd066c4ea06644bb13a84e112ac4ea13743cf37083210c2c4ea0c2418706183210e3c38e72f84f2728438f148850a7df416f0f3816e148852673f9d0e2aa9c510dfd3ee0df973a04f84f67758aaa7e9416f05b853a4e1437f0df838e4e143cf5ce813e14a9e128128aaa81743a30f383a1022c3ce02241cb0f381c9129c3ce85743cb0f383c900cc3ce00c40930f380910aac3ce0aa449f0f389a5125c3cea6744830f3a2690a1c3ce0a144770f386e111cc3ce280445f0f3a139114c3ce8c4444f0f3aa4d112c3ce8a044470f3a09510fc3ce8a644370f38f3110cc3ce485442b0f38c91012c3ce012441b20396a90e9c0ea6159769051c3ce2ca89820e98145105cccea86440f2b08c0d0a0e3b20a0440b0f3ab860fdd3b200392d50f5c046ac343cf4ee800e4b743c323680090efdede7be86c276b42fb74982fa79f43bb0ee96fe612885e60f43bb0ee885665543bb9c697490ecc2d6946414f0538e0228d414f0ec948e06d814d0ecce024da43ab66a800e5ae43a310384cd0e6c39a70a853a751439b14c852e70d438f13c9c422aa9ca90dfc5221429dd22aa9f850dee6ca85f850d0dccc0aaf6436b11784c206d961109fc3720da947e21f827d0dcd4de524887a52f436b220827d0d2c11e11241e706c81e50cdce621b942fb1739e5509fd4aa2219481088cb560b4a3d60a2a231053ce025e140b793fa0ca4f3405309f8c32003805207e834a0d8833605388a67ed8f2a864a50290693e29958eda38085763bf82221a8905e1f88f4e12c80b614f854635484a1014c2fa0148c320d28336abd87350d2c27e00399510cdcc3215782fb1e4805109fcc321e68222030422bae4949e5c442231e18051071df3216240cb49a9e65014c0520718c3203283f2014a1ee030421f35d9c1a12f41c72fc800e571a0fa2d2800e62ca53264340cb003805262c95c60328b4a2fc800e087990d032d2f20148c32030c00e0bd800a6b5809b2019951015cc7e1f740530d2809a30c83f208aabb649980c200380120028bf21cd8bae6bd81920da8b460b59952951836e86c8f820a99dc22188a6266ca9b2462a1a642880da359805601440c308a800e2fc8bae0da82d603083723a7923a0dba54653f40c30da822a0a380c239b931d030c36a0a3800e2fc923a0db94fe039a35a476409b0d2822a4ca86662ba80ca1e28a72296836a30c800e66c837a3e0809a29f827d026d32a004800e1e688a6417aac29068fb249984ca053868a2c981c6088822e28080c28b6843e24b809909fcc32003a21e462912e4289dc2004800a0cd9af60db8bae2808836064805209f99c5032c2fa8648ee60cd80c90decc3229c8aea199932a004800a2a98c0e6cd8336) (ReplayFast.packedGroup 6 0x1cc0be00780ce01c855d033c3ce004a49e03381d502fc07a00f80020aa874e010855608c801200780d248180ea3c1847a1e4877e02f826a345aaa208f81dd09ac3f6117846a009a38508fca1a274859e7cd9f2e2619bd102fc03e0f384ca15583f601c83ba02f40d300483f6127803e0aa847e034422f07a82bd031c31e0cca19501ece2601e407300f8d160aa83ce13280420fd843e12584a601c407b0f384ca0fd807a10faa320bd407b862823201082aa000803e1559ec67bd9afe6be80120078a1a15785ca17187921df9d3a7b980c623183b611a90ba865403f0a7803e1de803e34980020aa855608c84e6862801e12882f608f807a0fc822e8b5423f1e6872a78d9e3a78c9c5633c85920d2403f34982aa08ca18a004803e073c7960cb84a100fc0120aa8d2600f81ce08f403f00f82aa0f3874e01080120fd801e09a8c2a11c854e22e87c61f0ab0e10380922f89406985426b00085621fd82aa09e8e6e1b6909a3fd8232862801e128879203682920c195c508fc3f6127ab09022c1ee0f140030bd80020228d260aa83ce13280120fd801e0bc855e12780d307a846101ccc2a0048eae2aea4a600f826a0c9846a0c791fd000c01203382aa1d392060228ca60f384e6862801e00080d240f918608f8575000c0020aa874e481808a329855613980120b983b2339a4a63458ef234a91be470905a40ca6ea81a9caa01c9d010ecc3f611783b23a282aa0048461129c0120fd845e3a284631e482bd0ecc0120fd845e39580ce00785590b9c00200480ce0aa83ce0fd801e0ec8ef29278eae2a98aba43f81d625c82e50ecc41e40f9186000801203382aa0228ca60f383f60078d2a34c8ce625c845e395823e3ab8aba07582e724d855d075c01e075423f1e4823d000c0120aa82320228d2686284a20cb80021e5801e0d782f5000c2aa08c808a349a18a128832e13985561d392060008ca608f400332991be470904240c841e9baa06a0349c9672a800233c87e908fcef200483f634a8ce61178e8a0af40d3107a6ea731408b0a78e3615584e6862856202280d21af9fbe8009d0a389a0629bc820a11e9c1d034c08a38d8556139a18a80b9cde7f49f9e32d8062047a06a40b905a01b8e2680a40cf0fd849e08f408b00f829e38d82aa010855600483f60ec808a03480ce118845e3948b2a03acf0a2ae8ead022c29e0f38042155801202283ba09a846a03aa4a6345aa0d09ac3f61d6847103ac3f62f4408b15580420a78e360ec82aa03a808a0b9a72d03ac03e0f38042004a49e3c287921dfa61e0b9a579022c55603a808a1fc82f503ac556010829e38d83b20aa803e007807a7ac80ea1fc826a1578f0a1e4877e0bfa61d0eccc2e30a8bc22f1a72e1fca7166e2429f15584e68628e360a79cca726858216683b10a7c042155a18a00784a67d49f8a389811e7ff85c233d8d7e3aa8a1a4198f3a0a744a715585b212985820ecc2aa0f3804200483f60079dc228687921df847222e87c60ec80920af44a70f3804215583f60079f46389811e7dd859e35f806e7708a1a41984a63ce91a63398de116cc55616c9f463899f76167859916cc556160859b010801e770854e286458316485aa3899fb9153eb6a0bd4477003854d0aac4760aa83a70e982f511dc2aa155801e0bd87e215742ab00784760aa801298f8e520f38577927855ba18855d11dc01e03b8e260bdaa0e119ce361e48129112c11605e412b1d38232139a18a158801e222829223c95c6557828a75e9d86766812a70f43e30538e210efc57674743bb1f882f50aac2f60fd83ce13282aa07682f310f8496a8c42ab0aa8b7a0bd83f6127a2f20bc43b3125a4750aac2f60aa83a7ada82e50bcc3ce117843639a42e700785590aac232158801e0f980dd03ac3ba0e980ea20f81165c341470ef814677786be77d41471ae9a7904ec14604e40df0379d8a7694257031a61d08fce5298f42378e4a2720ec41e3309a8e1010c74e010407b007a76d010c07a38983ce132804215584e686283f6158801e0bd858223c829222281e20f995c6557828a7609c3e761a6f2768407b38983ce13280420fd807a0bd858208f832e00783f638983ce13282f616088f22228292010823e139a18a0f982360aa9c5908fce363898232862801e1578ef207883e67a19bbe78e8ada7a241e300781cb1e4855d02fc43e0728f5901ece3638983ce132855686280120fd801e0bd858201e823e186407b0048e26155a18a01081e20b980be0cb807a22b82550b9c0120fd8e260f384ca0bd858238d8232862801e128823f157879211682be009845d078c3ce29fa1f607e81e20bd879a010858e15584e600782360bc83e608f82e50bcc63e41e907240d905a1079e724679c650b9c4e6862832a09642373898556862823611e8619078c3f638983ce13282f616080421638232139801e07882e607e824e7158e261558232792a6f278d42e70fa9c5623c829222282ab05794fd078ce260f3855608c84e6)) (q (ReplayFast.packedGroup 6 0xa8d82da64342232dba306451912e00798e265488061b59b8664382ee41f962a2518dd288d99b102ac0860648c0202aa29e02181920c6995262c817a9638222643431b02a8a520c68189088c2422a58b5a02a82ee2518ee605e89a253f96aa0d18046a0740ab0c98ef262c96aa571828a2d5879684c817aa9680aa0e28a3e06240ab2d5828aa9682220e281b202a43273bc98b25aa801e07588066548a52062831a571a192643a646417817a59a883621e8546614431b5aa98e205e89a253f82f266c8a5e66881e6a84410b0578bfe648a55e23f81090c5cb52039867a0864313a2c8be10bccbfe057a2cea6a827a4468929056c15a0bc42ff075821d0bcd45e0589695028c0a267842e70758009094c2520b9853a14c9c750b9ca7a7c3411f0479501092c24aaef41df00394fd05dcc3e0f140ef66887fa65840eb0778d9a360875d021c0ea00380860d040eb03b808703a82f20038ece29d8b6a29a82e624c81fa2948176ada9402a83808607ba9262368e32757417703a82f21e2870903ac2f20038ece29d8b6a29a82e624c8a5200796b206296be5b3a9262fd80ea05d9fdd0bece3272142f329a8a523b382f20be86a6011817a5aa99c666c98520d199750bec2f229d82e6294878e05e99d25aa99c602f95c60a393590bcca760b98a6aadaaaf2571995267496aa02f921266c417738c81750b9ca6a3b38c021c691e20fd8091047c11e53f800e3dd946d047c11e53f42c33668e450aad5be00395350a7c3fa0ff84027cf42870e39cd909dc276722426b09a9cb508bdcae08b9ce909ddc8e13c9c9109adcd213c9cf1091c24605696bd099c31a1b2821d094df2673e852e80f407b01e936a5234247056816251d423f3088a96300819d054c1525e281b65c3423314387d6067422f13c9cc9067c50e146819e13342270e68ab5087c1f662c40b302c8435081c142985875d07fca6aaef403326b885606e80320e5a7462bca9d907dc00e59b40bb30080b9078cb62114408707e836901fc08601f41df9b1875d02ccc7a02c41d7206841906ac7560cd41a71048e5a10a411b47383c901fc6aa01f40eb23f80ea08282060c4913d010ca763ce811a29a800e07596b22948c020478c1a01092d24b696c625281de05ea29e54e8b52039877e59f88523b182d6091a29624089063f98ff2428912e457a0e21d2a4869f58a8e2a4a2fe33c8dd606a81a645e41df252800e217a8b60b6877e59f41d700396b229a80423ce811a00396ce1e2800e59b811e00393160c5412b4549126451912e23f8bf644f81fe9f5411f00380ef2a0947503ad1720808021034c4c211580b25ee845e1e9875d033cbba6a540c783f99d102ccc72316865602c40bf0db96b101ec1fa28d936a9e6404300396bd00cc1f2462902244ea9b22b7a3bd00bc01e157856281d901a400802e003828a1e495c500bc00e00787f625699d500ac77e00a842e33784e210987923c1804200080120fd85620bd879a00b80920af844a02b9d827669d9e70f8c9a04792320879d96271a12100bc01200a8cdea8f800201091ce1e48f06391802e10b84260078e6e15888c6222829228680ce5718b620a2807a7618032760407b2d88cde00483f61c5aa422b0828601e403300485921659d926bc9e5e1c5895e099a61d00bce6e00483f61a996663a280cd00ac7924738f060108e6e00080121df8f0a3c08e4600c802a00d801a01e802e1a98df637f82f64f180c612882c202f91ee19d80cf158801e0a4869a02b931e67540bf0bd836639b83f6158801e15b87f209d888a0a48bba0b395c6111a32e1a6402f47380023918562004a3aa12880c600ba0aa1f287be0ef92c202f40c750a825295aa5c902fc562007888a0a48a1a57182fa169828a75f407b2a8801a00d802a00780120fd826e0afaa420998e8a0248e9607882f659981f674da3aa01e8d122ca9aee6b49ada1688a1901ec4360c887f100cd1ce3c180023918f023c2877e1e4804200483f69b6807a1288d1600c82be2578e8a3a5844e11a40333c191ce01087921df8f0a3c0800239180129b6807a128856215b85724af85621df80129b6801e1e480424738f060008e463c28f0201e84a20e083be15c856e0fd87f60bf82c298780324b085f6222829250a8226571814a0a2a5ba0819d8501ec56200493f215b857231082fe2ca899a07888ed010c01e03b4003004801e00080be990807a03b800202f801203183f60f38042990847211940c700080be004a6421df86f902fc3f60f3804211c801e07283f60f3804211c801e157849e007807a0f980120fd83ce010847238d855e08b812901ec01e11d80420f383f6007847222240738029f961709f55017df4a16a9fc1010c00200fc7ba0bd400300f8002010855608c805e01c8c2e30a8bc22f1a72e1fca7166c2405f01e803e00082aa155823213983f62a7805e1089a7e6a3845e0828d169bc9b1501cc03e00482aa02f83ce01c83f6007855e11ca25e1d6845e0318795) (ReplayFast.packedGroup 6 0x29c81ae07b9d320389d1d020c30a00f8066000850200682f6940801215987960cc832e0c782de30a8a623598a7e1289efe987407f9408c2a0198a422968e027bfa61e0324073064801e7708a16003808200480ea66c8a7205f88d201f405f00f830a0078066000850200682f69409dc2004804609b8a1600385661e583320c782de30a83f63ab956e9ffa61e0738d52125805e01c40df0038a15006c13e007801a0fa82f600dc066004a41a4f887e2229a502043401b0518012011813e019830a0008502052803e30a856200787f615982f62858192a7c82ee2a58b6603d80de00d801a0d98381037e5024998562004814e0c680dd053c0660c28002140813ea14803e0079dc2158801292986ea11a83be05380c9051c01200f814504fc01200f813e051c5661e5413f019830a0008502061803e0078a160bd81f266c8a5a940a192abd9dc229f813b06480eb03a812f2d1990e5f5976503ac01e06581c215e999a3b0887a228403f0c282f6004804691d8066000803e50a80ea3b3879230a8562007a192ada87ba0f9802a037a25e0af895e0b78b6207aa57a1028d6a2ca8e0e23b403f0c2803e153802900fcece00f879200482be12681e900fe7ee03a8792158801e0fc803e037410f9f98e023bf4107195a5a9026c00e041407f0ad83720b14067004830a0bd807e1ef809e3ab8a964f1842613684d2007855e01981f2864a40e82c8c623308cda2c28b263748e021e5809a043a63a096410357191fa57e407f1ef809e01f830a109407f007835e01f40670fd801e01940d7599848298a8429027c0124b0802d01fc30a1f287be00784d213693c601f809e1578d4235482d9027c0121e583020008562007855e7708c2a9038b0a2c98b16026813a0c9814616b85a2097847a987825606f809e0d283420828a99026cc2a00487960ca832e0739266095810101fc01200b92c21ef82f5015d71a643402f007829200b801e154402f007877e0ce802e222404f02696a9005ca6a013824a01386560358a6a2da80860078c2204b8a821df813e2a58c0238f8ace8598a761618a523ad823e0e382320058252015836201f413f087812e2a081d602187920878a6a007813e003804212b953e59c9c4904fc15a02b9c4904bca82118804e1df8d6219580d6021801e3088a963008e3e0098586294a06e0678232094807e8a7836222b850501fc01e07b827e08981ae0108151013c0d60878a6a2da801e0138aa601f812e4ac83a2363a9ea12f85169b4813e2a081aa0758246098413f035801e04b92b229a807e36384be087804e0e88aa6a7a8cd2075813e2a0824504bca6a058407f0138aa60358a6a0078e1a1d789420e8a9ea04b404f0358a6a0fd801e05b83a2013807e334842a3638e1a29d816901fca6a035801e01f8e1a058ca82aef412f04b8a6a9f285362da801e0998e36af1412f29a852901fca6a05b83a2035821e2da80860078d8e12f8cce9b4a7ca3b59a2205d807e145812e06a8162059969e01096d1058dc721b49c4904bca6a688821e0078a825478162098407f007807e04b8a6a066416f0358a8200781fe4ac40d72a081fe2da82ae1218d621e483128bc808608b8cd62948c5e3918e222a0843a3c38b265be846e12283f6007851213e85fe03584320af816d05dc80e674416f14882ae007816e54781768cd422f2da8d620ab84861e483123c3846e148821e29a8ef20fd801e150844214784820068a8235babc60b08d8e4fb822e0df829e327951e68881620cd82760a1863639393a60e58d8209a439733da3de84942c30b085110c4c2ae29a801e30892821bda9f61428cdea8f852612f8e56005851239184aa12e8a5217fa2be0c483628cd438f00d850e06784f60d98be10e0ca3250a433b0a49765097c54a09786d21ae9f5d097ddce1af9dc503aeb8a0bd80e9096d9c666c99d6abf99a103ac33a0968ece7c2a536ae2825e47380e9097c40611c825e4b0437701496a90cee2ea3c89f0aae282f609680860bd800a6bd8dfa117425b021800aae2833908bc22e5f997e9040c25a0f181010dbc01e15f81950dadc3e7679232765407701d84a10d2dc2270e86c270b43437459d3e1b09d4900bc00e643802e678433772f9cd61b09c450c9c3260cda0321ae9e2d0cdc6d21af9e010c9df3a76f86c27c143231fea1d909bc01209b831b1eea7e63d742ef0bd801e07c99c9017c05e16785927de41bf06f9baa6ff86d26eb42db0c887ca8974103040811653f4223007800e045822258742735b2800e67342233de979507cc01e0038116285ab6a58840c767596aa08e817a03198522219379031c23a05e82d25aa8346031865620d8882643a21e46281f2933a3d606281a2382a321031d6aa968901a40080c64de99d5031d6aa0d182725aa815e0dd80c502aca52021804662c96aa007818a02a99d23aba7fe0a5822257182be84a9e1a8648099088c08606496aa8c1914607c8d36088817a0d18a8253fa3ba1e8a4ce20d8dd2))) (q (q (ReplayFast.packedGroup 6 0x68a6a003804254f967201eca764b9406f0f780f5016ca6a22b8a82819404b0bf8d620128012195858e08783f63bc84ca0f3801e1e4879a4f18152016808e01e9062416903641ca10201b86ae1b1841e024407b054807a1ab86c60208092840907a47180968529e2a78980067764097808a026329a125024ddea8529fcd020ccba107903e40c918641da1020208d2a3148cea12d9f91020ddee8529fd101ec06e01e88da15a8081023cd6205a8942265802603540830209f367b68ca212d8c5234a40836a89ed2328a12501edece6a89f2d01bc1527bb9ec67bd8d7e33a84b641891c634c8d2a25c8ca205a9ee9016ce26012c01219580f20bf93c60074007329a12646f91c2416903201b80068ed40130208656004804a01e816e052805a00c821e0a4888a1a6829667580522cc920a0ce407b4f1819d016cd620fd80820048059012c08200483f60128d62016c7a6009844d012c48a29a8b6a308808200486560fd8a760168e2e0af940655b808e2a0818e012816e0b893c629480b62ca809234182c9016ca6a0258b6a3088082004865600c83f63bc8d6210b87a61df8e462948a821138dfe37d802a2a78eca1e48f0e11b81a6395805a0118282007817604cab3630fa901016c58e8cd807a007805902dc08200483f613193c6137848235380931958e462a0860200a801e05d4083024848a02040930248b6a00484fe1d38656300a0fe29da65ea5c8e261e48f7e11b861a0eb8615020c0b6004874e02580922da84fe13b83ce0fd849e195858e00c8ef2358842e1e4877e3c382be11b86f6033805a2a0828205d8029016c05a230814e051813e0208ca229540cf01180ce8cd40b70248b6a00484fe0f383f6127801e35887920118f0e3d0a3361bd80cd02cca8200a40a30108239024c01213f83ce1d38792358803208783f6006829222288f2040801e0a2804667583e65d980c60b4811e29f99a24f481d21a688360288026034407b4f180cd011c89e4f180b2065403300c8ecea778086006821e0fd809201192c21a983d60be8086007ab6a02d87920af81aa05680ee07b807a74a86b274440ef06a821e29c809629f80ee0038186a499e8103bc1c205599d502dc7d21bd841603c4047021a192067403300c81c600380865b540330718b722d880860878032ac38a423ca80b500cc032ada81bd00cc04600c40b700687fa02d997900cc0320718b6200396cd00ce9fa0718b7a021821e00c801a2038a720fb81ee01e81864739d2500ce476374a9fa0718b722de8b2e087808600ca19200680b703b87fa02d996900cc01a07281ce67a985e67b80325dc41cf2fa80b608d95d5072d926647aafe64541c72de8b622cb808608781be86481c357199d6674abf664341bf021819d000c4ca00041af67595c64de976506ae7a200740b702d86ce4f4419f0078019000c0020b0419b0008205034c00203440cf00080cd065c00214f418700083c1060c0020de417f00081c505dc0020604133000813105bc0021444167000905d058c0024ac415b000a591054c002386414f000a039051c0027d8413f000a03504ec0027854117000a015043c00276d41070009b0103ec00271c40f70009e4103cc0021d740eb0009c49038c00277540cb0009d8d029c002804409f0009de1026c002803408b0009fc5020c002700407f0009ee101cc00278340670009f59018c002750405f2db833d00ac02a077945d013d9a653b9752663a36e56d403f18c97a900dc0628ed400b000800900bc00212c402b0039475002ca82002401f6b5870a013401b0008009004c00200582e60874003004830a0004013017801200682f600d824e499401b07683a6004c012026836d004c03e006805e124801e0048792088802a02982f613a819205ea1922d180f100ac01e07280130078012157801e004822200f801a017849239180da3808a1613a819205e818a5718b460d181ba8294013007830a0f9803e004801a0178492391856200b86a60f58dfa37c806629c8a620bd81ee5fb83e207c802aa7580ae74440670c2809e00b801e0f98012006805e13880660fd85629b982f61e687ba07c81e202b82be0da9d81017c05e045817a0e98071017c07200b809e0178072004802e0f586a63b3879201f809a0c2801a13880721e4802e3b380121a983d60278836011a476374807e00783e600f808202281ee0f19485022c072004802e0f587921a9809e20d804691d8dd23b3807e020975629f8a7203eaafe5d440832fc85621fd8346a92957256e81ba91c839101fc01e00480465a89606591858a54c81ba2d28b8d01cc1da0bd8072293803501cc03e01c830a00781da0bda19213a81f22858e46380810600684e201f8a7e29c813a66c407f00f801e0fa808a53f40731238019017c8a60bd403f121801b006802e076801b0c291ce0c2800200f8066004801e140801a0b785661e5831e0cc832a28582f600392669409dc20178aa60a8819201f808201c80ea47a99b2) (ReplayFast.packedGroup 6 0x2f939e300a29e08395c5004c00600480b1002c01600380366758a8200a800a004c01600380366758a6a66c8a52062817aa6a82f2446ab6e29d939d002c0160038036675802a0028c02674803a005800e00d99d629a99b2294818a05780220138812042400b005800e00d99d60068a6a66c8a52062802a057838a064823a8a78a7657180be2d580e6002910a67488fa356827a00483168bf8626441911644b8f9603fa4869f5935e6148dd2068a39e64340132d680e626b8d2600491363f3912292189da0868dd242f401b00180160038a7600c4017005817a006823a0098a7600140175aa802e005967e00d96d60218a5229d819206280be07980b1006c01e5aa401700596aa864802d005d6aa005a88e00b4017005817a5a383565aa965e0018a5229a818a5af8a761c480bd005c0165aa8006010abb608e4017005802a00f8019005d6aa005823a01181fa01083e9011c0460064017006801605e80470f48005005c01a005803f0f68005005c3860fa803e5a396aa2948a6a06280165af403f0c3801a00d96d60f683d2021802a05e8192294818a079803900dcc32001402f08e801f0108005006c0065aa80a200f83de2a083e5005ca8200a81b2355902244ea7d600e401389b908e90d8305001c01600180de6754007014801600180129409dc2864803600a801a676990e2d197da0128a4267181e629880bd006c006004a50200d97664f88166229a41a00b8e023bf811a9f940130488016011805265480525d9803600a80160d5801a57182d228581222fca546004829a02f401b0068786007405300580dd00dc016285800e675801600180529409dc200d805e285800e04b8191014c00600d805e0058a1600381920488bae2d1817a049995100dc016285800e0648036001401700580070a499d62228052001802a018829215780c61e48101001c056001406322280520fa40572d08062286855e222829201497665f5877e0154063157878a0004037864806209096aa654803603097663bc8772a239dc221b81ad018c0625628035018d6aa6548352a23976601899b229a99d62d18bf291e8065018d7662a096aa2ff99d62d18061019d9529f39851018e9b2462918e614912e06ea93a8efa45e282405f29f8025016c18205f404f5aa99b200295c5012c1920ea8f7a66c403f29d802500eca7602f40330099766009803a3d08a8200a8a6a00c808602f834609082f266b81e663e8ee61da9c7900eca5200c802602f803a2a083de5d9818a00a8a6a084808600f8272079877a640403f00a8a6a00f99b100eca820099766294818a00a803229a821202180be00e99ce00f99ad00ec0be252803200a834629a821200981e68db803a93488ce8b3803e03682ce09e805e0aa403b00a8a5229a80be01398fa8ae8ee600e403f057a9aa23f811100cc02602f8a6a5a58a525a689ae252960602196a62a0945ea1181e6450967640aa192a2396829389645009c0320128a5229a802602180be67699b20628b4e305894a00f99d24e78136374a43a6438ec201695c60f4834e4b18a8205c96564a694fd016ca8a0b5a3ae1bb403f294818a02199da02a83f63008a8228b82a68a794fe643985264b95c500cd6aa009c04a02f800e009967e562803e51d4027003802602f804a016953a294818a29a96be4b5803220e8ec20b580622a09476039956222682163f98b9e2e6965e42c83220a981f5018c0be2528c165af8b4e5b3a9262a292564578ef692b405b294818a29a96be0f4834e2a0a0fe06894765b39172036812a3f5403f22c800e294a88e90e85ea062965e374803e54e404b00d800e0098ef228540470148a1500cc04a0118032009800e02f96d60ba94760c3800e638953a059866e5588fe6428835a940965d012c0323de8025011c032003968d00cc03253f99520ba803500cc0be654803263880370dd99d500cc1fa53380328648a523ec81a2571990e579818900ceb6a064402700396da005c78a00c40130b4a5ea933400b0a38109001ca7e02f40030048d62012801a29a80160008a8200d400300486560128792000807e00680162da8d6208783f61278f0e001802629d845e11684a22a080b9001c2be105809e1ae8089000c04a006877e0058b6a29a8d62004821e0fd8ef200080061ae806a2a0803612783ce3c3800aa9f84160118f41002c58e0298ca68ed903e40c918641d8a06849a17a01981161828099001c0023588656012801a29480162da8a6a308801200c83f63bc800a00a806200d849e13283ce3c382ba0118f3600182be22b805a2b0a0fe0668a762f897ee0e78175001c00601c4037195816203c8e4605f85f601d40070018e2604e4007329800684980e247084d640c803603a40633df83de032400b0128009000cd62195804a0068a520058b6a29a801200c83f601e8162054800203e849e4f181423c38f362a08106308802a01b820201880f630f9f9901ec01a29a8032087805a043808201e80ad020c10e)) (ReplayFast.packedGroup 2 0x600e8016003800a001801a0048a8208e8a52062801e614865600080266748a6a66c802a057822a0088812013402729a8b6a300a6aa3a78a760ac91e21c8a952016401f0038a6a66c8a8200a815e06da83a44c91424478fdaadb8a76))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3285:=zl 63 0 [62,61,59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  intro h16 h62 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31040 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [41,62] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1522,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1522,Z1522⟩,⟨bk109.2.2.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 34 5 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1101,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1743,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1743,Z1743⟩,⟨bk113.2.1.2.2.1,(zp false [5,33,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z356,(zb 57 4 (by decide)),Z356,Z356⟩,⟨Z1190,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1994,(zp true [35,47,59] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u120 Z2821 120),(zp false [9,24,53] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z565,(zp true [14,59] [16] 0 0 (by decide)),Z565,Z565⟩,⟨(R u92 Z1345 92),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u92 Z3082 92),(zp false [17,24,30] [] 0 0 (by decide)),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z934,(zp true [7,11,28] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1575,(zp true [22,28,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u104 Z2479 104),(zp false [5,9,20] [] 0 0 (by decide)),(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1124,(zp true [11,14,22] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1782,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1782,Z1782⟩,⟨(R u120 (R u84 Z2661 84) 120),(zp false [6,17,29] [] 0 0 (by decide)),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u104 Z392 104),(zp true [7,11] [32] 0 1 (by decide)),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1225 u56 56),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u120 (R u104 Z2078 104) 120),(zp true [38,47,59] [] 0 0 (by decide)),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 (R u104 Z2885 104) 120),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨Z618,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R Z1383 u28 28),(zp true [14,28,59] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3216 64),(zp false [18,20,29] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1025 84),(zp true [7,14,26] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1591,(zp true [22,47,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z285,(zb 44 5 (by decide)),Z285,Z285⟩,⟨Z1145,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1145,Z1145⟩,⟨Z1852,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1852,Z1852⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z466,(zp true [11,28] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1281,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1281,Z1281⟩,⟨(R u120 (R u104 Z2095 104) 120),(zp false [3,20] [40] 1 0 (by decide)),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R Z2968 u62 62),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z697 u16 16),(zp true [28,35] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1449 92),(zp true [14,38,59] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3317,(zp false [20,23,29] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1070,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z1070,Z1070⟩,⟨(R Z1621 u96 96),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z329,(zb 51 1 (by decide)),Z329,Z329⟩,⟨Z1161,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1161,Z1161⟩,⟨Z1939,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨(R u120 Z2773 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z509,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z509,Z509⟩,⟨Z1317,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2200,(zp false [9,20] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z774,(zp true [35,37] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1495,(zp true [21,25,59] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3375,(zp false [20,54,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 5 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1531,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z189,(zb 35 3 (by decide)),Z189,Z189⟩,⟨Z1105,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z1755,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zb 59 2 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1195,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨(R Z2018 u40 40),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2828,(zp false [9,29,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1349 92),(zp true [14,25,28] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3105,(zp false [17,29,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 4 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z960 u20 20),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1579,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z256,(zb 41 3 (by decide)),Z256,Z256⟩,⟨Z1129,(zp true [11,14,37] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨bk43.1.1.2.2.2.1,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u120 (R u84 Z2667 84) 120),(zp false [6,20,29] [] 0 0 (by decide)),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u104 Z398 104),(zp true [7,14] [32] 0 1 (by decide)),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u120 Z1231 120),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1388 92),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3250,(zp false [18,23,51] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1031 84),(zp true [7,14,62] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1609,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1609,Z1609⟩,⟨(R u113 Z2521 113),(zp false [5,18,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,(zb 47 2 (by decide)),Z296,Z296⟩,⟨Z1149,(zp true [11,25,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z1862 u40 40),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z475,(zp true [11,37] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1293,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,17] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2982,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u84 Z1459 84) 92),(zp true [14,47,59] [] 0 0 (by decide)),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨bk45.2.1.1.2.2.1,(zp false [3,5,24] [] 0 0 (by decide)),bk45.2.1.1.2.2.1,bk45.2.1.1.2.2.1⟩,⟨Z3325,(zp false [20,23,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1083,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1083,Z1083⟩,⟨(R u64 Z1629 64),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.2.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z335,(zb 51 5 (by decide)),Z335,Z335⟩,⟨Z1166,(zp true [11,37,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R Z1965 u40 40),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2787,(zp false [9,20,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1327,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2204,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2204,Z2204⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z810,(zp true [37,41] [16] 1 0 (by decide)),Z810,Z810⟩,⟨Z1503,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3395,(zp false [23,24,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 3 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z907 u20 20),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,6,9] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1109,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨Z1772,(zp true [26,38,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2626,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z381,(m.conC 0 (by decide)),Z381,Z381⟩,⟨Z1199,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1199,Z1199⟩,⟨(R u104 Z2028 104),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2839,(zp false [9,30,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u92 Z597 92),(zp true [21,28] [16] 1 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1353,(zp true [14,26,28] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 2 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u84 Z972 84),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1583,(zp true [22,37,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z263,(zb 42 1 (by decide)),Z263,Z263⟩,⟨Z1136,(zp true [11,21,28] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 (R u84 Z2672 84) 120),(zp false [6,24,29] [] 0 0 (by decide)),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,35] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,35] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1393 92),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3261 u128 128),(zp false [18,29,30] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1038 84),(zp true [7,21,59] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1613,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1613,Z1613⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 47 5 (by decide)),Z300,Z300⟩,⟨Z1153,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1153,Z1153⟩,⟨(R u104 Z1875 104),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z489,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1304,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2992,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2992,Z2992⟩⟩,⟨⟨Z753,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z753,Z753⟩,⟨Z1477,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3337,(zp false [20,29,30] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z152,(zb 31 5 (by decide)),Z152,Z152⟩,⟨Z1093,(zp true [7,28,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1678,(zp true [26,28,37] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.1.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z347,(zb 53 4 (by decide)),Z347,Z347⟩,⟨Z1178,(zp true [11,41,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u104 Z1972 104),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R Z2809 u56 56),(zp false [9,23,29] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1335 92),(zp true [14,21,25] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1514,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1514,Z1514⟩,⟨(R u109 Z2328 109),(zp false [3,20,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(zp false [23,29,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u84 Z922 84),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp true [22,26,59] [] 0 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2435,(zp false [5,6,29] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1113,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1778,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨(R (R Z2653 u20 20) u56 56),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z385,(m.conC 6 (by decide)),Z385,Z385⟩,⟨Z1209,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z2038,(zp true [37,59,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 (R u104 Z2876 104) 120),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [22,28] [32] 0 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1372,(zp true [14,26,59] [] 0 0 (by decide)),Z1372,Z1372⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1018 84),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1587,(zp true [22,38,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z270,(zb 42 5 (by decide)),Z270,Z270⟩,⟨Z1141,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1141,Z1141⟩,⟨Z1837,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1837,Z1837⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1255,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2949,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1442 92),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [29,53] [46] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3271 64),(zp false [18,29,54] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 28 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1063,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨Z1617,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1617,Z1617⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z309,(zb 48 3 (by decide)),Z309,Z309⟩,⟨Z1157,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨bk45.1.2.1.1.2.1,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z505,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1313,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨Z2177,(zp false [6,20] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R Z2997 u126 126),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z764,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),Z764,Z764⟩,⟨Z1490,(zp true [21,25,35] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3355,(zp false [20,29,54] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 33 2 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1097,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z351,(zb 54 5 (by decide)),Z351,Z351⟩,⟨Z1186,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨(R u104 Z1983 104),(zp true [35,41,47] [] 0 0 (by decide)),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u120 Z2815 120),(zp false [9,23,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1340,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1340,Z1340⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3052,(zp false [17,23,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1518,(zp true [21,37,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3436,(zp false [23,30,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [47,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1525,(zp true [21,41,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 35 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1102,(zp true [7,35,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1744,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1744,Z1744⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z359,(zb 57 5 (by decide)),Z359,Z359⟩,⟨Z1191,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1191,Z1191⟩,⟨Z1996,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨(R u120 Z2822 120),(zp false [9,24,57] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [14,59] [32] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(zp true [14,22,59] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,29] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u92 Z3093 92),(zp false [17,24,53] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z936,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z1576,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1576,Z1576⟩,⟨(R Z2484 u128 128),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z244,(zb 41 0 (by decide)),Z244,Z244⟩,⟨Z1126,(zp true [11,14,25] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1784,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨Z2662,(zp false [6,17,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u104 Z394 104),(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u104 Z2080 104),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [22,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1384 u28 28),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3220 64),(zp false [18,20,51] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1592,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z289,(m.conC 4 (by decide)),Z289,Z289⟩,⟨Z1146,(zp true [11,25,26] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1853,(zp true [28,59,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z470,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z470,Z470⟩,⟨Z1284,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R u104 Z2097 104),(zp false [3,30] [40] 0 0 (by decide)),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2971 u62 62),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z724,(zp true [28,37] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨bk45.1.2.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3321,(zp false [20,23,33] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 30 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1072,(zp true [7,25,59] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R Z1623 u96 96),(zp true [25,38,41] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z331,(zb 51 2 (by decide)),Z331,Z331⟩,⟨Z1163,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1163,Z1163⟩,⟨Z1943,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2776 120),(zp false [9,18,24] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1324,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1324,Z1324⟩,⟨Z2201,(zp false [9,29] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z775,(zp true [35,41] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1496,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1496,Z1496⟩,⟨bk109.2.1.1.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3376,(zp false [23,24,29] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z883,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1533,(zp true [22,25,35] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z194,(zb 35 5 (by decide)),Z194,Z194⟩,⟨Z1106,(zp true [7,38,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1756,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,9,17] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(m.conC 8 (by decide)),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1196,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨(R Z2020 u40 40),(zp true [37,38,59] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2830,(zp false [9,29,54] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [21,25] [16] 1 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1350,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1350,Z1350⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 5 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u84 Z967 84),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1580,Z1580⟩,⟨(R u49 Z2505 49),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,(zb 41 4 (by decide)),Z258,Z258⟩,⟨Z1130,(zp true [11,14,38] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk43.1.2.1.1.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨Z2668,(zp false [6,23,29] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R u104 Z399 104),(zp true [7,26] [32] 0 1 (by decide)),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u104 Z2084 104),(zp true [41,47,59] [] 0 0 (by decide)),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [25,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1390 92),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.2.1.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3252,(zp false [18,23,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1032 84) 92),(zp true [7,21,22] [] 0 0 (by decide)),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1610,(zp true [25,28,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2522,(zp false [5,18,33] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),(zb 47 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1150,(zp true [11,25,37] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u104 Z1864 104),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z478,(zp true [11,41] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1299,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1299,Z1299⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2986,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1462 92) u96 96),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk45.1.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3326,(zp false [20,23,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,(zb 31 2 (by decide)),Z139,Z139⟩,⟨Z1089,(zp true [7,26,59] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u64 Z1634 64),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z340,(zb 53 0 (by decide)),Z340,Z340⟩,⟨Z1167,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1966 u40 40),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2801,(zp false [9,20,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1330 u28 28),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2205,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2205,Z2205⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z812,(zp true [37,41] [32] 0 1 (by decide)),Z812,Z812⟩,⟨Z1506,(zp true [21,28,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3397,(zp false [23,24,57] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 4 (by decide)),(zp false [24,33,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z908,(zp true [59,62] [16] 1 0 (by decide)),Z908,Z908⟩,⟨(R (R Z1567 u96 96) u126 126),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1110,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z1774,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1774,Z1774⟩,⟨Z2628,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z382,(m.conC 1 (by decide)),Z382,Z382⟩,⟨Z1201,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨(R u104 Z2029 104),(zp true [37,47,59] [] 0 0 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(zp false [9,33,51] [] 0 0 (by decide)),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z602,(zp true [21,28] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1358,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1358,Z1358⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z980,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1584,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z267,(zb 42 2 (by decide)),Z267,Z267⟩,⟨Z1138,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1138,Z1138⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,37,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 (R u84 Z2673 84) 120),(zp false [6,29,30] [] 0 0 (by decide)),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u120 Z1243 120),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u104 Z2088 104),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1403,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1403,Z1403⟩,⟨bk107.2.1.2.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3262 u128 128),(zp false [18,29,33] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1042,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1614,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1614,Z1614⟩,⟨bk49.1.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z304,(zb 48 0 (by decide)),Z304,Z304⟩,⟨Z1154,(zp true [11,26,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u104 Z1876 104),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2731,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1305,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1305,Z1305⟩,⟨Z2155,(zp false [5,30] [40] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2993 u126 126),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z755,(R (zp true [31,41] [32] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨Z1487,(zp true [21,22,38] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3339,(zp false [20,29,33] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,(m.conC 11 (by decide)),Z159,Z159⟩,⟨Z1094,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,28,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2575,(zp false [5,29,33] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z348,(zb 53 5 (by decide)),Z348,Z348⟩,⟨Z1182,(zp true [11,41,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R u104 Z1973 104),(zp true [35,37,59] [] 0 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R Z2810 u56 56),(zp false [9,23,30] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1336 92),(zp true [14,21,28] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(zp true [37,62] [16] 0 0 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1515,(zp true [21,35,37] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨Z2329,(zp false [3,20,30] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3432,(zp false [23,29,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 2 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u84 Z923 84),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1572,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [5,6,53] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1114,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1779,(zp true [26,41,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u104 Z386 104),(zb 62 3 (by decide)),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1215,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨Z2041,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2041,Z2041⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1378,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1378,Z1378⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,51,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 23 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1588,(zp true [22,41,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z273,(zb 44 0 (by decide)),Z273,Z273⟩,⟨Z1142,(zp true [11,22,38] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1840,(zp true [28,41,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(zp true [7,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1278,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1278,Z1278⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨Z2956,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2956,Z2956⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1443 92),(zp true [14,37,59] [] 0 0 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [18,51,54] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1064,(zp true [7,22,59] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1618,(zp true [25,35,41] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z310,(zb 48 4 (by decide)),Z310,Z310⟩,⟨Z1158,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2757 u56 56),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1314,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2178,(zp false [6,29] [40] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2998 u126 126),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z767,(R (R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u96 96) u126 126),Z767,Z767⟩,⟨Z1491,(zp true [21,25,37] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk109.1.2.2.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3357,(zp false [20,29,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 33 3 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1098,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,28,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z352,(m.conC 9 (by decide)),Z352,Z352⟩,⟨Z1187,(zp true [11,59,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u104 Z1984 104),(zp true [35,41,59] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 Z2817 120),(zp false [9,23,57] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1342,(zp true [14,21,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3063 64),(zp false [17,23,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1519,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk45.2.1.2.2.1,(zp false [3,23,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3437,(zp false [23,30,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 3 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1527,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1527,Z1527⟩,⟨bk109.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 35 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1103,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1103,Z1103⟩,⟨Z1749,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1749,Z1749⟩,⟨bk113.2.1.2.1.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z365,(m.conC 2 (by decide)),Z365,Z365⟩,⟨Z1192,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z2008,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2008,Z2008⟩,⟨(R u120 Z2823 120),(zp false [9,29,30] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [14,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1347 92),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.1.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u92 Z3094 92),(zp false [17,24,57] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1577,(zp true [22,28,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z247,(zb 41 1 (by decide)),Z247,Z247⟩,⟨Z1127,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1127,Z1127⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u84 Z2663 84),(zp false [6,17,57] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u104 Z395 104),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2893,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [25,59] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1385 u28 28),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.2.1.2,(zp false [23,29] [40] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3237,(zp false [18,20,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(zp true [7,14,59] [] 0 0 (by decide)),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1594,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1594,Z1594⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 47 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1147,(zp true [11,25,28] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨(R Z1858 u40 40),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z471,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z471,Z471⟩,⟨Z1286,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2975,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),(zp true [28,41] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u84 Z1454 84) 92),(zp true [14,38,62] [] 0 0 (by decide)),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨bk45.2.1.1.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3322,(zp false [20,23,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1076,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1076,Z1076⟩,⟨Z1624,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1624,Z1624⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z332,(zb 51 3 (by decide)),Z332,Z332⟩,⟨Z1164,(zp true [11,35,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1962,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨Z2779,(zp false [9,18,29] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1325,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2202,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z776,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨Z1497,(zp true [21,25,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3392,(zp false [23,24,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z904 u20 20),(zp true [47,62] [32] 0 1 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1536,(zp true [22,25,41] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,30,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1107,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨Z1768,(zp true [26,37,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zb 59 4 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1197,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨(R Z2021 u40 40),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2831,(zp false [9,29,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z592,(zp true [21,25] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1351,(zp true [14,25,59] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u84 Z969 84),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1581,(zp true [22,35,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z261,(zb 41 5 (by decide)),Z261,Z261⟩,⟨Z1131,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z1807,(zp true [28,35,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u84 Z2669 84),(zp false [6,23,30] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z400,(zp true [7,28] [32] 0 1 (by decide)),Z400,Z400⟩,⟨(R u120 Z1237 120),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1391 92),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.2.1.2.2,(zp false [23,57] [40] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3258 u128 128),(zp false [18,24,29] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z87,(zb 25 4 (by decide)),Z87,Z87⟩,⟨(R u92 (R u84 Z1033 84) 92),(zp true [7,21,25] [] 0 0 (by decide)),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1611,(zp true [25,28,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 47 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1151,(zp true [11,25,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u104 Z1870 104),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z480,(zp true [11,47] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1301,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1301,Z1301⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2987,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2987,Z2987⟩⟩,⟨⟨Z750,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z750,Z750⟩,⟨Z1466,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3327,(zp false [20,24,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,(zb 31 3 (by decide)),Z141,Z141⟩,⟨Z1090,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 Z1640 64),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z343,(zb 53 1 (by decide)),Z343,Z343⟩,⟨Z1168,(zp true [11,38,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z1967 u40 40),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2804,(zp false [9,20,33] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z821,(zp true [37,59] [16] 1 0 (by decide)),Z821,Z821⟩,⟨Z1507,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1507,Z1507⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3399,(zp false [23,29,30] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 5 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z920 84),(zp true [59,62] [32] 0 1 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 37 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1111,(zp true [7,59,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1775,(zp true [26,41,47] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u104 Z383 104),(m.conC 7 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1203,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1203,Z1203⟩,⟨(R u104 Z2032 104),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [9,33,54] [] 0 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u92 Z603 92),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1360,(zp true [14,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u107 Z2241 107),(zp false [20,24] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 22 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z988,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1585,(zp true [22,38,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z268,(zb 42 3 (by decide)),Z268,Z268⟩,⟨Z1139,(zp true [11,21,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u84 Z2674 84),(zp false [6,29,33] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2942,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z665 u78 78),(zp true [26,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1412,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk107.2.1.2.2.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3263,(zp false [18,29,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1044,(zp true [7,22,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1615,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z307,(zb 48 1 (by decide)),Z307,Z307⟩,⟨Z1155,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1155,Z1155⟩,⟨Z1887,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨Z2734,(zp false [9,17,18] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z500,(zp true [11,62] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1307,(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),Z1307,Z1307⟩,⟨Z2175,(zp false [5,33] [40] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R Z2994 u126 126),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z756,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z756,Z756⟩,⟨Z1488,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1488,Z1488⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3351,(zp false [20,29,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 33 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,28,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z349,(zb 54 2 (by decide)),Z349,Z349⟩,⟨Z1184,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1184,Z1184⟩,⟨(R u104 Z1981 104),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R Z2811 u56 56),(zp false [9,23,33] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,26] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1337 92),(zp true [14,21,41] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(zp true [37,62] [32] 0 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1516,(zp true [21,35,41] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3433,(zp false [23,29,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 4 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u84 Z925 84),(zp true [7,11,25] [] 0 0 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1573,(zp true [22,26,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u104 Z2472 104),(zp false [5,6,57] [] 0 0 (by decide)),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1115,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1780,(zp true [26,47,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u120 Z2659 120),(zp false [6,17,23] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z387,(zb 63 3 (by decide)),Z387,Z387⟩,⟨(R (R Z1223 u20 20) u56 56),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2048,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2048,Z2048⟩,⟨(R u120 Z2879 120),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u92 Z610 92),(zp true [22,37] [32] 0 1 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3211,(zp false [17,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1589,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,⟨bk113.1.1.2.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z276,(zb 44 1 (by decide)),Z276,Z276⟩,⟨Z1143,(zp true [11,22,41] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1841,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1841,Z1841⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z459,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z459,Z459⟩,⟨Z1279,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨(R u104 Z2093 104),(zp false [3,5] [40] 0 0 (by decide)),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2960,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z694 u16 16),(zp true [26,62] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨bk107.2.2.1.1.1,(zp false [29,54] [40] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3283 64),(zp false [18,54,57] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1065,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1065,Z1065⟩,⟨(R Z1619 u96 96),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z320,(zb 48 5 (by decide)),Z320,Z320⟩,⟨Z1159,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1159,Z1159⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2764 120),(zp false [9,17,30] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1315,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2197,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2197,Z2197⟩,⟨Z2999,(zp false [17,18,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z772,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),Z772,Z772⟩,⟨Z1493,(zp true [21,25,38] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3372,(zp false [20,51,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 33 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1099,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1731,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk49.2.1.1.1.1,(zp false [5,30,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z353,(zb 57 0 (by decide)),Z353,Z353⟩,⟨Z1188,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1188,Z1188⟩,⟨(R u104 Z1985 104),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2818 120),(zp false [9,24,29] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1343,(zp true [14,22,26] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(zp false [17,23] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3076 u28 28),(zp false [17,23,57] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1520,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1520,Z1520⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3439,(zp false [23,33,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 13 4 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1530,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1530,Z1530⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u84 Z187 84),(zb 35 2 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1104,(zp true [7,37,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1754,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zb 59 0 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨(R Z2017 u40 40),(zp true [35,59,62] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2827,(zp false [9,29,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1348 92),(zp true [14,22,62] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,51] [40] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3099 u128 128),(zp false [17,29,30] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z35⟩,⟨(R Z959 u20 20),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1578,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z249,(zb 41 2 (by decide)),Z249,Z249⟩,⟨Z1128,(zp true [11,14,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u120 Z2665 120),(zp false [6,18,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u104 Z397 104),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u84 Z1228 84),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 Z2082 104),(zp true [38,59,62] [] 0 0 (by decide)),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1387 92),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3248,(zp false [18,23,29] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1596,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1596,Z1596⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 47 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1148,Z1148⟩,⟨(R Z1859 u40 40),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z472,(zp true [11,35] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1287,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1287,Z1287⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,17] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2976,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),(zp true [28,59] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1455 92),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3324,(zp false [20,23,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1077,(zp true [7,26,28] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1627,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1627,Z1627⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z334,(zb 51 4 (by decide)),Z334,Z334⟩,⟨Z1165,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨(R Z1964 u40 40),(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2785 u126 126),(zp false [9,18,57] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z512,Z512⟩,⟨Z1326,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1326,Z1326⟩,⟨Z2203,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2203,Z2203⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,20,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z808,(zp true [35,62] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1501,(zp true [21,26,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3394,(zp false [23,24,33] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 2 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z906 u20 20),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1550,(zp true [22,25,59] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1108,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1771,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1771,Z1771⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z380,(zb 59 5 (by decide)),Z380,Z380⟩,⟨Z1198,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨Z2022,(zp true [37,38,62] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2833,(zp false [9,30,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z594 92),(zp true [21,26] [16] 1 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1352,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u84 Z971 84),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1582,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z262,(zb 42 0 (by decide)),Z262,Z262⟩,⟨Z1135,(zp true [11,21,25] [] 0 0 (by decide)),Z1135,Z1135⟩,⟨bk107.1.1.2.1.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2671 120),(zp false [6,23,33] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u84 Z1239 84),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2086 104),(zp true [41,47,62] [] 0 0 (by decide)),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1392 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [23,57] [46] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3260 u128 128),(zp false [18,24,57] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(zb 25 5 (by decide)),Z88,Z88⟩,⟨(R u92 (R u84 Z1035 84) 92),(zp true [7,21,38] [] 0 0 (by decide)),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1612,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1612,Z1612⟩,⟨bk49.1.2.2.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 10 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1152,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨(R u104 Z1874 104),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z484,(zp true [11,59] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1302,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1302,Z1302⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2988,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2988,Z2988⟩⟩,⟨⟨Z752,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z752,Z752⟩,⟨Z1467,(zp true [14,59,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3328,(zp false [20,24,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,(zb 31 4 (by decide)),Z146,Z146⟩,⟨Z1091,(zp true [7,26,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,24,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z346,(zb 53 2 (by decide)),Z346,Z346⟩,⟨Z1172,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1172,Z1172⟩,⟨(R Z1969 u40 40),(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2807,(zp false [9,23,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1334 92),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z824 u78 78) u96 96),(zp true [37,59] [32] 0 1 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1513,(zp true [21,28,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3417,(zp false [23,29,33] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u84 Z921 84),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp true [22,26,47] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,6,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1112,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1777,(zp true [26,41,59] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨(R (R Z2651 u20 20) u56 56),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z384,(zb 62 0 (by decide)),Z384,Z384⟩,⟨Z1204,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2035,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2035,Z2035⟩,⟨(R u120 Z2873 120),(zp false [9,53,57] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [22,26] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1371,(zp true [14,26,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2242,(zp false [20,29] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,33,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 22 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1586,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1586,Z1586⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z269,(zb 42 4 (by decide)),Z269,Z269⟩,⟨Z1140,(zp true [11,22,25] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1833,(zp true [28,38,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2681,(zp false [6,29,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1254,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨(R u104 Z2090 104),(zp true [47,59,62] [] 0 0 (by decide)),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2946,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z688,(zp true [26,47] [16] 1 0 (by decide)),Z688,Z688⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp true [14,35,59] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u64 Z3270 64),(zp false [18,29,53] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 26 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1056,(zp true [7,22,28] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1616,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1616,Z1616⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(zb 48 2 (by decide)),Z308,Z308⟩,⟨Z1156,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1156,Z1156⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [9,17,23] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z501,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z501,Z501⟩,⟨Z1312,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2176,(zp false [5,53] [40] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z2995 u126 126),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z758,(R (R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u96 96) u126 126),Z758,Z758⟩,⟨Z1489,(zp true [21,25,28] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u45 Z2312 45),(zp false [3,9,24] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,(zp false [20,29,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 33 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1096,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,28,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z350,(m.conC 3 (by decide)),Z350,Z350⟩,⟨Z1185,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1185,Z1185⟩,⟨(R u104 Z1982 104),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2812 u56 56),(zp false [9,23,51] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1339,(zp true [14,21,59] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk43.2.1.1.1.2.2,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3047,(zp false [17,23,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z828 u96 96),(zp true [37,62] [32] 0 1 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1517,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk45.2.2.1.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3434,(zp false [23,29,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 5 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z927,(zp true [7,11,26] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1574,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨(R u104 Z2476 104),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1123,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1123,Z1123⟩,⟨Z1781,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨(R u120 Z2660 120),(zp false [6,17,24] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u104 Z388 104),(zp true [59] [16,32] 0 1 (by decide)),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u104 Z2077 104),(zp true [38,41,62] [] 0 0 (by decide)),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z613,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨(R Z1382 u28 28),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3213 64),(zp false [18,20,24] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(zp true [7,14,22] [] 0 0 (by decide)),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1590,(zp true [22,41,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z283,(zb 44 2 (by decide)),Z283,Z283⟩,⟨Z1144,(zp true [11,22,59] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1847,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1847,Z1847⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z460,(zp true [11,14] [32] 0 1 (by decide)),Z460,Z460⟩,⟨Z1280,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1280,Z1280⟩,⟨(R u120 (R u104 Z2094 104) 120),(zp false [3,17] [40] 1 0 (by decide)),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2962,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u84 Z1448 84) 92),(zp true [14,38,47] [] 0 0 (by decide)),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2294,(zp false [29,54] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),(zp false [20,23,24] [] 0 0 (by decide)),(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1067,(zp true [7,22,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R Z1620 u96 96),(zp true [25,37,59] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk113.1.2.2.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z328,(zb 51 0 (by decide)),Z328,Z328⟩,⟨Z1160,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2772 120),(zp false [9,17,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1316,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1316,Z1316⟩,⟨Z2199,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2199,Z2199⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,18,29] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z773,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z773,Z773⟩,⟨Z1494,(zp true [21,25,41] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3373,(zp false [20,51,57] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z178,(zb 33 5 (by decide)),Z178,Z178⟩,⟨Z1100,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1100,Z1100⟩,⟨Z1742,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z354,(zb 57 3 (by decide)),Z354,Z354⟩,⟨Z1189,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z1988,(zp true [35,41,62] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u120 Z2820 120),(zp false [9,24,30] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z559,(zp true [14,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u92 Z1344 92),(zp true [14,22,28] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3080,(zp false [17,24,29] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1521,(zp true [21,41,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.2.1.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3451,(zp false [23,51,54] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
