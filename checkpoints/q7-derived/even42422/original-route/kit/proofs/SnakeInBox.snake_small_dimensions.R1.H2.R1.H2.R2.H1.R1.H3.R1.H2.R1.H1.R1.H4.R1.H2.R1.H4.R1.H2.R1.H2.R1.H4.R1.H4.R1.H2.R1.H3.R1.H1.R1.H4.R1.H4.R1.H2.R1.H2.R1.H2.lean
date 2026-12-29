import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s28147 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 27431573568) (lf 3589) (lf 3589)) (node (lf 20630349563916) (lf 14523737072652) (lf 20630349563916) (lf 20630349563916)) (node (lf 29663817) (lf 8314938333350926) (lf 29663817) (lf 29663817)) (node (lf 17075377129684) (lf 8317831799152708) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 11279883) (lf 30104666136) (lf 11279883) (lf 11279883)) (node (lf 8668436843023510) (lf 16795916888106) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093705) (lf 14316510158890) (lf 59093705) (lf 59093705)) (lf 197891)) (node (node (lf 77335) (lf 8953897401511990) (lf 77335) (lf 77335)) (node (lf 35395) (lf 10188751906824) (lf 35395) (lf 35395)) (node (lf 54887) (lf 17617730436132) (lf 54887) (lf 54887)) (lf 198969)) (node (node (lf 25677872791) (lf 27701320776) (lf 25677872791) (lf 25677872791)) (node (lf 8247326714725514) (lf 21511567372) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65393381) (lf 8601227433662506) (lf 65393381) (lf 65393381)) (lf 219505))) (node (node (node (lf 68101) (lf 53560908) (lf 68101) (lf 68101)) (node (lf 62750351) (lf 16385203297294) (lf 62750351) (lf 62750351)) (node (lf 109141) (lf 8177087061991438) (lf 109141) (lf 109141)) (node (lf 127609) (lf 17624997095532) (lf 127609) (lf 127609))) (node (node (lf 73231) (lf 8738527338591262) (lf 73231) (lf 73231)) (node (lf 94873) (lf 28371355708) (lf 94873) (lf 94873)) (node (lf 113363) (lf 31180509244) (lf 113363) (lf 113363)) (lf 211217)) (node (node (lf 78361) (lf 14043767150650) (lf 78361) (lf 78361)) (node (lf 8036632798268098) (lf 8314800089090056) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124579) (lf 8315216432485414) (lf 124579) (lf 124579)) (lf 204101)) (node (node (lf 87715) (lf 33339535436) (lf 87715) (lf 87715)) (node (lf 28105345677) (lf 17614502906892) (lf 28105345677) (lf 28105345677)) (node (lf 61707947) (lf 17617735679032) (lf 61707947) (lf 61707947)) (lf 213919))) (node (node (node (lf 51714693) (lf 17488084270200) (lf 51714693) (lf 51714693)) (node (lf 64320179) (lf 31730778220) (lf 64320179) (lf 64320179)) (node (lf 60999) (lf 11427313110036) (lf 60999) (lf 60999)) (lf 128635)) (node (node (lf 21240329) (lf 17475986579486) (lf 21240329) (lf 21240329)) (node (lf 17070651) (lf 16383605267518) (lf 17070651) (lf 17070651)) (node (lf 24422989) (lf 34414346320) (lf 24422989) (lf 24422989)) (lf 220441)) (node (node (lf 15482395) (lf 17479744675898) (lf 15482395) (lf 15482395)) (node (lf 9816541705) (lf 13074970474504) (lf 9816541705) (lf 9816541705)) (node (lf 61196997) (lf 8317827772620838) (lf 61196997) (lf 61196997)) (lf 211285)) (node (node (lf 48057991) (lf 34146942036) (lf 48057991) (lf 48057991)) (node (lf 6020685853485732934) (lf 15961736378380) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12886153764588622) (lf 16244131530812) (lf 12886153764588622) (lf 12886153764588622)) (lf 51195928))) (node (node (node (lf 6977933276680327) (lf 39878680) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8470687271) (lf 29974100006) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 12666437398564) (lf 126615) (lf 126615)) (lf 34560931519)) (node (node (lf 18969802318852) (lf 47743030) (lf 18969802318852) (lf 18969802318852)) (node (lf 25684700831) (lf 34421718636) (lf 25684700831) (lf 25684700831)) (node (lf 12391577405141072) (lf 17615046071332) (lf 12391577405141072) (lf 12391577405141072)) (lf 207143)) (node (node (lf 58010253) (lf 17483234322496) (lf 58010253) (lf 58010253)) (node (lf 28104297097) (lf 8388192490790920) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 16378081343530) (lf 64872167) (lf 64872167)) (lf 197987)) (node (node (lf 87595) (lf 14522662278152) (lf 87595) (lf 87595)) (node (lf 13040393805) (lf 8390117173024780) (lf 13040393805) (lf 13040393805)) (node (lf 32303731) (lf 16799526607932) (lf 32303731) (lf 32303731)) (lf 47737891)))) (node (node (node (node (lf 69253) (lf 42786880) (lf 69253) (lf 69253)) (node (lf 97963) (lf 15349981412364) (lf 97963) (lf 97963)) (node (lf 30253883081) (lf 12663458394126) (lf 30253883081) (lf 30253883081)) (node (lf 31780407) (lf 17623375990852) (lf 31780407) (lf 31780407))) (node (node (lf 53287563) (lf 8953893374980120) (lf 53287563) (lf 53287563)) (node (lf 16255315481) (lf 16246163167282) (lf 16255315481) (lf 16255315481)) (node (lf 56988313) (lf 34404384810) (lf 56988313) (lf 56988313)) (lf 203659)) (node (node (lf 8138247) (lf 14593515618362) (lf 8138247) (lf 8138247)) (node (lf 100933) (lf 21510518792) (lf 100933) (lf 100933)) (node (lf 118501) (lf 17618535745572) (lf 118501) (lf 118501)) (lf 203071)) (node (node (lf 7824008820894862) (lf 28506630216) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 14651005453) (lf 5992632050796556) (lf 14651005453) (lf 14651005453)) (node (lf 120427) (lf 15966836652082) (lf 120427) (lf 120427)) (lf 202101))) (node (node (node (lf 18092549) (lf 15421642156067) (lf 18092549) (lf 18092549)) (node (lf 10770410849977362) (lf 14525349788692) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6128983214411523092) (lf 8319473818849294) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 13237654830231608)) (node (node (lf 9505144613639174) (lf 21235793950) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 95803) (lf 31197024316) (lf 95803) (lf 95803)) (node (lf 128735) (lf 15968461967422) (lf 128735) (lf 128735)) (lf 218385)) (node (node (lf 9857679021583380) (lf 27697650746) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8036632797480068) (lf 8314937528044552) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28627557) (lf 13078997006374) (lf 28627557) (lf 28627557)) (lf 213321)) (node (node (lf 84613) (lf 28508203086) (lf 84613) (lf 84613)) (node (lf 31867640517) (lf 7330050516997132) (lf 31867640517) (lf 31867640517)) (node (lf 29678181) (lf 8317830188539960) (lf 29678181) (lf 29678181)) (lf 215423))) (node (node (node (lf 69127) (lf 7047752515075096) (lf 69127) (lf 69127)) (node (lf 48581269) (lf 14522669618212) (lf 48581269) (lf 48581269)) (node (lf 111315) (lf 17615041877012) (lf 111315) (lf 111315)) (lf 66975419)) (node (node (lf 36528200712) (lf 7049680686969910) (lf 36528200712) (lf 36528200712)) (node (lf 8740697631) (lf 16246167885892) (lf 8740697631) (lf 8740697631)) (node (lf 58043085) (lf 34422210670) (lf 58043085) (lf 58043085)) (lf 217375)) (node (node (lf 95899) (lf 14595394670656) (lf 95899) (lf 95899)) (node (lf 10890807817) (lf 16236078462984) (lf 10890807817) (lf 10890807817)) (node (lf 62245541) (lf 17623904999462) (lf 62245541) (lf 62245541)) (lf 210263)) (node (node (lf 94887) (lf 33344778336) (lf 94887) (lf 94887)) (node (lf 6020685853350202382) (lf 7331424906542092) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62770895) (lf 15970863194172) (lf 62770895) (lf 62770895)) (lf 13770109259806))) (node (node (node (lf 19149321) (lf 13764325838872) (lf 19149321) (lf 19149321)) (node (lf 15986880039) (lf 34415135782) (lf 15986880039) (lf 15986880039)) (node (lf 31765077) (lf 16239850215460) (lf 31765077) (lf 31765077)) (lf 34291445439)) (node (node (lf 40184467) (lf 8739492632498230) (lf 40184467) (lf 40184467)) (node (lf 34275686047) (lf 5779876012365832) (lf 34275686047) (lf 34275686047)) (node (lf 24202299617360) (lf 8316178236731428) (lf 24202299617360) (lf 24202299617360)) (lf 203051)) (node (node (lf 29569922188) (lf 33317511232) (lf 29569922188) (lf 29569922188)) (node (lf 8177095005538440) (lf 17623360262152) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8671741968485542) (lf 8316591358901290) (lf 8671741968485542) (lf 8671741968485542)) (lf 199017)) (node (node (lf 16105366963338) (lf 14526151952392) (lf 16105366963338) (lf 16105366963338)) (node (lf 15187877449) (lf 21512091662) (lf 15187877449) (lf 15187877449)) (node (lf 64349875) (lf 8176268870715454) (lf 64349875) (lf 64349875)) (lf 17480967322678)))) (node (node (node (node (lf 71303) (lf 34134096960) (lf 71303) (lf 71303)) (node (lf 85647) (lf 16246153205772) (lf 85647) (lf 85647)) (node (lf 30119664840) (lf 15962004813838) (lf 30119664840) (lf 30119664840)) (node (lf 65400551) (lf 17623379136592) (lf 65400551) (lf 65400551))) (node (node (lf 7118946179815563) (lf 7049402587835422) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10985779033828376) (lf 14526164535352) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 47643) (lf 24738035768) (lf 47643) (lf 47643)) (lf 207763)) (node (node (lf 40185479) (lf 48791610) (lf 40185479) (lf 40185479)) (node (lf 5840188786643076100) (lf 15964429144072) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117411) (lf 17620146364452) (lf 117411) (lf 117411)) (lf 213313)) (node (node (lf 59064985) (lf 34143796296) (lf 59064985) (lf 59064985)) (node (lf 5984586550283113484) (lf 6907425731921932) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32298539) (lf 17617734106162) (lf 32298539) (lf 32298539)) (lf 211321))) (node (node (node (lf 9710085) (lf 58820192) (lf 9710085) (lf 9710085)) (node (lf 49114803) (lf 16246155302932) (lf 49114803) (lf 49114803)) (node (lf 7755433910044820) (lf 11703824700436) (lf 7755433910044820) (lf 7755433910044820)) (lf 34559355625)) (node (node (lf 41754247) (lf 7472852006637598) (lf 41754247) (lf 41754247)) (node (lf 8471209515) (lf 31999188028) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 14319999819844) (lf 108187) (lf 108187)) (lf 199957)) (node (node (lf 21649238665) (lf 28502960186) (lf 21649238665) (lf 21649238665)) (node (lf 54366919) (lf 7330049980126216) (lf 54366919) (lf 54366919)) (node (lf 30726757) (lf 16240104994854) (lf 30726757) (lf 30726757)) (lf 212301)) (node (node (lf 20210784158726) (lf 54059086) (lf 20210784158726) (lf 20210784158726)) (node (lf 8318658068976836) (lf 17615039779852) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31871060172) (lf 17624178154552) (lf 31871060172) (lf 31871060172)) (lf 13421544225816))) (node (node (node (lf 10231303) (lf 7893826718952472) (lf 10231303) (lf 10231303)) (node (lf 24742807700) (lf 14527769911332) (lf 24742807700) (lf 24742807700)) (node (lf 111255) (lf 16237689075732) (lf 111255) (lf 111255)) (lf 130687)) (node (node (lf 13380115) (lf 8738530559816758) (lf 13380115) (lf 13380115)) (node (lf 17062723103) (lf 16795926849616) (lf 17062723103) (lf 17062723103)) (node (lf 48719) (lf 17614509198372) (lf 48719) (lf 48719)) (lf 199973)) (node (node (lf 49100435) (lf 53516352) (lf 49100435) (lf 49100435)) (node (lf 14114132489) (lf 6909211901459464) (lf 14114132489) (lf 14114132489)) (node (lf 8601235784829092) (lf 12667216490538) (lf 8601235784829092) (lf 8601235784829092)) (lf 207763)) (node (node (lf 84617) (lf 17488066179184) (lf 84617) (lf 84617)) (node (lf 32132931271) (lf 17618529454092) (lf 32132931271) (lf 32132931271)) (node (lf 15195757137) (lf 34414305340) (lf 15195757137) (lf 15195757137)) (lf 17068644167710))) (node (node (node (lf 52761223) (lf 8950869717981208) (lf 52761223) (lf 52761223)) (node (lf 5588619561984085014) (lf 14525355555882) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25473561) (lf 14315973287974) (lf 25473561) (lf 25473561)) (lf 9024755801373886)) (node (node (lf 78485) (lf 7895892329801782) (lf 78485) (lf 78485)) (node (lf 66944671) (lf 7327988395808776) (lf 66944671) (lf 66944671)) (node (lf 30255981217) (lf 14315683870756) (lf 30255981217) (lf 30255981217)) (lf 219437)) (node (node (lf 8463857167) (lf 17488066179136) (lf 8463857167) (lf 8463857167)) (node (lf 104011) (lf 5991120222297100) (lf 104011) (lf 104011)) (node (lf 6489413298765219912) (lf 8317003675764778) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 197999)) (node (node (lf 16012813) (lf 15352396292104) (lf 16012813) (lf 16012813)) (node (lf 29663823) (lf 16376747580430) (lf 29663823) (lf 29663823)) (node (lf 125557) (lf 8317830993846334) (lf 125557) (lf 125557)) (lf 15419384053818)))) (node (node (node (node (lf 83595) (lf 17069324955720) (lf 83595) (lf 83595)) (node (lf 122511) (lf 14522663851022) (lf 122511) (lf 122511)) (node (lf 109267) (lf 7331425174977550) (lf 109267) (lf 109267)) (node (lf 66973415) (lf 8390129521055848) (lf 66973415) (lf 66973415))) (node (node (lf 39437) (lf 12803045880862) (lf 39437) (lf 39437)) (node (lf 65368759) (lf 16383603694648) (lf 65368759) (lf 65368759)) (node (lf 63051) (lf 34408054840) (lf 63051) (lf 63051)) (lf 198921)) (node (node (lf 41758343) (lf 7895068232945722) (lf 41758343) (lf 41758343)) (node (lf 30789702341) (lf 11288263542792) (lf 30789702341) (lf 30789702341)) (node (lf 124651) (lf 8601226628356132) (lf 124651) (lf 124651)) (lf 220481)) (node (node (lf 22051) (lf 28507678796) (lf 22051) (lf 22051)) (node (lf 31863445189) (lf 8385169370662924) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 15967641958456) (lf 62248619) (lf 62248619)) (lf 219513))) (node (node (node (lf 39129733) (lf 99952) (lf 39129733) (lf 39129733)) (node (lf 63796915) (lf 28371402820) (lf 63796915) (lf 63796915)) (node (lf 45639) (lf 5851895635134484) (lf 45639) (lf 45639)) (lf 9024343486083256)) (node (node (lf 14177456166022) (lf 27690310686) (lf 14177456166022) (lf 14177456166022)) (node (lf 17205419664554) (lf 67223100) (lf 17205419664554) (lf 17205419664554)) (node (lf 8811378329097370) (lf 15970877886544) (lf 8811378329097370) (lf 8811378329097370)) (lf 213273)) (node (node (lf 7612489329617032) (lf 30113579066) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 54365831) (lf 12250336224264) (lf 54365831) (lf 54365831)) (node (lf 30722597) (lf 8316590822030374) (lf 30722597) (lf 30722597)) (lf 210255)) (node (node (lf 10351222038742022) (lf 8741145926484052) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8318657665534092) (lf 8316175015505932) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122479) (lf 16380765699132) (lf 122479) (lf 122479)) (lf 13770107686936))) (node (node (node (lf 52236935) (lf 25004373016) (lf 52236935) (lf 52236935)) (node (lf 32797444244) (lf 34418280484) (lf 32797444244) (lf 32797444244)) (node (lf 126687) (lf 17618531551252) (lf 126687) (lf 126687)) (lf 13449173378055230)) (node (node (lf 47001235) (lf 14180660314166) (lf 47001235) (lf 47001235)) (node (lf 17062194719) (lf 34420670056) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 7330053738222628) (lf 114383) (lf 114383)) (lf 197927)) (node (node (lf 40708749) (lf 54041664) (lf 40708749) (lf 40708749)) (node (lf 5912387943877871624) (lf 8316999112361992) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 13491852310570) (lf 27577895) (lf 27577895)) (lf 217441)) (node (node (lf 94857) (lf 15343269451784) (lf 94857) (lf 94857)) (node (lf 8389164252630158) (lf 8599299261767692) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25303962933328) (lf 34420609084) (lf 25303962933328) (lf 25303962933328)) (lf 13425310200886))) (node (node (node (lf 52769417) (lf 8740313239693336) (lf 52769417) (lf 52769417)) (node (lf 8668436978558118) (lf 15971283161130) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 59093717) (lf 12667242704938) (lf 59093717) (lf 59093717)) (lf 34560667872)) (node (node (lf 55915157) (lf 30112530486) (lf 55915157) (lf 55915157)) (node (lf 21998972991544) (lf 9776435043336) (lf 21998972991544) (lf 21998972991544)) (node (lf 7931769028452512) (lf 16789594470436) (lf 7931769028452512) (lf 7931769028452512)) (lf 205107)) (node (node (lf 10069198377858062) (lf 14045646198856) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 61709003) (lf 17611281669132) (lf 61709003) (lf 61709003)) (node (lf 33481412297) (lf 17620147937322) (lf 33481412297) (lf 33481412297)) (lf 213361)) (node (node (lf 28604965) (lf 34415120392) (lf 28604965) (lf 28604965)) (node (lf 25469517) (lf 7329638468569102) (lf 25469517) (lf 25469517)) (node (lf 65399539) (lf 8390123883911230) (lf 65399539) (lf 65399539)) (lf 48842298))))) (node (node (node (node (node (lf 5639) (lf 28496930880) (lf 5639) (lf 5639)) (node (lf 20630354285580) (lf 14524542382092) (lf 20630354285580) (lf 20630354285580)) (node (lf 29672017) (lf 11701385712654) (lf 29672017) (lf 29672017)) (node (lf 126583) (lf 8599306777960516) (lf 126583) (lf 126583))) (node (node (lf 37558923) (lf 8952244107526168) (lf 37558923) (lf 37558923)) (node (lf 94777) (lf 34415137834) (lf 94777) (lf 94777)) (node (lf 65389273) (lf 15965777612842) (lf 65389273) (lf 65389273)) (lf 199555)) (node (node (lf 8139287) (lf 34139077686) (lf 8139287) (lf 8139287)) (node (lf 101059) (lf 7328538151626760) (lf 101059) (lf 101059)) (node (lf 58983) (lf 7331840444631076) (lf 58983) (lf 58983)) (lf 205113)) (node (node (lf 7821947101064334) (lf 7895894745720904) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 105037) (lf 14315162738700) (lf 105037) (lf 105037)) (node (lf 61197001) (lf 17623906048042) (lf 61197001) (lf 61197001)) (lf 221553))) (node (node (node (lf 3412485) (lf 53577292) (lf 3412485) (lf 3412485)) (node (lf 16380781481102) (lf 14522128550932) (lf 16380781481102) (lf 16380781481102)) (node (lf 15725791765) (lf 8317824551395342) (lf 15725791765) (lf 15725791765)) (node (lf 16271594041) (lf 17624997619822) (lf 16271594041) (lf 16271594041))) (node (node (lf 8134155) (lf 25005945886) (lf 8134155) (lf 8134155)) (node (lf 127673) (lf 28374507580) (lf 127673) (lf 127673)) (node (lf 113355) (lf 31717382204) (lf 113355) (lf 113355)) (lf 213265)) (node (node (lf 7656974857) (lf 27429214266) (lf 7656974857) (lf 7656974857)) (node (lf 7473132551373956) (lf 17614233421832) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 100003) (lf 12254362756134) (lf 100003) (lf 100003)) (lf 206149)) (node (node (lf 91811) (lf 34144844876) (lf 91811) (lf 91811)) (node (lf 31867642573) (lf 6485625580573708) (lf 31867642573) (lf 31867642573)) (node (lf 8812479994762410) (lf 7331843128985656) (lf 8812479994762410) (lf 8812479994762410)) (lf 210303))) (node (node (node (lf 43330181) (lf 66668158) (lf 43330181) (lf 43330181)) (node (lf 47008405) (lf 31999213678) (lf 47008405) (lf 47008405)) (node (lf 36375) (lf 8174201649253396) (lf 36375) (lf 36375)) (lf 33355323)) (node (node (lf 36510898184) (lf 33327476766) (lf 36510898184) (lf 36510898184)) (node (lf 42429610554) (lf 34418293822) (lf 42429610554) (lf 42429610554)) (node (lf 59095765) (lf 16248977021032) (lf 59095765) (lf 59095765)) (lf 210207)) (node (node (lf 81563) (lf 33334816826) (lf 81563) (lf 81563)) (node (lf 14114132551) (lf 13487288907784) (lf 14114132551) (lf 14114132551)) (node (lf 61196965) (lf 8319477040074790) (lf 61196965) (lf 61196965)) (lf 212309)) (node (node (lf 48057991) (lf 17072526516320) (lf 48057991) (lf 48057991)) (node (lf 6020121941324106766) (lf 16236615333900) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969323) (lf 16381571008572) (lf 66969323) (lf 66969323)) (lf 17480959458328))) (node (node (node (lf 70153) (lf 7191376222523416) (lf 70153) (lf 70153)) (node (lf 8470687255) (lf 16240105006630) (lf 8470687255) (lf 8470687255)) (node (lf 8670640303869078) (lf 22053681188) (lf 8670640303869078) (lf 8670640303869078)) (lf 34560929519)) (node (node (lf 18977856170514) (lf 17479207780406) (lf 18977856170514) (lf 18977856170514)) (node (lf 34275686071) (lf 34422242926) (lf 34275686071) (lf 34275686071)) (node (lf 12391577405141072) (lf 12254094320676) (lf 12391577405141072) (lf 12391577405141072)) (lf 208167)) (node (node (lf 21515282572) (lf 30094180416) (lf 21515282572) (lf 21515282572)) (node (lf 31325522569) (lf 8599298724896776) (lf 31325522569) (lf 31325522569)) (node (lf 62770887) (lf 16790399776810) (lf 62770887) (lf 62770887)) (lf 200035)) (node (node (lf 10492234942923786) (lf 14524541333512) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 15187877453) (lf 17623898183692) (lf 15187877453) (lf 15187877453)) (node (lf 30729779) (lf 34422185020) (lf 30729779) (lf 30729779)) (lf 47793718)))) (node (node (node (node (lf 71301) (lf 51175488) (lf 71301) (lf 71301)) (node (lf 87695) (lf 14526153000972) (lf 87695) (lf 87695)) (node (lf 30253882057) (lf 13075775780878) (lf 30253882057) (lf 30253882057)) (node (lf 33353271) (lf 8390124689217604) (lf 33353271) (lf 33353271))) (node (node (lf 44899979) (lf 34131213336) (lf 44899979) (lf 44899979)) (node (lf 16257413657) (lf 34415141938) (lf 16257413657) (lf 16257413657)) (node (lf 65385113) (lf 23932729394) (lf 65385113) (lf 65385113)) (lf 204035)) (node (node (lf 14433815) (lf 15418152484922) (lf 14433815) (lf 14433815)) (node (lf 11428729413) (lf 13078211099656) (lf 11428729413) (lf 11428729413)) (node (lf 120549) (lf 8177090014781476) (lf 120549) (lf 120549)) (lf 205119)) (node (node (lf 7824008685366414) (lf 30117249096) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14649952781) (lf 6485213263710220) (lf 14649952781) (lf 14649952781)) (node (lf 29153899) (lf 16241715607602) (lf 29153899) (lf 29153899)) (lf 205173))) (node (node (node (lf 5511685) (lf 15421642156099) (lf 5511685) (lf 5511685)) (node (lf 10774259678340642) (lf 14526155098132) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 32940337861) (lf 8389842563551246) (lf 32940337861) (lf 32940337861)) (lf 13237654827085880)) (node (node (lf 41754251) (lf 17063668121630) (lf 41754251) (lf 41754251)) (node (lf 8471737907) (lf 31703737916) (lf 8471737907) (lf 8471737907)) (node (lf 114331) (lf 16243339876414) (lf 114331) (lf 114331)) (lf 220433)) (node (node (lf 9857679021583368) (lf 8951011720338490) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 101959) (lf 17614501858312) (lf 101959) (lf 101959)) (node (lf 30724709) (lf 13491315439654) (lf 30724709) (lf 30724709)) (lf 214345)) (node (node (lf 117413) (lf 15420841050190) (lf 117413) (lf 117413)) (node (lf 29715958413) (lf 8174475453420556) (lf 29715958413) (lf 29715958413)) (node (lf 29678157) (lf 17623372845112) (lf 29678157) (lf 29678157)) (lf 217471))) (node (node (node (lf 3936775) (lf 21246262296) (lf 3936775) (lf 3936775)) (node (lf 64320165) (lf 22033496100) (lf 64320165) (lf 64320165)) (node (lf 114393) (lf 13488899520532) (lf 114393) (lf 114393)) (lf 65922747)) (node (node (lf 36528199688) (lf 7190418176373814) (lf 36528199688) (lf 36528199688)) (node (lf 17062723131) (lf 34415151172) (lf 17062723131) (lf 17062723131)) (node (lf 113365) (lf 11429460593700) (lf 113365) (lf 113365)) (lf 218399)) (node (node (lf 41760403) (lf 52465728) (lf 41760403) (lf 41760403)) (node (lf 14116229701) (lf 16373517940744) (lf 14116229701) (lf 14116229701)) (node (lf 64342725) (lf 12254899627050) (lf 64342725) (lf 64342725)) (lf 213335)) (node (node (lf 85641) (lf 8953903038656608) (lf 85641) (lf 85641)) (node (lf 28105873095) (lf 8316587332369420) (lf 28105873095) (lf 28105873095)) (node (lf 66969295) (lf 16245742149692) (lf 66969295) (lf 66969295)) (lf 14594742986782))) (node (node (node (lf 9293625257364484) (lf 8739488605966360) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8470160935) (lf 14523744937002) (lf 8470160935) (lf 8470160935)) (node (lf 23374361) (lf 34402811940) (lf 23374361) (lf 23374361)) (lf 9024756340350174)) (node (node (lf 40184467) (lf 26891292726) (lf 40184467) (lf 40184467)) (node (lf 50163359) (lf 9638996088840) (lf 50163359) (lf 50163359)) (node (lf 34553051857) (lf 17616925126692) (lf 34553051857) (lf 34553051857)) (lf 204075)) (node (node (lf 29568346252) (lf 57408) (lf 29568346252) (lf 29568346252)) (node (lf 8177644761352328) (lf 8390116636153864) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 119401) (lf 17617732009002) (lf 119401) (lf 119401)) (lf 201065)) (node (node (lf 16012837) (lf 14311926571016) (lf 16012837) (lf 16012837)) (node (lf 21274185) (lf 14315163262990) (lf 21274185) (lf 21274185)) (node (lf 64874163) (lf 8317006360119358) (lf 64874163) (lf 64874163)) (lf 26221248570)))) (node (node (node (node (lf 75399) (lf 34142485568) (lf 75399) (lf 75399)) (node (lf 122535) (lf 16795909023756) (lf 122535) (lf 122535)) (node (lf 30119663816) (lf 16236883769358) (lf 30119663816) (lf 30119663816)) (node (lf 65400503) (lf 8390126299830352) (lf 65400503) (lf 65400503))) (node (node (lf 72205) (lf 8738252460682270) (lf 72205) (lf 72205)) (node (lf 21456597838872) (lf 14527775154232) (lf 21456597838872) (lf 21456597838872)) (node (lf 42571) (lf 13081438616632) (lf 42571) (lf 42571)) (lf 209815)) (node (node (lf 48050839) (lf 17479744651322) (lf 48050839) (lf 48050839)) (node (lf 5840189336398889988) (lf 16239307053064) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120551) (lf 8319476771639332) (lf 120551) (lf 120551)) (lf 215361)) (node (node (lf 30107057304) (lf 7895482965728332) (lf 30107057304) (lf 30107057304)) (node (lf 5984586550283110412) (lf 7329638200133644) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62773995) (lf 7331842323679282) (lf 62773995) (lf 62773995)) (lf 214393))) (node (node (node (lf 18098693) (lf 33328787568) (lf 18098693) (lf 18098693)) (node (lf 48064147) (lf 34415126548) (lf 48064147) (lf 48064147)) (node (lf 8600134121530516) (lf 21513664532) (lf 8600134121530516) (lf 8600134121530516)) (lf 34559355609)) (node (node (lf 27824823943) (lf 8739489411272734) (lf 27824823943) (lf 27824823943)) (node (lf 25145726619) (lf 32002333756) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 15969267273796) (lf 128715) (lf 128715)) (lf 205077)) (node (node (lf 6484940155332744) (lf 8951424037201978) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 60658375) (lf 8174474916549640) (lf 60658375) (lf 60658375)) (node (lf 28625477) (lf 16377544472614) (lf 28625477) (lf 28625477)) (lf 216397)) (node (node (lf 20217230544418) (lf 33340059726) (lf 20217230544418) (lf 20217230544418)) (node (lf 7754883078391948) (lf 12250873095180) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62248140) (lf 13494536666172) (lf 62248140) (lf 62248140)) (lf 13424765463576))) (node (node (node (lf 37556871) (lf 24467500056) (lf 37556871) (lf 37556871)) (node (lf 32797451428) (lf 15352403632164) (lf 32797451428) (lf 32797451428)) (node (lf 108231) (lf 16375128553492) (lf 108231) (lf 108231)) (lf 13449173917031518)) (node (node (lf 4938833749578622995) (lf 25012237366) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8471211551) (lf 34418303056) (lf 8471211551) (lf 8471211551)) (node (lf 65119) (lf 6485628801799204) (lf 65119) (lf 65119)) (lf 204069)) (node (node (lf 49100427) (lf 14596199980096) (lf 49100427) (lf 49100427)) (node (lf 5912387943877872708) (lf 7331424369671176) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 118375) (lf 8316179042037802) (lf 118375) (lf 118375)) (lf 211297)) (node (node (lf 119461) (lf 66649200) (lf 119461) (lf 119461)) (node (lf 8389164252632262) (lf 8177086793555980) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195755089) (lf 16248963387452) (lf 15195755089) (lf 15195755089)) (lf 42810398))) (node (node (node (lf 40178309) (lf 14176642702360) (lf 40178309) (lf 40178309)) (node (lf 24878343831) (lf 14526160865322) (lf 24878343831) (lf 24878343831)) (node (lf 31765065) (lf 16240118650918) (lf 31765065) (lf 31765065)) (lf 8989227831901374)) (node (node (lf 55915157) (lf 8740317266225206) (lf 55915157) (lf 55915157)) (node (lf 17480431529118) (lf 8313150821636104) (lf 17480431529118) (lf 17480431529118)) (node (lf 34553049761) (lf 15964957603876) (lf 34553049761) (lf 34553049761)) (lf 197939)) (node (node (lf 8463855119) (lf 66649152) (lf 8463855119) (lf 8463855119)) (node (lf 20748875) (lf 9776971914252) (lf 20748875) (lf 20748875)) (node (lf 12674635349150820) (lf 17618537318442) (lf 12674635349150820) (lf 12674635349150820)) (lf 205711)) (node (node (lf 28604971) (lf 15971274248200) (lf 28604971) (lf 28604971)) (node (lf 15187876425) (lf 34401754126) (lf 15187876425) (lf 15187876425)) (node (lf 16271074901) (lf 8388199738548286) (lf 16271074901) (lf 16271074901)) (lf 25007284282)))) (node (node (node (node (lf 99979) (lf 52512328) (lf 99979) (lf 99979)) (node (lf 44912271) (lf 15347297571854) (lf 44912271) (lf 44912271)) (node (lf 108227) (lf 17617724668942) (lf 108227) (lf 108227)) (node (lf 66973367) (lf 17623922301032) (lf 66973367) (lf 66973367))) (node (node (lf 53811851) (lf 7049677465744414) (lf 53811851) (lf 53811851)) (node (lf 48590489) (lf 34415145016) (lf 48590489) (lf 48590489)) (node (lf 38427) (lf 25543343164) (lf 38427) (lf 38427)) (lf 206089)) (node (node (lf 48053911) (lf 8739493169369146) (lf 48053911) (lf 48053911)) (node (lf 27567426181) (lf 6907425195051016) (lf 27567426181) (lf 27567426181)) (node (lf 120515) (lf 17623904475172) (lf 120515) (lf 120515)) (lf 222127)) (node (node (lf 26147) (lf 15420572614732) (lf 26147) (lf 26147)) (node (lf 27567950477) (lf 17614234470412) (lf 27567950477) (lf 27567950477)) (node (lf 65920747) (lf 16242520913976) (lf 65920747) (lf 65920747)) (lf 221561))) (node (node (node (lf 51712645) (lf 34134097008) (lf 51712645) (lf 51712645)) (node (lf 32664022707) (lf 28374548560) (lf 32664022707) (lf 32664022707)) (node (lf 61017) (lf 5992633124538388) (lf 61017) (lf 61017)) (lf 8777846451450040)) (node (node (lf 3938825) (lf 28495620126) (lf 3938825) (lf 3938825)) (node (lf 17205419664538) (lf 14526166108222) (lf 17205419664538) (lf 17205419664538)) (node (lf 113245) (lf 16245755795536) (lf 113245) (lf 113245)) (lf 214297)) (node (node (lf 7612490269928584) (lf 8952248670928954) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8106588688450694) (lf 7330599735944200) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 26511909) (lf 7331840713066534) (lf 26511909) (lf 26511909)) (lf 215375)) (node (node (lf 93863) (lf 30120394836) (lf 93863) (lf 93863)) (node (lf 8318658068973708) (lf 13075507345420) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17075330639) (lf 34409577532) (lf 17075330639) (lf 17075330639)) (lf 15419375140888))) (node (node (node (lf 39657095) (lf 14039194304536) (lf 39657095) (lf 39657095)) (node (lf 93751) (lf 14522670142502) (lf 93751) (lf 93751)) (node (lf 114327) (lf 17623363407892) (lf 114327) (lf 114327)) (lf 6885977045520137278)) (node (node (lf 47003283) (lf 14592978747446) (lf 47003283) (lf 47003283)) (node (lf 11193036841708574) (lf 16386966215788) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 130783) (lf 8174478674646052) (lf 130783) (lf 130783)) (lf 200999)) (node (node (lf 42281613) (lf 17482429013056) (lf 42281613) (lf 42281613)) (node (lf 27030030985) (lf 17618528405512) (lf 27030030985) (lf 27030030985)) (node (lf 29150759) (lf 14316489177130) (lf 29150759) (lf 29150759)) (lf 218465)) (node (node (lf 119481) (lf 14519709476872) (lf 119481) (lf 119481)) (node (lf 8389164117101710) (lf 17620140072972) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25303962931280) (lf 16386939738172) (lf 25303962931280) (lf 25303962931280)) (lf 24470413366))) (node (node (node (lf 13764332424324) (lf 28494047256) (lf 13764332424324) (lf 13764332424324)) (node (lf 8668436978558102) (lf 16246161070122) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 56994505) (lf 22858987562) (lf 56994505) (lf 56994505)) (lf 67501280)) (node (node (lf 76421) (lf 8952248134058038) (lf 76421) (lf 76421)) (node (lf 42966744124) (lf 6694807132445704) (lf 42966744124) (lf 42966744124)) (node (lf 9022690991124640) (lf 34402760740) (lf 9022690991124640) (lf 9022690991124640)) (lf 210231)) (node (node (lf 10069198377856014) (lf 7473269960645704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 53843595) (lf 10189288777740) (lf 53843595) (lf 53843595)) (node (lf 65393383) (lf 8319477576945706) (lf 65393383) (lf 65393383)) (lf 215409)) (node (node (lf 28592653) (lf 14521858017292) (lf 28592653) (lf 28592653)) (node (lf 29663821) (lf 8314800894396430) (lf 29663821) (lf 29663821)) (node (lf 33484557013) (lf 17623911290942) (lf 33484557013) (lf 33484557013)) (lf 51213370))))) (node (node (node (node (node (lf 9735) (lf 28505319488) (lf 9735) (lf 9735)) (node (lf 20630354282508) (lf 28356671500) (lf 20630354282508) (lf 20630354282508)) (node (lf 28105874121) (lf 7330050785432590) (lf 28105874121) (lf 28105874121)) (node (lf 31780467) (lf 17620154753092) (lf 31780467) (lf 31780467))) (node (node (lf 40704651) (lf 39903256) (lf 40704651) (lf 40704651)) (node (lf 8739122713) (lf 34418283562) (lf 8739122713) (lf 8739122713)) (node (lf 59093657) (lf 16240655521834) (lf 59093657) (lf 59093657)) (lf 199939)) (node (node (lf 14430743) (lf 13768878751802) (lf 14430743) (lf 14430743)) (node (lf 102083) (lf 11703821554696) (lf 102083) (lf 102083)) (node (lf 58987) (lf 8176265381054500) (lf 58987) (lf 58987)) (lf 199997)) (node (node (lf 7824008820896918) (lf 14595402016840) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14651005509) (lf 16239308101644) (lf 14651005509) (lf 14651005509)) (node (lf 65393353) (lf 17624979793962) (lf 65393353) (lf 65393353)) (lf 199029))) (node (node (node (lf 5509637) (lf 54085198) (lf 5509637) (lf 5509637)) (node (lf 91699) (lf 14522665423892) (lf 91699) (lf 91699)) (node (lf 6128983214411523140) (lf 8388193296097294) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 16271069753)) (node (node (lf 8134151) (lf 8949633572697118) (lf 8134151) (lf 8134151)) (node (lf 65368729) (lf 29985120316) (lf 65368729) (lf 65368729)) (node (lf 128733) (lf 67190844) (lf 128733) (lf 128733)) (lf 215313)) (node (node (lf 9855475836790792) (lf 7473268081597498) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8036082504795268) (lf 11425702497288) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8530729332999330) (lf 12666679619622) (lf 8530729332999330) (lf 8530729332999330)) (lf 209221)) (node (node (lf 84517) (lf 14596207323214) (lf 84517) (lf 84517)) (node (lf 29717011085) (lf 11701117277196) (lf 29717011085) (lf 29717011085)) (node (lf 121453) (lf 8317005554812984) (lf 121453) (lf 121453)) (lf 211867))) (node (node (node (lf 51718789) (lf 66684542) (lf 51718789) (lf 51718789)) (node (lf 64317093) (lf 67217056) (lf 64317093) (lf 64317093)) (node (lf 60951) (lf 8314939138657300) (lf 60951) (lf 60951)) (lf 66975475)) (node (node (lf 18702438766600) (lf 34132786206) (lf 18702438766600) (lf 18702438766600)) (node (lf 97855) (lf 14527778299972) (lf 97855) (lf 97855)) (node (lf 59095757) (lf 34420637800) (lf 59095757) (lf 59095757)) (lf 213279)) (node (node (lf 79507) (lf 8953897938382906) (lf 79507) (lf 79507)) (node (lf 14112034313) (lf 14311925774344) (lf 14112034313) (lf 14112034313)) (node (lf 64346853) (lf 17623368126502) (lf 64346853) (lf 64346853)) (lf 217429)) (node (node (lf 60649127) (lf 58777696) (lf 60649127) (lf 60649127)) (node (lf 6020685853485732878) (lf 16374054811660) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62772943) (lf 16793889441852) (lf 62772943) (lf 62772943)) (lf 12528863702046))) (node (node (node (lf 6558213) (lf 7261744967225368) (lf 6558213) (lf 6558213)) (node (lf 15988453943) (lf 16246160021542) (lf 15988453943) (lf 15988453943)) (node (lf 25473621) (lf 13078754262052) (lf 25473621) (lf 25473621)) (lf 34560925375)) (node (node (lf 9716662359303172) (lf 7472855227863094) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 50165407) (lf 34423809652) (lf 50165407) (lf 50165407)) (node (lf 24202299619416) (lf 12666411184164) (lf 24202299619416) (lf 24202299619416)) (lf 197931)) (node (node (lf 15139800164492) (lf 58769472) (lf 15139800164492) (lf 15139800164492)) (node (lf 8177645701663940) (lf 17620139024392) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64868007) (lf 34404333610) (lf 64868007) (lf 64868007)) (lf 207203)) (node (node (lf 49108619) (lf 28355622920) (lf 49108619) (lf 49108619)) (node (lf 21274189) (lf 17624166620172) (lf 21274189) (lf 21274189)) (node (lf 64875251) (lf 34423760956) (lf 64875251) (lf 64875251)) (lf 47744566)))) (node (node (node (node (lf 83589) (lf 83520) (lf 83589) (lf 83589)) (node (lf 122539) (lf 14527763619852) (lf 122539) (lf 122539)) (node (lf 28105611464) (lf 13488094214158) (lf 28105611464) (lf 28105611464)) (node (lf 65400563) (lf 17623912863812) (lf 65400563) (lf 65400563))) (node (node (lf 44906123) (lf 6556821374921758) (lf 44906123) (lf 44906123)) (node (lf 21449081646104) (lf 28368205880) (lf 21449081646104) (lf 21449081646104)) (node (lf 47691) (lf 13080633310258) (lf 47691) (lf 47691)) (lf 205711)) (node (node (lf 40185491) (lf 24993890362) (lf 40185491) (lf 40185491)) (node (lf 10353936901) (lf 13490527963144) (lf 10353936901) (lf 10353936901)) (node (lf 124645) (lf 8317827504185380) (lf 124645) (lf 124645)) (lf 209815)) (node (node (lf 42286745) (lf 52486216) (lf 42286745) (lf 42286745)) (node (lf 5984022775292528652) (lf 11288800413708) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 28628523) (lf 34406430770) (lf 28628523) (lf 28628523)) (lf 207221))) (node (node (node (lf 9705989) (lf 15421668114516) (lf 9705989) (lf 9705989)) (node (lf 10774259140674578) (lf 14527765717012) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32939281045) (lf 17623361835022) (lf 32939281045) (lf 32939281045)) (lf 13237654558650424)) (node (node (lf 27824823947) (lf 41451550) (lf 27824823947) (lf 27824823947)) (node (lf 8471737899) (lf 31730751548) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 16380778830910) (lf 108235) (lf 108235)) (lf 210195)) (node (node (lf 9857679021582344) (lf 7895892866672698) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 20746823) (lf 11700580406280) (lf 20746823) (lf 20746823)) (node (lf 27576901) (lf 14315952306214) (lf 27576901) (lf 27576901)) (lf 216393)) (node (node (lf 60115589) (lf 30118821966) (lf 60115589) (lf 60115589)) (node (lf 31863442061) (lf 8315212942824460) (lf 31863442061) (lf 31863442061)) (node (lf 31871060172) (lf 8390123078604856) (lf 31871060172) (lf 31871060172)) (lf 219519))) (node (node (node (lf 10228231) (lf 8947708622027800) (lf 10228231) (lf 10228231)) (node (lf 64320149) (lf 28362962980) (lf 64320149) (lf 64320149)) (node (lf 111303) (lf 14313536387092) (lf 111303) (lf 111303)) (lf 65918651)) (node (node (lf 75283) (lf 7471893155181622) (lf 75283) (lf 75283)) (node (lf 8740695583) (lf 15971293122640) (lf 8740695583) (lf 8740695583)) (node (lf 113357) (lf 7329778860313636) (lf 113357) (lf 113357)) (lf 220447)) (node (node (lf 41760395) (lf 17481623703616) (lf 41760395) (lf 41760395)) (node (lf 11964549641) (lf 16785836374024) (lf 11964549641) (lf 11964549641)) (node (lf 64342693) (lf 8315766725174314) (lf 64342693) (lf 64342693)) (lf 214359)) (node (node (lf 119463) (lf 34150087776) (lf 119463) (lf 119463)) (node (lf 32132931275) (lf 17617724144652) (lf 32132931275) (lf 32132931275)) (node (lf 17486886587598) (lf 16383181627452) (lf 17486886587598) (lf 17486886587598)) (lf 15419376713758))) (node (node (node (lf 40178311) (lf 26883428376) (lf 40178311) (lf 40178311)) (node (lf 5588619561984091158) (lf 14524550246442) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25473609) (lf 11704633152550) (lf 25473609) (lf 25473609)) (lf 9024756340341950)) (node (node (lf 76435) (lf 27428165686) (lf 76435) (lf 76435)) (node (lf 66944695) (lf 6694669693491208) (lf 66944695) (lf 66944695)) (node (lf 34553051809) (lf 13078728570916) (lf 34553051809) (lf 34553051809)) (lf 212269)) (node (node (lf 29569919116) (lf 34124390464) (lf 29569919116) (lf 29569919116)) (node (lf 8177645701663880) (lf 17623897135112) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15194180169) (lf 7331841249937450) (lf 15194180169) (lf 15194180169)) (lf 207209)) (node (node (lf 11291149) (lf 14527762571272) (lf 11291149) (lf 11291149)) (node (lf 15192072783) (lf 15964430716942) (lf 15192072783) (lf 15192072783)) (node (lf 65922739) (lf 17618542561342) (lf 65922739) (lf 65922739)) (lf 13770116599866)))) (node (node (node (node (lf 99975) (lf 15420031537187) (lf 99975) (lf 99975)) (node (lf 97935) (lf 34415122444) (lf 97935) (lf 97935)) (node (lf 43603) (lf 16374323247118) (lf 43603) (lf 43603)) (node (lf 66973427) (lf 17623916009552) (lf 66973427) (lf 66973427))) (node (node (lf 6667) (lf 24469072926) (lf 6667) (lf 6667)) (node (lf 94903) (lf 15971286831160) (lf 94903) (lf 94903)) (node (lf 63059) (lf 15967656661048) (lf 63059) (lf 63059)) (lf 215971)) (node (node (lf 41758355) (lf 7261749530628154) (lf 41758355) (lf 41758355)) (node (lf 5840189336935760900) (lf 34401751048) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124647) (lf 17623367602212) (lf 124647) (lf 124647)) (lf 217409)) (node (node (lf 18979) (lf 14183622024268) (lf 18979) (lf 18979)) (node (lf 31864494795) (lf 8174063136557068) (lf 31864494795) (lf 31864494795)) (node (lf 65919723) (lf 13493731358776) (lf 65919723) (lf 65919723)) (lf 215971))) (node (node (node (lf 18106885) (lf 33337176176) (lf 18106885) (lf 18106885)) (node (lf 63794867) (lf 28364587050) (lf 63794867) (lf 63794867)) (node (lf 8599858840176788) (lf 16239310198804) (lf 8599858840176788) (lf 8599858840176788)) (lf 9024343486091480)) (node (node (lf 54337159) (lf 26885001246) (lf 54337159) (lf 54337159)) (node (lf 33737762475) (lf 32804497468) (lf 33737762475) (lf 33737762475)) (node (lf 104091) (lf 16244145182788) (lf 104091) (lf 104091)) (lf 206101)) (node (node (lf 7610840062175368) (lf 15418156695610) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 52792967) (lf 8315212405953544) (lf 52792967) (lf 52792967)) (node (lf 28625445) (lf 16789862905894) (lf 28625445) (lf 28625445)) (lf 218445)) (node (node (lf 20217226609670) (lf 8953900622737486) (lf 20217226609670) (lf 20217226609670)) (node (lf 8317833031813260) (lf 12663189958668) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 31871060172) (lf 15968447265852) (lf 31871060172) (lf 31871060172)) (lf 13425302336536))) (node (node (node (lf 39654023) (lf 7049676660438040) (lf 39654023) (lf 39654023)) (node (lf 32797451412) (lf 16246159497252) (lf 32797451412) (lf 32797451412)) (node (lf 126675) (lf 34398566420) (lf 126675) (lf 126675)) (lf 13449173917023294)) (node (node (lf 39660179) (lf 8949636793922614) (lf 39660179) (lf 39660179)) (node (lf 17062196791) (lf 16248990390376) (lf 17062196791) (lf 17062196791)) (node (lf 48671) (lf 11704338502692) (lf 48671) (lf 48671)) (lf 207141)) (node (node (lf 42284693) (lf 27678252096) (lf 42284693) (lf 42284693)) (node (lf 5911824443228325896) (lf 8175849306094600) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29151847) (lf 17616926699562) (lf 29151847) (lf 29151847)) (lf 213345)) (node (node (lf 61174437) (lf 34156379256) (lf 61174437) (lf 61174437)) (node (lf 7825252091006094) (lf 8317824282959884) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195230801) (lf 16386402865212) (lf 15195230801) (lf 15195230801)) (lf 51199006))) (node (node (node (lf 27017941637) (lf 27688737816) (lf 27017941637) (lf 27017941637)) (node (lf 33200369331) (lf 14527771484202) (lf 33200369331) (lf 33200369331)) (node (lf 23368217) (lf 34403336230) (lf 23368217) (lf 23368217)) (lf 34560930529)) (node (node (lf 40184453) (lf 28501911606) (lf 40184453) (lf 40184453)) (node (lf 8740698681) (lf 17611012184072) (lf 8740698681) (lf 8740698681)) (node (lf 34553045665) (lf 16239836559396) (lf 34553045665) (lf 34553045665)) (lf 199987)) (node (node (lf 10069194215795726) (lf 7262026287585352) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 28088907) (lf 6694807669316620) (lf 28088907) (lf 28088907)) (node (lf 12674084653025352) (lf 8177090820087850) (lf 12674084653025352) (lf 12674084653025352)) (lf 209263)) (node (node (lf 28595725) (lf 16246152157192) (lf 28595725) (lf 28595725)) (node (lf 21273161) (lf 5992632319232014) (lf 21273161) (lf 21273161)) (node (lf 25579782202468) (lf 17620153180222) (lf 25579782202468) (lf 25579782202468)) (lf 26221273146)))) (node (node (node (node (lf 99987) (lf 52528712) (lf 99987) (lf 99987)) (node (lf 62740135) (lf 28357195790) (lf 62740135) (lf 62740135)) (node (lf 124627) (lf 7331837491841038) (lf 124627) (lf 124627)) (node (lf 64868023) (lf 17624996046952) (lf 64868023) (lf 64868023))) (node (node (lf 53811845) (lf 7471889933956126) (lf 53811845) (lf 53811845)) (node (lf 65368759) (lf 34418290744) (lf 65368759) (lf 65368759)) (node (lf 63003) (lf 26348652604) (lf 63003) (lf 63003)) (lf 208137)) (node (node (lf 48049799) (lf 26892341306) (lf 48049799) (lf 48049799)) (node (lf 28641168005) (lf 7329637663262728) (lf 28641168005) (lf 28641168005)) (node (lf 120483) (lf 17624172911652) (lf 120483) (lf 120483)) (lf 198981)) (node (node (lf 84643) (lf 30118297676) (lf 84643) (lf 84643)) (node (lf 31863445133) (lf 11426239368204) (lf 31863445133) (lf 31863445133)) (node (lf 62772939) (lf 16379960391736) (lf 62772939) (lf 62772939)) (lf 199555))) (node (node (node (lf 39131781) (lf 34142485616) (lf 39131781) (lf 39131781)) (node (lf 8527424342803602) (lf 29985161296) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45591) (lf 11289874155540) (lf 45591) (lf 45591)) (lf 9024343482937528)) (node (node (lf 21241357) (lf 17063668146206) (lf 21241357) (lf 21241357)) (node (lf 17205419660442) (lf 15971288404030) (lf 17205419660442) (lf 17205419660442)) (node (lf 25475669) (lf 16383194750032) (lf 25475669) (lf 25475669)) (lf 217369)) (node (node (lf 7612490269927560) (lf 17067426242618) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 102985) (lf 12662653087752) (lf 102985) (lf 102985)) (node (lf 62247653) (lf 8317003138893862) (lf 62247653) (lf 62247653)) (lf 216399)) (node (node (lf 85639) (lf 55631956) (lf 85639) (lf 85639)) (node (lf 106063) (lf 13487825778700) (lf 106063) (lf 106063)) (node (lf 12886153900119142) (lf 14319978842172) (lf 12886153900119142) (lf 12886153900119142)) (lf 17068642594840))) (node (node (node (lf 52240007) (lf 14176633782296) (lf 52240007) (lf 52240007)) (node (lf 8470687283) (lf 14524549197862) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 17623900280852) (lf 126663) (lf 126663)) (lf 34560931575)) (node (node (lf 7400970914441363) (lf 24457019446) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 11197297584796726) (lf 16799283079276) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 114335) (lf 8315216164049956) (lf 114335) (lf 114335)) (lf 202023)) (node (node (lf 58016405) (lf 28483561536) (lf 58016405) (lf 58016405)) (node (lf 28104298121) (lf 8177086256685064) (lf 28104298121) (lf 28104298121)) (node (lf 62771943) (lf 15965762910250) (lf 62771943) (lf 62771943)) (lf 220075)) (node (node (lf 119433) (lf 28361953288) (lf 119433) (lf 119433)) (node (lf 107089) (lf 8319473550413836) (lf 107089) (lf 107089)) (node (lf 25303962406992) (lf 16799258171452) (lf 25303962406992) (lf 25303962406992)) (lf 26220224566))) (node (node (node (lf 71179) (lf 15413593292824) (lf 71179) (lf 71179)) (node (lf 8668024526163094) (lf 16383600024618) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 65385173) (lf 13079559568426) (lf 65385173) (lf 65385173)) (lf 34560667872)) (node (node (lf 55913093) (lf 47767606) (lf 55913093) (lf 55913093)) (node (lf 42966744120) (lf 7328125834763272) (lf 42966744120) (lf 42966744120)) (node (lf 9022690991120544) (lf 7331428127767588) (lf 9022690991120544) (lf 9022690991120544)) (lf 214327)) (node (node (lf 5155429569463331854) (lf 14183085153352) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 61710027) (lf 11291505739788) (lf 61710027) (lf 61710027)) (node (lf 61198025) (lf 17623369175082) (lf 61198025) (lf 61198025)) (lf 216433)) (node (node (lf 28604941) (lf 14522126453772) (lf 28604941) (lf 28604941)) (node (lf 15192072777) (lf 17614234994702) (lf 15192072777) (lf 15192072777)) (node (lf 65399525) (lf 17624179727422) (lf 65399525) (lf 65399525)) (lf 17480968371258))))) (node (node (node (node (node (lf 4650039322884967428) (lf 30115938368) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 87719) (lf 14525347691532) (lf 87719) (lf 87719)) (node (lf 30253883085) (lf 8315213211259918) (lf 30253883085) (lf 30253883085)) (node (lf 33354359) (lf 8319481066606660) (lf 33354359) (lf 33354359))) (node (node (lf 44898955) (lf 33325903896) (lf 44898955) (lf 44898955)) (node (lf 16257413687) (lf 28366633010) (lf 16257413687) (lf 16257413687)) (node (lf 65385161) (lf 16790411339818) (lf 65385161) (lf 65385161)) (lf 201607)) (node (node (lf 8138259) (lf 14181197185082) (lf 8138259) (lf 8138259)) (node (lf 104131) (lf 12665894236168) (lf 104131) (lf 104131)) (node (lf 6381115388755739682) (lf 8317002870458404) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 203069)) (node (node (lf 7824008820896910) (lf 8740319682144328) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 10891856397) (lf 34401753100) (lf 10891856397) (lf 10891856397)) (node (lf 17073763371208) (lf 13492926052402) (lf 17073763371208) (lf 17073763371208)) (lf 200053))) (node (node (node (lf 9703941) (lf 54101582) (lf 9703941) (lf 9703941)) (node (lf 15450531347) (lf 28358768660) (lf 15450531347) (lf 15450531347)) (node (lf 6128138514200037396) (lf 17620140597262) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 13237654830239832)) (node (node (lf 20725263) (lf 14177439088670) (lf 20725263) (lf 20725263)) (node (lf 65368729) (lf 31193878588) (lf 65368729) (lf 65368729)) (node (lf 113307) (lf 14319194513470) (lf 113307) (lf 113307)) (lf 216337)) (node (node (lf 9857674860046344) (lf 8739905486232634) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8036632260609156) (lf 7329775102217224) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 117349) (lf 8316178505166886) (lf 117349) (lf 117349)) (lf 206151)) (node (node (lf 20079518696452) (lf 8740320487450702) (lf 20079518696452) (lf 20079518696452)) (node (lf 31864494733) (lf 6696731814679564) (lf 31864494733) (lf 31864494733)) (node (lf 29678187) (lf 8177092699136056) (lf 29678187) (lf 29678187)) (lf 213375))) (node (node (node (lf 51726981) (lf 10878095211544) (lf 51726981) (lf 51726981)) (node (lf 64317077) (lf 67223200) (lf 64317077) (lf 64317077)) (node (lf 6165082517612825622) (lf 11702191019028) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66975467)) (node (node (lf 36528200716) (lf 12806267106358) (lf 36528200716) (lf 36528200716)) (node (lf 8740697655) (lf 15352412020804) (lf 8740697655) (lf 8740697655)) (node (lf 115421) (lf 34421686380) (lf 115421) (lf 115421)) (lf 215327)) (node (node (lf 79499) (lf 34140126266) (lf 79499) (lf 79499)) (node (lf 14114132549) (lf 15961199507464) (lf 14114132549) (lf 14114132549)) (node (lf 62245573) (lf 8390120662685734) (lf 62245573) (lf 62245573)) (lf 218453)) (node (node (lf 85669) (lf 17484844949600) (lf 85669) (lf 85669)) (node (lf 6020685853485730830) (lf 34396469260) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66969319) (lf 34411153468) (lf 66969319) (lf 66969319)) (lf 13424767036446))) (node (node (node (lf 19141125) (lf 7472851201331224) (lf 19141125) (lf 19141125)) (node (lf 7664848407) (lf 16240105012774) (lf 7664848407) (lf 7664848407)) (node (lf 23374409) (lf 14315704852516) (lf 23374409) (lf 23374409)) (lf 34291445487)) (node (node (lf 18977856170500) (lf 7895067696074806) (lf 18977856170500) (lf 18977856170500)) (node (lf 66944699) (lf 34423815796) (lf 66944699) (lf 66944699)) (node (lf 24202299619408) (lf 7331015810904100) (lf 24202299619408) (lf 24202299619408)) (lf 199979)) (node (node (lf 29569922196) (lf 17484844941376) (lf 29569922196) (lf 29569922196)) (node (lf 7614145052117128) (lf 8319473013542920) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 60657319) (lf 8175853869497386) (lf 60657319) (lf 60657319)) (lf 209251)) (node (node (lf 61699755) (lf 14525346642952) (lf 61699755) (lf 61699755)) (node (lf 13040393801) (lf 11291506264078) (lf 13040393801) (lf 13040393801)) (node (lf 65923827) (lf 7331843934292030) (lf 65923827) (lf 65923827)) (lf 51211318)))) (node (node (node (node (lf 99973) (lf 99904) (lf 99973) (lf 99973)) (node (lf 97959) (lf 15971275296780) (lf 97959) (lf 97959)) (node (lf 30119664844) (lf 14312731080718) (lf 30119664844) (lf 30119664844)) (node (lf 66974455) (lf 8319482677219408) (lf 66974455) (lf 66974455))) (node (node (lf 53302923) (lf 12528167971870) (lf 53302923) (lf 53302923)) (node (lf 21456599675446) (lf 14525359225912) (lf 21456599675446) (lf 21456599675446)) (node (lf 63069) (lf 14317583900722) (lf 63069) (lf 63069)) (lf 206083)) (node (node (lf 41759383) (lf 17067426218042) (lf 41759383) (lf 41759383)) (node (lf 11428727301) (lf 14315161690120) (lf 11428727301) (lf 11428727301)) (node (lf 117443) (lf 8388196248887332) (lf 117443) (lf 117443)) (lf 211265)) (node (node (lf 59064991) (lf 33338486856) (lf 59064991) (lf 59064991)) (node (lf 5984585725245949964) (lf 6696319497816076) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29152811) (lf 8316592432643122) (lf 29152811) (lf 29152811)) (lf 203659))) (node (node (node (lf 18094597) (lf 55674452) (lf 18094597) (lf 18094597)) (node (lf 10774259677545490) (lf 15971277393940) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8600134121530564) (lf 17624167144462) (lf 8600134121530564) (lf 8600134121530564)) (lf 34559356661)) (node (node (lf 54337163) (lf 17475986554910) (lf 54337163) (lf 54337163)) (node (lf 8202774059) (lf 31703744060) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 34409627710) (lf 128723) (lf 128723)) (lf 198933)) (node (node (lf 21649239689) (lf 8740317803096122) (lf 21649239689) (lf 21649239689)) (node (lf 5876288089845695494) (lf 6907837511914504) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27576869) (lf 15965226039334) (lf 27576869) (lf 27576869)) (lf 211277)) (node (node (lf 85543) (lf 17070110597198) (lf 85543) (lf 85543)) (node (lf 31867640461) (lf 8385581687526412) (lf 31867640461) (lf 31867640461)) (node (lf 62248164) (lf 17623909718072) (lf 62248164) (lf 62248164)) (lf 221567))) (node (node (node (lf 18616839) (lf 7049401782529048) (lf 18616839) (lf 18616839)) (node (lf 64309909) (lf 22036641828) (lf 64309909) (lf 64309909)) (node (lf 126681) (lf 15962810120212) (lf 126681) (lf 126681)) (lf 17488499299514)) (node (node (lf 6040083) (lf 7894105623393334) (lf 6040083) (lf 6040083)) (node (lf 17062723127) (lf 16246171031632) (lf 17062723127) (lf 17062723127)) (node (lf 49759) (lf 8314941286140964) (lf 49759) (lf 49759)) (lf 198949)) (node (node (lf 49102491) (lf 15420568410176) (lf 49102491) (lf 49102491)) (node (lf 14112033289) (lf 34395420680) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 17616121390122) (lf 60132005) (lf 60132005)) (lf 212315)) (node (node (lf 94885) (lf 65073264) (lf 94885) (lf 94885)) (node (lf 28105873039) (lf 7331837223405580) (lf 28105873039) (lf 28105873039)) (node (lf 15195757161) (lf 16795500060732) (lf 15195757161) (lf 15195757161)) (lf 26213933086))) (node (node (node (lf 27017941639) (lf 27420301336) (lf 27017941639) (lf 27017941639)) (node (lf 5588619149531696150) (lf 28364535850) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 31769177) (lf 22322116646) (lf 31769177) (lf 31769177)) (lf 9024756338244798)) (node (node (lf 40184453) (lf 27696602166) (lf 40184453) (lf 40184453)) (node (lf 34275683999) (lf 6905775927597064) (lf 34275683999) (lf 34275683999)) (node (lf 34553049809) (lf 13491047004196) (lf 34553049809) (lf 34553049809)) (lf 215341)) (node (node (lf 81439) (lf 65073216) (lf 81439) (lf 81439)) (node (lf 8177645701662856) (lf 5780013988191244) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16270021193) (lf 8176266186360874) (lf 16270021193) (lf 16270021193)) (lf 209257)) (node (node (lf 28595749) (lf 14311929716744) (lf 28595749) (lf 28595749)) (node (lf 25469519) (lf 16239308625934) (lf 25469519) (lf 25469519)) (node (lf 8813030826419378) (lf 8177093504442430) (lf 8813030826419378) (lf 8813030826419378)) (lf 14594750326842)))) (node (node (node (node (lf 75403) (lf 15420031537219) (lf 75403) (lf 75403)) (node (lf 122559) (lf 28361956366) (lf 122559) (lf 122559)) (node (lf 42515) (lf 34396993550) (lf 42515) (lf 42515)) (node (lf 64874167) (lf 17624184446032) (lf 64874167) (lf 64874167))) (node (node (lf 6661) (lf 8949358694788126) (lf 6661) (lf 6661)) (node (lf 48590489) (lf 16246164740152) (lf 48590489) (lf 48590489)) (node (lf 42523) (lf 16242534570040) (lf 42523) (lf 42523)) (lf 222127)) (node (node (lf 48049811) (lf 7472855764734010) (lf 48049811) (lf 48049811)) (node (lf 28642218693) (lf 5992631513925640) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 8390120394250276) (lf 118467) (lf 118467)) (lf 219457)) (node (node (lf 20003) (lf 27702369356) (lf 20003) (lf 20003)) (node (lf 28105348749) (lf 8314800625960972) (lf 28105348749) (lf 28105348749)) (node (lf 62248651) (lf 14318368225336) (lf 62248651) (lf 62248651)) (lf 217465))) (node (node (node (lf 37032581) (lf 83568) (lf 37032581) (lf 37032581)) (node (lf 49112723) (lf 55394364) (lf 49112723) (lf 49112723)) (node (lf 8600133718083732) (lf 34401757204) (lf 8600133718083732) (lf 8600133718083732)) (lf 9024343486091448)) (node (node (lf 54345359) (lf 27421874206) (lf 54345359) (lf 54345359)) (node (lf 13081846043802) (lf 67216956) (lf 13081846043802) (lf 13081846043802)) (node (lf 128667) (lf 34411200580) (lf 128667) (lf 128667)) (lf 211225)) (node (node (lf 7612490269928596) (lf 8741142436823098) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 60661447) (lf 17615038731272) (lf 60661447) (lf 60661447)) (node (lf 30722629) (lf 34403285030) (lf 30722629) (lf 30722629)) (lf 221517)) (node (node (lf 10351222038742022) (lf 34145369166) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8318658068976780) (lf 7331012589678604) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62245068) (lf 16243326221372) (lf 62245068) (lf 62245068)) (lf 26212335640))) (node (node (node (lf 43848327) (lf 7894101596861464) (lf 43848327) (lf 43848327)) (node (lf 32795871380) (lf 34415134756) (lf 32795871380) (lf 32795871380)) (node (lf 108183) (lf 8317000722974740) (lf 108183) (lf 108183)) (lf 13449173914926142)) (node (node (lf 47000211) (lf 13768341880886) (lf 47000211) (lf 47000211)) (node (lf 17062196767) (lf 34420663912) (lf 17062196767) (lf 17062196767)) (node (lf 115423) (lf 6696735035905060) (lf 115423) (lf 115423)) (lf 208165)) (node (node (lf 42284685) (lf 17070110579776) (lf 42284685) (lf 42284685)) (node (lf 5912387943877872648) (lf 7331836686534664) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577927) (lf 13079533877290) (lf 27577927) (lf 27577927)) (lf 215393)) (node (node (lf 61164169) (lf 14518635730952) (lf 61164169) (lf 61164169)) (node (lf 8389164252632206) (lf 8388193027661836) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12955629021876304) (lf 16798721298492) (lf 12955629021876304) (lf 12955629021876304)) (lf 17480961031198))) (node (node (node (lf 52761221) (lf 7895888303269912) (lf 52761221) (lf 52761221)) (node (lf 6697699689188502) (lf 15352405205034) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 31765017) (lf 12254925841450) (lf 31765017) (lf 31765017)) (lf 67501304)) (node (node (lf 28628560517) (lf 8741141899952182) (lf 28628560517) (lf 28628560517)) (node (lf 21998972991544) (lf 5991119685426184) (lf 21998972991544) (lf 21998972991544)) (node (lf 9022690991124688) (lf 16377276037156) (lf 9022690991124688) (lf 9022690991124688)) (lf 202035)) (node (node (lf 10069198377858070) (lf 7895344989902920) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 54368971) (lf 8313288797461516) (lf 54368971) (lf 54368971)) (node (lf 12674634408839240) (lf 8317828309491754) (lf 12674634408839240) (lf 12674634408839240)) (lf 211313)) (node (node (lf 16009741) (lf 16383591111688) (lf 16009741) (lf 16009741)) (node (lf 15192072781) (lf 11289068849166) (lf 15192072781) (lf 15192072781)) (node (lf 25579782195284) (lf 17623374417982) (lf 25579782195284) (lf 25579782195284)) (lf 17067437518906)))) (node (node (node (node (lf 6836920372497540) (lf 17481641819208) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62740111) (lf 16246153730062) (lf 62740111) (lf 62740111)) (node (lf 108179) (lf 8316999917668366) (lf 108179) (lf 108179)) (node (lf 8953906156129462) (lf 17624191786092) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 27417449604) (lf 12803058463774) (lf 27417449604) (lf 27417449604)) (node (lf 33468804761) (lf 28369779772) (lf 33468804761) (lf 33468804761)) (node (lf 6237280849675981850) (lf 27959271484) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 206095)) (node (node (lf 6414433838244998) (lf 7262024408537146) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 28642216581) (lf 8174062599686152) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 11704606938150) (lf 124611) (lf 124611)) (lf 200005)) (node (node (lf 85667) (lf 53534796) (lf 85667) (lf 85667)) (node (lf 31864494789) (lf 7329775639088140) (lf 31864494789) (lf 31864494789)) (node (lf 65918635) (lf 34408003640) (lf 65918635) (lf 65918635)) (lf 201607))) (node (node (node (lf 43326085) (lf 65111672) (lf 43326085) (lf 43326085)) (node (lf 48588437) (lf 31193907304) (lf 48588437) (lf 48588437)) (node (lf 42567) (lf 8314801699702804) (lf 42567) (lf 42567)) (lf 9024343214502072)) (node (node (lf 21241353) (lf 41476126) (lf 21241353) (lf 21241353)) (node (lf 17205014647962) (lf 16246166313022) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475661) (lf 16795511613520) (lf 25475661) (lf 25475661)) (lf 218393)) (node (node (lf 79387) (lf 48816186) (lf 79387) (lf 79387)) (node (lf 14112034373) (lf 7331012052807688) (lf 14112034373) (lf 14112034373)) (node (lf 64344805) (lf 17618536269862) (lf 64344805) (lf 64344805)) (lf 221519)) (node (node (lf 118439) (lf 33341632596) (lf 118439) (lf 118439)) (node (lf 14919441935) (lf 14312462645260) (lf 14919441935) (lf 14919441935)) (node (lf 12885191691914318) (lf 15969252575292) (lf 12885191691914318) (lf 12885191691914318)) (lf 42807320))) (node (node (node (lf 52252295) (lf 17062862815256) (lf 52252295) (lf 52252295)) (node (lf 7664854567) (lf 28363487270) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 11704364717092) (lf 102039) (lf 102039)) (lf 34560931567)) (node (node (lf 76309) (lf 17066889347126) (lf 76309) (lf 76309)) (node (lf 50165431) (lf 34421712492) (lf 50165431) (lf 50165431)) (node (lf 115297) (lf 8385584908751908) (lf 115297) (lf 115297)) (lf 204071)) (node (node (lf 58016397) (lf 55617600) (lf 58016397) (lf 58016397)) (node (lf 31327621829) (lf 8317823746088968) (lf 31327621829) (lf 31327621829)) (node (lf 61198023) (lf 16240641865770) (lf 61198023) (lf 61198023)) (lf 221537)) (node (node (lf 15967658264712) (lf 14522125405192) (lf 15967658264712) (lf 15967658264712)) (node (lf 10892384841) (lf 17623361310732) (lf 10892384841) (lf 10892384841)) (node (lf 124531) (lf 34421659708) (lf 124531) (lf 124531)) (lf 17068650459190))) (node (node (node (lf 11278859) (lf 8741137873420312) (lf 11278859) (lf 11278859)) (node (lf 8668436978551958) (lf 16385210637354) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 56994457) (lf 13491876431914) (lf 56994457) (lf 56994457)) (lf 67498208)) (node (node (lf 109205) (lf 33333768246) (lf 109205) (lf 109205)) (node (lf 42966743096) (lf 8313288260590600) (lf 42966743096) (lf 42966743096)) (node (lf 52837) (lf 8316590553594916) (lf 52837) (lf 52837)) (lf 219447)) (node (node (lf 21650812559) (lf 8739907365280840) (lf 21650812559) (lf 21650812559)) (node (lf 54367883) (lf 11703822603276) (lf 54367883) (lf 54367883)) (node (lf 33481411273) (lf 8390121199556650) (lf 33481411273) (lf 33481411273)) (lf 218023)) (node (node (lf 20623907112972) (lf 14522663326732) (lf 20623907112972) (lf 20623907112972)) (node (lf 25469513) (lf 11426507803662) (lf 25469513) (lf 25469513)) (node (lf 65399509) (lf 8177094309748804) (lf 65399509) (lf 65399509)) (lf 26894700608))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59d800a58e832a2ad964e103842259895fa15881020f18dd23c78dee1154db3002963a1068db1194c6524f696bd75dc5565a253db00293da58e4db30f796610d3c32a0d3465319496ae5a993d659d800a58e832a5a283d6598841610395fa59380a2135837236c8f3a367834d75cc37200183c55abd68a10496ae5985d6f04383d174fc4c22ad9d3d75ac11a25c5d673858ee63755d632ca9d35757c8c209c4e033078c750d9c32a3808e063ce8ee636c8da60d9836227f80020d35d5b02d88c5755cc26754c90e2c28c7574fc32a0d956af00283d658e53e328083714f5c00a58e93d65af93db0fc96894f5d3d64f882924f653e34f5800a58e856a74f53db4f693e25ab9d3675495e1391cea23915d53002963a0fb96895abdd462cc800a58e832a103841a105964e5b095fa2ad80a22d88a4e2a396ae01a834e0da9d4f3448d9d751c00a58e9d3f59883d65a25d371ce875e25c5d2b19986d9581c73625c53df2ac8aed4f5c346002963a5a283ee0f583f257896625af8057043805531fc66a00f46532a2800a58e804201a806201696ae58195e2181885a1944c6f31b889e31f4f1b2c98b5d0a9c2a60a8803d3c5cb1e5b04d03340800d3c4c2a215d4ecf0cb84be1154d0b342800d3b0ca922d74e0f2cf8971379c606194c75a1944dcf1808a6e2118629360c7521cc897135acf3a3794d2f0958d2b34b8d81349c9661db4d2302e88c5346c6061944d133ce8db1343cd1236e4d072838d263b34ccb2ca8b2e25c467f08e84fd161cdb6134cf3e373400b0e38009114ce0e161400b002968900bc1a2114400b13496a600296c619f855600b4bc30a4857519fd64e0e7967e13496a6130800a5b1832e74a96060e9848a5ae96762ac81a219f44d3134968919fc45237a8d0e36d8365134c412598800a5b1848a59d855e593832e0e7967e12f9d2a58181a21148dea3438db60e996ba2ac8cc900bc48a59d400b5939d3e00283a65ae400b0e7967e2ac8c4a2959d2a581802e2bb867a7518bee3c28d0636c839e59f8c4a2959d2a5818ab200b8aee19e9d462fb8f1a3488d6a3c58d1a3908f123448e0e2b984d213384c274d96762f8800a1a5867e5ab4697181808e2a7864919fdd2a581867a7518a564f793d618080661a5867e18a888e3a68d2a39d8f522f08b565af4bc33b88ec22ac8a560cb93de2a48b622c48b262cc8a0e5b096622f09d1632a8b821b98785332dd1610a95f9002dd2a581870600296ae180806618a400b0e7967e13096a674a96060ce93da181808e2a7864e264886623e88f233296be0029d4b28c8b5d332cb9e5b296c23328cf9751c84221196ae382c6060238a9e193402f0e7967e3128a5613096a674d967674a96060ce8ed23b58d063438db23588e0a3c38bee2fa88422118bbe5ab86060238a9e194968a00296be0f98412598400b5a284b61d695e2002858615483e211e966200b80572cc83d1002c05659f8ab20cb850a070800a0da5d3f593832e74a96060e7967e0e996ba2958c4a2ac9d4621088465ab86060238a9e193867a2bb9d3e3b45d4759383a65ae8ab20e7967e312832e74f8a563c28bed750c32e0d95d3f3418db20d94dcb3ce8dc974ecb322d75d370e7967e12f832e2f19d2a58181a21168dea3438db60e996ba2ac836574ac39e59f9d2a5af8a920e383a6121849e59396ba5a296765b1832e2ac84be2f18b5e2cc966215783661159d3336d9d2f3cf8de974add2a57882b65875d2b0fe96891ddc8a213f476b1dd89461da5d2773482d5748c8f6747c9962195d1b2d0811e0f44b6f26188f227c4b672d98a162db5d170cc80a20da5d13350935f3d28d854beca822c3517b45e814e4d752eb74492ea4bc87ca4be52eb1fd87e24ba5d1320087ea1f59329711dc4670e5d0f0268ab20da5c477108b9e7115d0b0a39d070478971740cbd229f8c0173fcc0e73ecc5673dc5fa3c98f2a3895cf33bf8e5973bc9ae20c88f22315ceb26b880e1bb87a9504c2860c1540f50394122315ce77368b99738c57e720cc9a3258a491b7dc820c5829b0a6803d1b4c6de22686d1737c6061d08a9e07f8651736cb3a2cd8971735c91209c5cd30a2828e00f5ccf2448275732ceaa731cf423a15cc30a6812172fc6fe1ed5cbb0ce833e0ef5cb726d88c632e897172cc54207c827172bc9b219886ee20287a972ac9ae2049ca719887b1728c66226b88121ea5c9f3248cdd726c9ae205898a27b5c9726d8c363248ce6724c43e15e5c8f3618f4a35b5c8b14f891609d457326a828232182f209eccaa3658eba3d6426709e88a2099456f15c896e15b5c872aa8b1e2df5c8308a82960c55c7f29f8b0d71ec29e0c25c7723b85123145c730c69c5971bc59a7155c6b2e98ba26e95c67230889e03c81e2718c54209c5c5f26788ca25e89c9716c2860c25c5708582ed714c97e1fc8719713c99e20188e227449c325f899e1fc88e22705723042811225c55df5c8805a01395dd5c8d7220119635712ca6629d9a2d) (ReplayFast.packedGroup 6 0x26b89ed21bc83221b486320c886121ac83221a47031838701191c606191464b18186491eac9b21ea467718286750f4c3420f447af26c87ad1e9c9b21e947b326c87b11edc9b21ed4ce726d8ce5335c9b63354cdf26d8cdd11ec34611e5c8b0899c890c4c9ba0c45c5b26e9c590c1c9ba0c1430b26e83090c3c9ba0c34cdb26d8cd9338c9b63385ed32409ed179ec5c279e5d9b30a9d99015c3420155d1b0d09d19726c9027265eef00f81d208682697bac2867b9c236175831726e8315219c8fa265883207f88657b8c6161aa5edf0ba89361e148672ff886534bc8e234b9c5d7b6c6ee1db4d2f34b8ebd7b5c9b219888c57b4c9ae262881627c4e6b3ae8e69781c54a0899e055aec9b632496b9396cefe2208e5a1ab49cb26789c97b3c25635f8c557b2c6ee7b1c98a203876179ac52e79a5ec326a82060bb4f173c585f9361c87a3615d7338785f5395cf2a3954f472698c8675c4f1f3d289a63d18ca937bcf1e37b5ebf32189a616a8c1632a5dab76a9ebb21e887609e5eb7309853e31e5eb31528c6d7abcc123155eab26e85e20c25ca726e816e729484f20a884d795c9aa7954d8726a85fa3878e263d28f2a3618f260bb888a3155ea71859c113bdcbba3c98f2a3bd5ea30ce84a52afcc7a2af88c57a7cc1e31c4d1f0038ea23474df31718df175dc9aa75d5e9b0818251715c9aa16c9c5536cc9b636c4e8f73c8d7939cceba3a34e370658d5738d8d55096cf4a39c424b096887a0925e9735d8e2536ec83236e5e933af8e3217f4efb3bf8ef97a3c8a22308c7137cc46237c5e8b38785f94f6c9aa4f64df314b8df14f5c59208185f24f58e857a1cb9672a5e6f3249e6d7a0c5ae09ec9a609e5e7f07d803d79ec9ba08d829e0c55e7722f88ba13d5e731bb897179bc29276d44f304e82d513bc4ee23084f109ec27a0bb5e6b079822623f826d799c94a2538575798c6ee2094db31718db1797c90a7825e5b0a482cd782c22614b9e0975ccc0e1659d71795c2ee794d3d617e5e4f3c585f5792c46214b84a9791dcd20b25d2320c9d21790c82a185884937dcf4a37d5d832659d8178fcb8678d5e3b7648f213a4cf4a3a4888d78dcc2a30c8a49767dd9e17e5d1f20c9d1d78cc93a75f5e2f20c81e623f886538cce3638c5e2b3d58e7b3bf8e79583c0d25835e27034825571ec9ba1749c79788c8e62b78c55783c9ae0c79e0d75edc8275e564f16f964d787c83a25c5d7b16f857615e847675e5e1b1ff9e170348329784d72200f5e0f08d85d67165e0b078826d772c0d20934eb73878e2e3d28eba3618eb677282ed75ddd760818ebe0bb8d9b38d8d99781c46230985be13d4dfb3ca8df9780c25277fceae35dcf2a35d4c1b3088c1a2925dfb2639de15b0cf4a5b053db4f682ed77dce1e38b8f4a3ae8d863ad82ee24889c975bc59e75b9d893c5cf163d15df326e9df171cc9ba08785ca71c5df31729c79375c9ba1728dd576bddae3615def3238c8a2925d9b20e8c8a2f74d973659d9a17d5deb26d8c921748ce5779c8322648865778c8322195ddf29e8b5d217c8322175ddb3ae8eb5194cb261945dd77238251774c2063a15dcf2dc8bb5772c87a2725dc72b5850631e5dc32e18b8e2925dbf2fc8bfa2925dbb118856d76dc46215d5db3245826d76ac9a676a5daf3d28ea55b0c9a65b05dab2728ea63d296c33618f465b056772459675769c5be15d5da371785f2767ceb6766ceba38b5d973a99d933d28f45763cc2608d846214c84f5762c9a6305859e32a5d8707882cd760c1e60b35d7f2698c1616c8ca975ec3ce2925d7723889c975cccaa75bcf463d28e1e17c41d307781d200f5d4719886d93a1c9aa16482820bb4e531ac8e863d08e51732c82a23288525b1dcca7174d733a18f4235c56c30bb888a32a56bb1738cd95abc21e09b5677089826d593c46213d563b05381914f8ceba36553db17c93d73618f173d28e1d37cc22630d84f5375c21e71e4b6f26b8b6d374c8f6265886136ec99218b88612b3c51623b82552b2cace2b288c536ccc9230d8cd935fcf32282ceba35f465329e8b610dcc34275b432b5ab96a64f5967675d93d659d86525b18bc6002963a5ab96a60ca83725988a0a593842236e95fa04083c63748f1e37b845612e839259f4a0b0dc96624f5967619496c62f1800a58e96ae5a9832a135845637c8ee636f8dd628295fa10c96c22c78ab675c4a0b04080a24f883c50dcd3d659d86525b18bc6002963a5ab96a60ca8416103841a57e964e5b084d60288ab61159d320dc4653002963a28286522938a6a5af9d3a7514a0b2c48a0a5b08db25af8deb2a28b5d282d3d659d96ae5a99d76002963a0ca8dba5938a024f596765ab96a61358b1e598841657e80a20dc8db63cf8dea282845536ec40e1098f1659846535ab96a64f596761948dba135964e10996c22aa839a5ae4dbb5ab96a64f59676002963a0ca93da5b0841a1098432598964e57e856202881020f18dd23c78dba0d853db28196ae5a993d6)) (q (ReplayFast.packedGroup 6 0x852c8de8525fff0349ffd853c91e272614b23488ee43b614726088514dcd0f22389371850cb921eb613f398872184ecc16845e1162716137082825145dd1ea45d85b24e0613323b8e9a35d8c56222825184bc922247827984ac14e60b612724089f5848c806273611f166821626785f1374c0f214d8226733463b0a4a0c507ec63a07e8dd1846e1021b261173c78ea5045c11600f61132cc8ec1843c94627b610b717a1077e48ea5840c07634660ff183897183ec4a2325a0f72a68c0183cc6121d960ef3af8d5606460eb25e89c5839ddae71760e32c08c6d837cc7a3368ce22fe8abb2ae9ded836c8c20c560c30348ade35f446712a84b21198352830803d835dc5e78ec5a60a08ea64d79ef5715dc7678e8f2224e935e71560d337f8dfa4f8a0cf3d49e31832c28216b8c8676a4017005a0c1831cc9215d60c32668136749601f053a01e1e260bf2c28c7982ec9361c860b70f3857982cc14e0ba60af2668971801c2828015d631bc899a1d987620ab9d6182ace4a36b5f130859f1180be02e0ba5e9f33a9e9d829c6f61dc60a33668f35827c542099609b05397d5825cc92339609322e86d9823c3760ef608b19887a5821c0da0888269732ce9a3959cc9820ddda273607f036822280e607b22788c209a6077020864581cc8c209b606f25a876d81aca96193606705382f1818c65a72c605f1938a8e1db605b0c5a057055816200f60532669cd20b3604f1718ce5812c37a03060473078cd511dc4762f7604322688be09c603f2c08a49773c14277387b580ec916153827180dca9e3465d031289d0212c603339e8eb180bc8861e16013078a01180ac5a60a09ef57bbc2227bb60272dda0231e3878a221a01f24d82e9806c66220760172c98b61804c54a099600f3b48e4e2de600b22e87b50c2c5de0c24e531858982394884d801c5ae7b0600302086497ffc206053824e7fecd7639d5ff7041813d7fcc98e0b45fef263890227c5feb0a1823617583097f9c65a0538e7639586ad126c49a0b35f7723a8be221b86121ac9f761aa5fe325987717f7cc2631e5fdb01d80f57f5c1420c55f130a09f117f4c0a603d4edf0538edd7f3c5e27f2cc923365fc71e29fc339e8d917efc54631e5fbb1d3813d7edc88a3145fb322e8c797ebc52a19f5fab2b586d57e9c5d619f5fa324c8ca57e7c93a32a5f9b0f285797e5d72204f5f934d79d9278cde327154ee723c8ee57e3cc0e3295f8b15a897178edd7e78e9c7535fdf5e35f9ead7e1c29e0c55f8301b876571fca7e71f8a2a3005f7f1bb8b961eb5f2708b9f257dec1367d84e773638e763b75f4b16c9f4a75f5f772218c4a0955f7301b813e00880f57dbcb4a2ec5f6b3219f673038ca97abc5127ab5f631bd87657d7c20a14482557d6cae63568ed57d5c0761915f532a28c757d3c6f225c4ee308e8ee17d2cf5a4f882f57d1dd962725f432139cc63aa89c97cfc1fe3005e472639e457cec22a00f5f3723889d17ccc90e2c29f2f3d286d57cac61665a5f2711981b97c8ca961925f1f1bb87a57c6c9067c5c98e27c5f1332185a609e5f0f24d87857c2c86e7c1c69612c5f032a0864919fc37613f43830e0867d732df023134c5b3a69cca31686122f8886d7b7c25635d9edd7c0c8821a94c5b2b78c597b7ceae2745df74d79cdf3a989d1732ce563a68ade1a988823155cb31b98781725c46213b4f4b22e8c753d0c58a3cfc37613b4f3b1ca89713caca821904f270d583523464f0f3098c753bfc07201d88613bac0b22314ee726189ed3b8c22e00f4edf2689edd267c99e77d4eb72678eb51b7c9ba1b74ecb25e9cc93b1c07e7374ebb16f9c9515cc5ae15c43372ca8b5d00bc33600b4ea323f9cb10bcc9aa0bc43630cb8361274c99e274445b0cd8459115c336115445f0cd845d0dac32e0da43c70cc83c5188c6021884627180862518ac60218a47872688785214c82a214484b20a8849273c99e2734cab2698ca90bec9aa0be42eb26a82e90bdc9aa0bd4caf2698cad329c9a63294cb72698cb51e4c9a21e4478f268878d1e0c9a21e0478b2688789354ceba3544d5b3cf8d59342cf3e3424e9f3cf8f0d38fcf3e38f4d633cf8d61368cf3e3684e673bf8e65353cefe353488f3ca888d3a6cf2a3c9493f3d0893d398cf423984ddb3d08dd9069cf4a0694e1b3868ee93a5ce1a3b74e4b3868e49197cea21974d3f3a88d3d34dcea234d4e173b98e15381cee63814d673b98d65340cf3a3404e4f3ce8ee1283ceca2834d5b3b18a0d24fce9e24f488f3a6888d345ce96223465f393865d069cd5a069400f345800d7bfcc0e7a0cc860a09e817becab20dbc32e0db5ef708582ef26a82ed271c99e2715ef30a1831a087830932cc9a632c5c773049c7571bc9aa71b5eb72459eb5797c322797567714f9675374c8323744dcf0198dcd755c53a755541326e9411727c9b67275cbf26c9cbd190c606190464f181864d2f7c83a2f741bb20f81b927ec9ae27e49f726b89f527cc9ae27c49ef) (ReplayFast.packedGroup 6 0x14d867d8c3c4b21288bd211e630b0579cbd3e2cf8a3e3803d8c1cfa63ea803d8c0c29276162ff03ca09d747c1e674762fb078854209b62f7172a16d8bcc9960a49bdb07f82cd3cacf2a6f662ef79b90a58bac98e23c81fe77845ef16085ed891c23206a803d44bc58e165912d35fc8ee35f5f4b0859f49394c8ce3945f5f167a2454dce14a4dc5eaf23b9ead20bc8ee7d741a720b81a58b3c9b68b3485b2a58859870c98a87061f31bfa1f17dec99a7de5e6f1719e6d7a7c9067a7430b08d8309552c8f255254ff0c894fd8b9cc861659f65766c472766618b2dda18a32b62e336582f136ec7b21eb867236e62df0a1831a0b356af0c696ad8b6c4b21288bd230061931fc8726864a0e98b5c606265a2d307f88618b3c836182891630788c58b2c3e2644505b23888d641661e34118b5641c5ec7265a1e1261c6061839ec5217c8f2261885d8b1c98a27d62c3181a1e18afcc9e25c62b707882c58a6cc0e85c629725b82cd615cb7605398553decf7a2b78f71875c60618289121b561d3875a1d18a4c5ae32aa26b22282ed899c34a5d683f25cb625726d883618295cf30d95cd819c5ae819623b2468789878c8fe878619b25f87c21b9a19a83a61933998eb1837c8fa80fc9962185d7724588361828c26573c22623155c7145a19156ce0162d68b2a3355587122856d552c986218485b216864d54ecaf680f550b2418cea307a0de7a754ff263a20153bc91e24e9d75510c01250dc02204f4de70208a8e37952d353b83d6552513350d841244ca29946ed50a0f5957144ce26a50d842e26d89ae0e994fe33e95c626b89b689a83a653f8cfa510943610491ba44ca25226c895625492d256c8c4a573848a15fa23953fc8b2225a22e31e544389aa22e54e543744ca22e56152d34b48b764ab51bb89489b64b9513389489b64b9a296162a252255895246e8426108840e15e943653fa2b644c51bb46e89ba894915946ec58a89488b222d91ba899a29213f51bb16c858a2558952895857a106841646e85b226c91b22dd814e5106297162895625483c215ea2958aec0c606562b726c89ba16b914e2dd915144cc9b226e9132053920d8a5c58a22c88b68a562b312185758a8c40e2b46253894a2a189cc3460d0857d894e26a88ba272104a25189ac54215189b626b89ba0c9a269743c32e74362af753834d8aae27a15d62a726785f98a8e22e523625326b88b626e8896894832609c83a28a6e22e8a6629f25fa0c98a6d57254283d652c55c355c950a0f995c18a5e25619fa29314aa25589de2760d3628f76f8c7588ee23a561628b2f1845d8a1c5420c962830eb827189fc2827b0627b104857d88ec8b226d88b626ea23989ce272561627734d8da989cd53a17a9571895c9b626ea25689ca24688fe23e457627389589b626e911e471a26f16b918d89accf25235ecf0819ecd721c77e7216267255895276d5f133059f11898cc62300625f753a2252facbc62fa625726ea256896c5a21678596446625726d89ba89591aa164912d895c9b626e858e1669149894c9ae26ea24f0788325892c97a832624716c85aa44c6243026a21d88fc5a6489623b179841e13e62372f1845588cc09a0db622f26d89ae33d622b2aa8ae9889c0a288762230288361887cab60da621b028a2172ac836983ac8ca83a621376b82f5883c36a882caea881ce96371620324289f587fc91631e61fb129885a12861f705b9e7987cc15a73046c71b18a8201d864d7cbc90e7cb4c6b29e8a8a31a61ef23689d187ac87222189c676b82ed732c8e62b79cc9879cb0231d4ecf2f18ecd878c1e6218619f237a19e27461df3be8eb1867e19e3ac61db19e8b0d86fe1be67097620fb9ac986fe1be0f883d65cd61bf86f99f5875e1d667883da5df61d70f883d65c961d36ad97520fb99b186dc4b206b84795d6d75a86d974a0f7971986dc3ea86d575b5e199ea0f69abd5cbd72e0f883ee66e572f5d683d65cb61cf0fa9b95872c55e6b55acf6b385621559ab96b3db6a1579acd871cd563af61c320389ed86fd78e0f69ac986ed6fe0f596f986dc3f666a61b3036803d86bc97e27161ab25f87ee2714167059815a00f61a705082020c1612f0858c1223785b284ba10784189c9868c2920b5619f3be8bb1866e13e3aa49273648e7a36389aa2494e8f23b8ade03482563a386b1249c14e196888e2498785865cb96727619323b8251863c2920b4618b24c8781861cd123576183252894e15e5e3f0df8ad1383c822283881d36ec6fe00f4a0f23d8db91bac07a02088610b6c3d27468e0d0a6e1660c4830e08c82990b1c2c625382d9197ddee3369e3e337409f24986e61ba8e92283809e197617f23889c985ec34e2ba8e9636b61770a1899a0b36173321a11585bc29e0c360e722888be1b55ef78399ef585ac43e0c560ab82a8621859c22a71661630a182cd857cd363b6615b1b98789855c9663375f3b08c9f393cacf2a6fb5dd70859dd67bd5fff1969ffd854cc123039205))) (q (q (ReplayFast.packedGroup 6 0x1c182921ba92960818e8e23ba0c246d4e5314491c10ebc70639a82921ba898e4b583ae06f9ece141851291492960348e510ebcc4233b82921c182d681d9ece141851291492961418c427a9861674098b20eb82465ad5ecf0819ece3a39295914e3aa46d640714aa3a91bac1fe1ba5ecf4a49ece4b046eb26386e97b3cade0348c0e7b346eb0b588f21baa405913c1325f1644b14582063c7615b2dda15a39f8e7a3668f560ba893a7e3611b2048662240a11a7514e8f1fd8e8d911c9821b84e8f1858e8d39ac70639a85166d0927e1fda43e4699cef2d59ced90fc516081a43d910c616498643f304859a90ec45e7e7ce2617e5f0330d85da3395cef14a8b668da4ef714588ee30385a27e74e6b08192220a08ef64af89824b58e6a4ac86e605382ea3629b0339887231fd81322d5872139ad2220818ef60a092be6c092964b589821fd813239a81420ba9d120635b0326086164b58ade6c04ef70819efe4b98282406901e23b88328baa2d223c81fe2f886127c091c230da43a07ea4324b592b21fd86e60538ef60ba86562208d8a3638d9273b8e623a68e7a353823a313878a2b58b722e7871e06485da04980c63389e4627a86d990ecbe2184929603487ea4b59cca352a43704c8195396c142063493f7b38e5a35e487f26a86e605387ca3bd82ea21f893e362643330d898e26b9ed6198881208e8ee227b9cd21bf897232f87a5904ccbe25c60d330d85da33847271c99101003c00e35981c137ecc121438c51138ca7a2c3445f1458e9a35d8dfa7ab9c765718ace13684e22f181a21175d7f04c8b561fda13d6d0c5168e147274b285160819b4290c91f2304a4361548726173863a1129d338e284d91c9d1f2304851608188ee4e687268dea4128349d7e3c88d6e2f181a21389eae2b3845f1179d32743643316691f16d0d2ca1458c4290ca43679b85be33c852a6d064374b2851690a64334b28592168927279b9399906c94a906642f12c8a8a8b6642b8e19271909c14e0ba9fc2856642333f8cd98ded35e764a379907c28e25c521790792161689275907c59216b92cd8a5c94a8a5641b25b82d58c6c95a1ed4c3f28b8a3e30fa3518afca3e28d860e8af5dcf2878a2e2c348d324c87191b8cade1859b010bec6161f98ade23489aa0a08c867d98f4e3d48f563d6a31a3958efa4f886e21a986562219dce0be5ea72b79ea5905c07a8f1641383485b21365f9f3148f224d79d927e79ec186de1b6129640f2858a1a327640b02082d5901c8f277e9f2255264031b08efe19260a30ac8971715cb320f44727440939a71591f11c7c71e24687257c0dc76828a0291afc6be7c063ff1c18b658fec29232485798fdce4636a834d8fccbce327592f053878561ad86a64b63ef2858a32300586b61a824658963eb7c98c363b8803e0e184fd8f9c06e8f163e32a58082346638f081a0b1125c996125a38d8f7cc3633863db22589718f5c9b6746810e25c8c8e0f463d32a28a8e21b63cf23488e64c163cb19a86d98f1c10e04f63c3265a38f748a38d833cd8e83363bf19c87b58eec99625c63b76aa83e66d763b305a803d1ddc89e1dd5f270a29f258ebc6164755f6b16b9f6982ee0ba7b05e670a48462799856e12882d6891c10e89163ab0dda35d8e9dba26bc83e670a624701f813d3eec286716830e041a2453edcfb63ee803d806c6d680686d18e8c1421ed639f14d82718e6cebe1fc8e358e5cb9633989668e4c7ae1ed86622095d0726d8c9274185797ddc0d27dd5f0b77888f67c2638f1a5886d896c33a1285d1f23f9d1d85fc35612c5dff77fa17d593c89e228964d6c5c2067a051ab81d9b16191514b166859246a512f896912e4525d4724088127515cff1688f1e21e9cfd361c2821648d868e04ef71b9814e0ba9fc21e14c573bd8c558d5e356648637f4d79d928df638b1459dd737d9e8975fc20a0949dd635b893a7649d7d8e1c5824f563830a08592795636b8da992d8dce3726514f1f30385a217e9e56387893a3c7613f17e9e56388892224da13d8dfc5a28dedf6624e9ec18ddc5963c5a2e58dcdbbe27a9b958dbc592081a27e7238acd8dadb5e27a9b518d9c18e350a3634d79d920bc893a7d9635f16f9c958d6cb5649f62d326388f28b45cab23b85163154e6b2d59ca272a86e22dc872239aa34d7b3c8ee7b363576cb89ea6cf62ff0a085928b8c5828b85b031fd81322d587262ee8e6b39a8f0168cdb026ee83d668c5b1f078a2fd6c5c1f60b1580f60997f60f5980d6a6da9a6b49b1e1579b6d6a6db166af85566a65b17158855a6c563531828836231634f2d58bb18d2dec623f9f227475eef2289eed8d1c41210384fd8d0c46e8cfc21a06e633b22488ae09b6073227a0718cdc222030633319aa0498cbc3460cf84f944bc59244b632b1b686ce2a08d198c9c1e27b1899623f9d1e2a5864a1ba82c58c8ccfe5ae631f0a2834611e8a3e734631b20a898224f4e531f98ade39463172dd8cb278aa1598c4c5da30d8226) (ReplayFast.packedGroup 6 0x166845d07ec50e14590a5071c8de143a11d003c2fa00381c60c88706361a32624281e60c887067b1898e27c9dfa2a5a40209a8222099860607e849a4069cd1071c1c636182fa00394fe1c18c421878cee0789006402890a263832227c94fe26b881a150a2fa821a33a09988be08680e600f9e461bf9f960418cbe1ed4d870be800e242898e0c889f21c181e23619ec677ea32607e86c2099849a0a3813e0b14d870be800e79781c639481c637c937a0be800e79781c63614e5314391e937cc00e18782f9361d31247a88e62b78c1273e48d32ee8d563c146e316ca26d071c00e0be89820c881c64b59b1e1b89295187c3226c741c70be800e0719e5e14385060c881e209988421c191fa6c780e62d986464758b567ca41c700382fa260890a0c881c618788d28e08d03080a2f9234d1a649f859a08585fa7959b02388461f0be800e15cc98e0c8a301071c00e79782f9003d2ca003850e361400f00392ca34088d1003c5724b282fa003850e8c591f1003c00e4b2861e071461b1738619187c5ce18741c707191f115cc5724b28d86304850e1668e664c54d8747c8d03003a3120be457315c92ca856a32915ce15a4b28572234d1f2085a38249c45730be8572003461f1669dd6186c21630484da112863915cc5ce3248292719857a106a095071c00e37c82f9052dd0625c400f4e68e528da92ca0be814a0038be2747a3ce07187ea361850e312919e47886163d341c748c9f12473400f0528c0e39492168da92ca0be82421c1800e36185061438e8246782027a0400f8f381c67c4800e18791e1071e3ce48c861e496414b3038e528da92ca0be82421c184b60898d861418e828f388d23128e8a1fa8f52496905241585727a08f4e078814a051820e29b861a3478d020dd8daa3708d5e0d3836207198860e998713d4ce8a1fa8d861c182fa8da82261418e822348c4a8f392ca394861649c8f4f303a2e67a08f5222198b13a2e36a4c54e83079a13d234d2ca39492168da82fa090a3ce0039376187c7ea3038982185884a3a08e8a234935e764a36273c817632a86aa24e88860bb400f8f38c0e40a923240b93068b985727a089823d3814a051820e731884a851861e0034d87394a36a4b2a39e4b28d86394a37649a639f8dd9231399c8e673d4e533949399234ce823a29d9239988d232a4e538e78e524b2640b7b1a34a26581e6902639f8e785060be8706078a43316f9e658e7c2fa8c592ca1688c0e3c7887a73d636b4b2a15a4e68e538ca8e5247c632b14391f18c5cbe2792c1e2792615b85682f98bbdc668c8615b078853584fc99623fa34a3bfcefe09c45c730d85c682560c326588fe079a34a3bf872514dc22603c85367355ea7179995d7a1c1e61c9c2268e742fb0be872573fc9321c85cfb1669cf9394c2163c74d872b79cfd1a9c8e626086162128c4a1a946eb3bb8bb90bec3ae394910a0be86ea43d898236190ea1b9814e39bc7f604c8e6e1c84d87361850e429a44643688122e59f02259a089361c7f636190b23248b967c090a604c8b567a94d87361a13e2b781427a190d91bac2fa39483ae1ba90ea053a0c2143a2ee8bf90b1830d0ea053883226389ae1c1a13e42c8292324a0c225c613f0a0859279482f11bac8f220c82fa0eb910a1fd8e523df8f821ba850e429a2ee8baa2d242ca13e07ea43184fc5921848be244290da7328e2675fc58217d46eb23c88320be8e520eb910a3df8f821ba81fa90c90a6166821675f5b0324d9b011bace520eb910a1c190da2b78d861ba90b10bece520eb910a1fd898e1c18c424458cee30385a28c590ea856a13e14390a60be8f2b240881227b42fb43d8c0e8c590ea1c190da0be8ade18590b216f8f2984fc5a28dd8f1e84f90b20859bea16f90a5856cee6204a1598c5c7f6053a315856e2d2184a2ea2f890da1ba9cca42c8f528b9613f16885fa73f8f1e3878ade221825a76490da862881243a5cf773d8c51830c5ce741cc927419fb715e9ecf2d087017a9c59a085a13d74cc1761aa58b339586a53a3ce9a7ed4e6b053818d394c3ae43046eb0a486e90ebc98e3948e8e39a8c920eb85160a4870674c87f662c4e8f39483ae1458e6a0a4855208187061ba9e6e74ca43e47a8e8e4755d3339a8e5279b83ae32482921739ea618e8ce61128c0647e8516081859a74c5ea7324841a15e5cef23c9df9394ce520eb851639a82067a98f1e26389023108cee27b855290f920614587ba1c19ced7a9c3ae14582063c793a531fc60a31f51b71fa8195394c3ae14582063c793221fa80d22b38d7a353a4350ebce6a0eb91b679b8e5226392d60a487f6324870662cc5ce2d9863a15e8b568da83ce0f2847e62c82ce27a841a72758b326b959e0ec83b625c9d461c04e6f0638d5639b56b761289ea5f846cf8ca80821b351b74b583ae24082062638c4233b89ee1ee88124b992b2053a15946bcf268f884b10ebce6a0a487061ba83ae79b92d65ad851246da44646b56b74b58e6a0eb9e6e)) (q (ReplayFast.packedGroup 6 0x4d792963a9a065581c99a20c96067b1607b03c9cd581cd1c24afa0d648860671ff89d1818ddda2745e7f0f29e7d79cc9b279c60278ed9b3d7b7c7fe0349edd61cc14e8094c5b2378ade47887fa3ab9872316415f057a3b1817c99a25a82ae1dc604f22e80c17e6c99a06f82b683c884d784de127e6602f2ba8622807ce3e3b55f9b1f7a01d7ddc14e8085f6f3378b728d35f2b26599317c9cee213f5f130769f257a9c6e625f8721787c6ee2029d061db8b727db5e13221878d77ec1fe7dd5d5b07f886d741c6ee202a08971be0321e25c672929c827875b1f053a02d64cc1fe868592b2599f01644c8ae0889e11630c66e231588714b81e2099586f0a99f9a00f560f0a4a27153bc3de63d53db0138a6a0d3534b03186ad428c50e14590a14bdcc36813485b0228859478c7fa274514b3868dc5075c8627c89de1071c1d6071420f237820d439c21616682f5083ce1e38b9d92776820d431cda20d3502b0d1833e1404fcb16891493f0c00e4314f530509cad3c7c3460d0856d3a3c3d66444e7f2528cd9374c9be0034d871739c9d34bce7e36682e9340c4e229e861d2abca8e2d7461f2898b5d186c61a1fe87ce4d2461b4c287da4bd421328e8b5d07ec8a243240bb02e9d59051c52a432409f310809e328861a05189be07e854240a861e143821107ec1fa2ab4147186809e1688ca231082de33c995e1798552104842e10a841e64499925f998ea2c78146889858716183c52abcf1e1bfc20608590a5186c61a797809e1688c423288cf2657837663a841210b842a64499925f981022c7a22636d84d22ab83c5186c6fe145861a02785a22abe2e63d7871b38c9d7d1bfc52a0278ca2310861f33b99310a8d23a9109245084cd86476420f8539f65071c2a28d0409f071809e083890a160859217d8e1e4d78d023a1420f08381c616481fa084426b8178765083c09e083851609a9e5e445426b08385060718c361648282176837613f85820808d95083c1c6027820e7979b42445420f071859208341c702781c6143826a07e94ee469426b071851609aa312186e40642c45ef1d0a07511fc59a0859e55071c09e071847e481928e53ba43e445447f11f94ee24289be469898e00389f249187ba205880e48e8e8e494447f17b861a1739926478847e18e461b26f858a16690a6478800e23b91fa06f91da18e9e9a7b4847e1218d7a475992263088023be8ade0fc8bb917bd1a690f90b10bec3b665441c702781c609ae4064a341c779781c5083c5da14a9925071de6e42c83ae491927e7b4923a2b7852a64a83ba583409f027939a07191f2143859a085820e0a085824f6420f49c91f2166850e361933a73e91028e28619071c09e4e681c6145a31244041c7027939a1bf9272164a42a440852e741409f310820e0278cf24819886143855264c81c6717a2f24e041c73ab826a1509115027c09e0be88de07185061439b1e07891d609980c61ff89d23a98eae4d78e563a188861ab8ade47e41c716085920a088de17c861e3ad8be225e81c50bec09e31082fa141850e46981e271942fb310809e17b871a8c885ce0be471b23791a61368dfa078868b1128be215084a917bc58a16691a68c882fb078a30273ea07a0b1a3e6860409f07e809e1648213084935e38785ed084c5920a09c6e89f90a5027c09e31082121738cfe657421323791a642c8c12085845e3638eae3d49ec1027c1fa2378c4226a858a1668fca3f18fc23f390a6469a3228bc82920818c9222788ba30191ea15e8d2e20a897a71783ce0318ea63aa8eae78d8e923988e9a35d8a4e72a8c527a68ad62ab868a2f9884606f91d679682c61b6899a04987ba476809e1c6420f2378c4212d90e679a852e8c48cf24e09c5e3a98eae4d78e5637493220be8e86221820e084837663a836236d8d6209081e2099986e03181c20198f431ff86a90bec52e4a384623d082f9775dd1206450e73109dd61bf8cf244585164395dd777591166d0928d775ddd677e851642c90f60a0859225e9e473ad9d7d77ecc4277e5dd707f9dd577ec52a33f9931775cc4226582ce25b9b01741c5da6495cfb266a301719e0728c85bdb1ff81956c0cc36176a42162cc9966f658870b7914a33c9ea509ac20609a4acf35b8acd61cc1be84c54ef263a3014ddc282819525b053a2fd48cc5da8fa51e32639e59473d7221c050e714a9931365cd960bb47bf1efa061434ddc27c050cb0dd8c3617684fd415ddc2825505323785a230382068df94ee3a98f5209e502b262902940bc62e7b1502b33ba201402c8a625c500717386393c8c80e27c4dff1ffa1ed136cc1208584d9071c1c617c91ea2679d1e08190a5136c4da37f9dda4f89005187c5f2389861e2674dfb37e8f223cc935e776900771b8f5324889c93d3ccfe36c4e8f05388e6304859a08589260bd4e8b1f888024324e8343487d643947a31e888c5399cb967c04e5316685ce6574df308182e91bfcc36310a321187c87a3a342fb16f995d09acc12) (ReplayFast.packedGroup 6 0x26689be33f8db24e792de47f880678782161668ea64d79e460bd93660508b9640241c784f80de26f8cf607188da4b98eb678192053add08a4218292266821616688664e088ca25e9c5e267a0623a985fa4db935e14189b21bb82f605081e23ad87b640288ba19b8c9a7d248db4ea81c745d920a781886681e891626681c6078854a03aa1a2049813604e90567e48d423a99c5e792937a23688064c48f52063505747e8fce47a880600f9c5e08890563af607b4d4a10a47760737179c67719902e4af5f4b24581e215280ea76f8c71482d39e2019e1e3a99f9248291fd787dc5e87b937e40b931d64cdf92787517764c9e0681c91763a9902e71985a2818891e7d25c67551a1ee4a559334b787de168a0627919c663a9902e87b931d482d20a64c56c316896c1791c7de24c51770b7a0723a99c5e47a917679160737e491c21f785a224c606737f93017d2c14e1f79f4a87b91d5818c7de27389323a95f6f26682d61d088617dac5ce8254cb34d79d9232b8cb224ea2697c3c53a31d5ec33088c79791c14e1f79f4a24c891e787cea62735e037809c4d779c60e1818771769ccb2220a18974cdcae10c9d0573fc57a25c841610688a61ed5cd71bba3bd719c97a4df5c532489ec109ecc1609e534b23e9de5478e0823d6502b26f83253adc9b22e48b8a7199dbe85f4dfb11c953924cc25a4d7814e0bd82f22219f0d1a9c2060bd468b1f7936518ecc36176902a4344537150a079136c5921c642ef244a0e609c42a34d78e6282e40df03789be0b7a24d037c2de26f832603782a214d82ee136897e0a0859279142ef16482822378c4e18e82ee25f89ca8328eb63aa8eae4e99cc639587ee87a85fa735867a1a9a0c24e042ef23793460bb933d18ede1e8a79205136c4da8c491d9136c8de37e868a136453723791e23a9935e80a85368c491c114dc8de4788ea67649f6a4b942a30b789be0c980de3108cfe4d282a214da31218e8c4e469463b237897e2728eb23be8c921738cde18e8b7211284da47e87f28d345374919e6e31391d90a8c8de714897e2728ea63aa8eae7648e623959cfe769928e30385a28d887f232a893a24c853687aa0c20a85cff31387f285488de25f89ca3aa8e6248191fa1689cfe8455c534919da6787534b31089be33f88de47892d63ac8efa4d292a2551922232485ce7db534b4d29da648844db237850e16684d90a8d2461fc82a248e9d327145f67143859a17e5e1f476a12e4d15da714ba4314d2d2e684b91c1478c9ca25f92a13d0c6f6048420f20da0fd037c20e03782de26fa3120c9471b1c68ebd0bbdf6a201a0623d640df3d0a13e037820e0bb9da63af8e32310993283c928d0bbc5a22378c0e7928ea64d79d927d9893a0bb888632c8b728d881428b98eae3958c42078852e64ca06678791e249f86ee1ed87fa4d2a041819dd928b99e1e2b7927d792dc5e27488064de5e1f1689d928d8a2e605091e272b9239769dc5e4e05cd714d932164cc52e0789932792846283e5ccb83d84a164cc2921189da5478c14e4944f43083a13e0379ec61849d1e2f8902e07988fe2378f42735993247893a564cc8fe079902e7478be27b186123d08eae4e987fa732520b14b9f127b1863e18181e623f899a64c846204da1fa0ce9209735c8fe079902e7478be27b186124c88f432378f4227496071ff88064c64f432378c0e16882263a98eae4d79d923a68e567d9a2e6314893a14182ee09c88860318f429019239551c8064b5529b55183d653a520b482803d48cc7721da86ee208520b0368725037c8de037a066083a13e3a99d924829f6a8c492e5482e13e078899a581820e84f852e04d813a7c4901e406922200f90230e1a35d03ac34689640df84f81e20379c5e4a58a0e4af40df083a13e14b82263a98ebe3ac9d923558efa4b5920a7da80de078899a4a588067359e1e031963a4ac40df14b82260789f1204d813a03a8c368cb90222449cd689580dd408cffe48c40eb408929a03a9cd5482c20e84f81e2266920a581e1a2488520b14b82260789f1204d813a4a5901e4069209408d29a4089026482dcd6037c0de00f482b1bb87ad083c20e20a8c4f14388de085859a8a9482b08388de84f92d620a89ab20189d120ad2d607888de81c829244c899a313a12e304821631089be26a882a4a5a2ee4b9482b31089be33f8ea623792be20a8e924b9865a32492b21bba085313c1e284b88de2838c4e4789295313dd1e2f881e22838c122668ea63ab935e3a6a02a3138ade482929a0a4a1a232489b6581613f26f82de0c9611f08195c5390cd66390484b25e8849402c6ee40287b5083c2de26f8326470820e47e88de20189d23af8e32469a0f31649d7d821c97222a8cda10b8cd5415cd568ae82713f1e272415420f07881c6266a1a2049813604e91c2083920631089be33f82921738c9215e841a337420f168820e47e8fce3f1803e201a36617e814214180da810837a8cd4e6b1f78e6981cd1c2488a07280a8a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c8c98a3c847ef1fb89cd3eec1f63ee60c314e90c9027c32202760bb3078cea5ae5f4f7d38a4920ac80e20a6023321a021821c98e0c789f55b0c2065b0550b1769509820c54e7545cfb0719cf97c5c90a7c5607b08781e21529db181cc0de0275f472379f468b960631709ef16c7c5d66c74253082851209460231429d6d7f2dbbe67d9fc70f79ac9484d2124bf8ea57f0c2360515fb38368ce5718c8ae2249c617e8c4320c55f9b2fe8a7a31b5f533078ce1778e3d221b9de21d688f68005ebb2a0864d78ac70a1a486213a3d8d63a39949789d8fa64d855615898f576ad9460f59909765c3ea63d58fb155855e63e575b897834d5cbc7b620657135d6972e0fe83e65c44bd72f5806201a98952f5d87a01999dd2f2cbca2f584ad732c1a20725cb729c80620d35be7297834d116c4be116595b6f9995a27a9bf9724c50a84d5c6f24089ed719c8ea78942970a583056c7c23605b961b0a1831546ac706210861646a96195b0c282365536f06881c14dad69e1a79b8d4d9c036007813d006c032006813d4d3c90e24188254b8c06a38f8b5618852c31be87b54abc7f204c88724aae1c60635267174829e7f29c9e230a169116cd1235aa23228184593eec2b63ee52572948ab21a88baa2ba524f2969d0e492c622431ce3e36d488729d90c51abc87a22186ad48ac29e3249c9277a52272cf83d1483c9ba0a1820d47ad0d2765a2e5434c8de274502f0969d921e24c5323b85163144fcb2418f0326389ed34bcb322ca857932dc91631c491b0a1830d236c25a4d79b1d21cc97e1fc89cd1e0ceee3c0825a77689ce274891a21c87811e2c78e1e288827e847933a99d928b98eae303820a167845d0bdc7de4898ea62368d2d0bcc2f60bc8886222893624e879278a8cb539acc923354aff1a786212b2c90633a89f51aedcca12a468b0a085920bc40bf02fa07284f40bf02fa13e8c48ea64d78fca80a91c105ac16a73544db0898c261a240bf3a98fca4bf92e502be13e02b87de02f9c5e47a40bf02b87de20192aa13681c602b87de49440af02f80ae1ae8592274887a3a1935e3879d7d1aec0be13680ad1a2c53e8cb40af02b92b119fddee43440bf071925202bc0ae02f82eb164a06102fe06284f81c602fa0ea37f923a40b926102fc68a19f858a02b859a30789b684f8916071899a3a98ebe4898f523558b72339895e259896e4698ff63fc822614f84fe72d8aca02f8e6a77b86760498afe18c9f521dc40af818a13e02ba0ea71940af1a2867e1628fca16982820538c1e84f89162668ea63aa935e09692263d49cc60ba8b72080887a2218ce68b38786257896625b891a72d88664af80ae19991c214fa32e13d8eb677b8c7618c848e2a282721ae876102bc58a16989be2089f9a4708c1e26d891614f84fe09c80ae2b286753f2c1c64884eb72bf8af277b467f84f81c619f8eb63f2a0ea483936e484c2823219eba274520f492902e37f92293f2c1c619f8eb63a98ebe38c8fca75f92fe4ad4fcb071867e4944eb73ad85ae16492b53add20e168925519fc68a19fa0ea3f28eb616b859221992c13f2c67e83a868a0718eb62199266168921119fc14e84f868a3a9935e24c858a3f2828280a937616482ea4718202309853e19f4fcb071868a84f8ea624c8fca14f8c26162822619f5227096935e7dd4fcb3f286e24894d2f27389d22468d2d3d4c14e4d7825a24c858a3388b72808468b037868a03793668189c6e3d49fb20378592169a31246f4f5307180de4938f521f79fc13d4c0de7ec81c649392e20a092ae4da8c8676a96c225e8ea64d38dfe3d45fc303792e27f09fc5493d28a487924e168a0671f7a06324c9fc73a98eb54b8c5ae4b85fc34d7937624c92e316492e17ecdfb2037910d7ecc24284f5df777da27d7d2c0e28cc5e4b0a4a31d44bcfca44b484b232884911dcc2e11d446703a8465787c7e22ed49271f58925784caae1d95c6f0719be3037928564be00a3384b471bc8b45551c0c64eacb0a1b5538321993114d4c89a7ec52ff0a09d924d78c868a452f78fc8c9e482cbda12a50876f99be22e79bdd09ec21609e4f5340b92fd3adc14e1f7a062274892224688720bc9fc264b4d2f21e8d2d236c92227341c784f88da07180de42148db84f81c603788da3d49e6e4828b723078916266829226d8c9208392f62018eb684889d27178922246887a47a8d2f0538d2e1e24eb72018b723078ea63af8eb20968e323be8bb62b58eb641291de16685fa2e38b86141a28d3adc14e88e8eb54bdd1fa4d88216166814e1f78eb60bd891a7f1520b3079f6947ae06640b935145dc8664de4f5384f80de07188da0a4899a45d92b22e58c9279c88324af897a30792f647082163d451775518c1e324814e45d8b723ada0722469c6d45dcc1e825858a81c9e463a94f5332489b6825858a79c88a64029f1e05087ba3d450872368c1e415cb967da4f5388489cd3adc14e1f7a062273858a3a98ce64d7825a2dc9e11236cc9226d8292) (ReplayFast.packedGroup 6 0x3d69dda273897648349cf41387de27347c3087a2cd1e1cc066c5423f413823e1548a3628f94ee60d8c861658faa327828648389762638996266905a418905e4119c5e1f086e63a9a13a845825a3f38882175878608d9fd560dc23e4224caf3218b7632b54ef413823e4229dd23668f5e1648c8632b8b7641c423f7688c1e26d824200e802a60d823e53ba03623e8fce1638faa418905e7fec2827bd5837768904e00d802a3ea82061648e864d78ea6219905e717906233a817205385da60d5da33078242413801e00aa18a76890623f39ffa24380f640e87de03488220ca6103181860e2668761768c58e142a18a84090621609da1862c90633aa085840d05e23ea2d5083c9ae263829208360b3309a35163fc53263f486b2ff88fe21a603726b89068d45dab76aa339800cc267fec9ba08da3517f9c95e25488c5271d2aa2715fa726289ed619c2066195d6716e9d660f15f9f3329ddd2e0cb1e2e05f2326682d1341c32e2ad8d057a2c20a788445f1178e25788c0d223a850a7e7825573cc59e7329e893ccc5120828c12167a37690e4f2f0819f921429f21282c6da1b4863631f46af0348ade2009e223cb8f3273c8a0a1ab586f583986d7e1c9721cb9f955abc996126c1e674788fe0c6828612696ad21ac1f221a5f2335b9c6578bd22a7e15dcb07ca25d769c59e7e4850a7a25d734bf9d710bcc7e20bc5ccb764825a2dd87e276942f316882f11e2c21e86242f32dd878a05382f1648c16e8bd491b10c842e246590f050858a24659077539d0d63fc2363099fa5249c926223892e82c58f323a9dc9636c5de8f758bf05387d619682067fe9c65619c8ea0349fe5618ca9684056ff0e984a52aeca7e2ae4aff0148afd53bc02a00e823e8d453df07880e92aecc1e7d48aba3364ae3296868e2e986228078ae12fbcb2637a4a831d086bd298ca82800410b53b810a2d2a339042d3de2fb8a620f98b4a5bf993a64883a20e9838e58499426378ab2026810a64f86a24958ed23b68d1234d836e12f99161219866582c24601280d5042c07e1d0a03604f8ec6265810a0b353df53b8b4a0e7a3394d2c6467c89cee2094f0b2aa8aea8c88ed13a7cab22baa2067454bef29883e653b8b4a8ce83a20e9838e58499426378beb2ac869e0148a664939d0e2d5a209298d4ee62f8a620e89609298cbee63c94ee62f8bea19e8a62643849e122986263b804a09181a20e398da0268e9d2fbd4ee0e798bd298d4ee62f8a620e398d9298ca6253b98be2fa867a0268bee618804a09180d634e8e960e9990631293dd116c1a21164bef29894ee62f8bea19e848663b84be0e999063128ab28c99ef92fad4ee62f8b4a8d2960a0e9838e0e7990663698f22948ab22fa98fe2a7808e1938842732990e312934a12198ee12f8bee88c8d123c2534b0238a9e732990e312864e1a5899278b98624d2824643586a264087425bf5ccb0238a9e1938842216848a61898ee01282460689cca1168d5d2fad4ee62f83a6641838e6368ab28d2960a026839e63c80521a78bea643849e122986263b82460688e9f035845a34c4beb1a78a52312a0e62bb98623b584863a78bea63b634b53b83a262f4e4337380662118e418d0e2ae0da620f2ac80a288362bb1b0a2ba03d61832ac80a2860628b068a289765ce4a34e80d55bfdd965c096fe0f997098ced8be63483e66315d23020864a7488d1976addaa53bc3f253b48872218ed58cccab2860632f2aca2318cae32a62f83ee63d632b0f883da631615f2bba15e03563278818aed8c8cd12743631f0e78c6d8c5c1fe8f05d97765990a0f89945765c3fa7654e4339081cd8c0c67a03d493f08188ee1458ade20080d224f9c65117cc1211746af1ab9c658bbc90233ba08532cc5a232c62bb8d286457c5c3227c5478b3668f5e3648e7a0538b761e260bf2438c2614ea0bd8a7c8760956293145a3758a3cc8632b5ccf3558e3217e819214180c673362730c6821e05b941189bc59a169921989ac5166cf5f8b1599f89855cc1e7f3592f855992d897cbfe4d261fb2c2a1f9798de621ed625b0398271893cbfe78b623b4aa89cd6f6c0d26f66213087a18a10a9ef181ec31a81e4b3b07f9f6d1c0cb3a1c05f9f35d9f9d880c90e7b55eef7bb827587ec90e1b64e7f3078e7e2b261eb0d1833e13b4aff2968afd871c29e32485d215e618b0c69411860c36a8818ae557ed84257e869e60e56636b6869e59855df01495dd85fc0de003500b26c899a402616b178816e339896625b87b622f831575add1a2cc9d6a0f4615b0789e5e0c8898e8c0890a8bea09e150821a0e8a30d854c59a16491a1656d9562e79959851dbba6f08b9e6eb430b0a18309827c1e2827613f30084ad573c9b657361370888ee9187ca1218760ff8fb8de983ec74e2d95913086991183dc8ea7245d8f1709d8d71ae0f671a9b922e79b9583ddb9a6ea8baa6ed60f36f28c4a6ec60e70128a561a78846189a01e2bb60db8369a1a2999a05836ca7629a9c01)) (q (ReplayFast.packedGroup 6 0x354e7b26689963464dd7242891633f4ca7206a2c62084c5b22b897130fca6a5d6486f0d985191f3d9926608ba2663457371e88c277a42fb2e5a1690bac5e22e5816e64ba16a32e9fb1087dc2270a8b9e70b420f1f59ffd027d01e15c906208782fa02782ea0838c9208782fa422a44a3e04573407821e81c82f9087c21e15c8ff51e4c8368af457315c90623ea82fa3108792228a0860838c9233b47933ea831e77c8fa91e0c486122886d15cc21e3ea8ff6407878215c82fa41389964838c824228c0e1819ec623787de2748ea63ab9d923a69d8a1e4a4063d9479326586063148be275647830be8792407905e25e85ca7bca4061e0479315c9089170c5c276d478323789ca3f387923e0457308f82fa31089be15c88c233f9fcd15cc5d2411829e0c581424ab42fb15c82fa3ea457315c8c3e1e087ce409478332885721e082fa4138a3600d8a2e00a8c5a4058b9a2dd817205387e25ad4c5b15c82fa413803600a81720538ca24138a3628b90162e68b766174c3f15c821e3f545731e0907e087904e15c8c3e3168ffa3fa8cea26b9d763da8c2605387e23d48d4206480d282f8fd9316cc3e1f3908930fd0720bc904d15cc21e413801e00e803600a85723ec8fb61f382f23f447cf1e0a0ba41f45730878ff61e0907e82e904e42287ce15c87811f3cf821ef90710bec2fa1f390612edc1325ea47cf0c7901e41f87ce4228cea1788e7d1f3d212241a0024138dd641c8fce3e087bf1429cf11e0d0620bec2fa1e087bd1f0cebe35581891efc9be207802a00d817241387ce2878a362d687de87898451e0d07e0be878241387de26f908a33d991a41c47830ba904e1f789be181860a30787c277a881e41c90463e08b7223887be1e08bb640e8ad624386c91e3c90e1b542fb41f82ea0be878e0718c3d1e3c78e41387ce00a80361e3817241387de5f589be53b882130fcfaa1e3dc720ba42fb3e0907e1e382ea763878e0ba88e241387de266823e4838c822748ea676482fa47e907a76290150becfce0be90891e3c02a00d817241387de26f878e40a88228268fa91e3c78e02f8a360ba899a0a4802a00d817241386062878faa0538b5e5f782ce5f483f25f3849e12483a27cc478f0ba890e266829200a803623889be413801e00e83260b39f2206f81261e38c3e724824e08082063e2a25282c4c3f1f78d7a353818a1f3c14e416478f243860618295450becb763058ca50bac21e3fd423f32489b618388360a4a0ad087c7ce1e3901e413823e087814e1a28d9a3d7a2e66d08e79087c23e0879fea3ea421f087831e3ea421f087906108fd01e413925a3f3907208f901e1e387ce087858e143904e17e87e23898e9a35d82ea418850e240831e8219ed28bb898e483831e28d8a1e32f8cc22d6992665682f90bac6061828f9a240a15a3d89eae3d5882d087c7ce1e3901e08f904e007803a00d802a23782ea1f78c5a244821e2748ea63af8e323d68c3e3e2850e17e4f5b1649e45316c7de23789d23af8e323e085163d68fcd30fc01e00e803600a858a1639ef23e242eb1f3878e407904e30f891289588de1f789d247a8ebe31682ea3eb4c3f3e087ce407851641c87ce237901e41387da2748ebe38c858217f421f26e821e7bc85e230f4f731438f5b16385f93d5c0c67ea4e7b20d860a4228f8224495cd32bc59675f4c5b0a1821e7bc831a0c1858a0509ccd1f4c58e7fe47cf08f907d1efe1aa80c87bd1e3c23e41f878e4188a3e287878e413823e4078cfe1f390723009dce18187da40e905e2b7a0ea7049c3a3ab884662d81e23e0851684c47cf41c823e41f89961f4823e773904e8b08f763dc8f7a1f3882270847d326585164188c5a40e478f26b855220d898e3ef878e0a1a2bd1e3cfbe407823e413878e3e7906a41ea2e63d693e24dd478f3ef901e08f904e3e190324208fa219687d232b8b763d58e7a053878d3e1cfbe407904e3e18f923eba2e62dd8f563be93a93e1d01e28d8a2e3ef8b9a08f9dce413903e7f58ade413803600a817258598563e156172b7832205397d940fd03e8b98f563d68e7a4f8a0063dc9f161ee98713efd03a407a15a08f9dce007802a03da0360c79fea1788f820349622585858e47e8ade3ef6037856904e3e08faa7f5ddd23648d4e1f580d258e5e1f08d9619217d54a127885d768c8f28b553ab2b79e1d3ffc0d24ea890e3ff423f08f901d4eac60618280c603493aa3ff40bf02f8fa9646d04e28d8a2e2dd8b9a2079c2d63ed93663e991960dc2828e357138999711478d1e27af54ef03c8b0a875505b007803a00d802a8c149cf10b8cd921fc20621f423f08f905a0a08592413814e8b8423f273823e154a07a3dd921324189ba20d898e0a1a08633aa2bd416c9ce3e6823e8568f61273c9ce4168fa932bc59632b505b4169212422a2ce0808e864d78ea671786067b1905d484c59241392121f69071416c23e3e049cf08f89ce1f08f81273c9ba08f855228d8a3e4228f823279d763f39ebe) (ReplayFast.packedGroup 6 0x142859a3d55c3b3189cb96b3c59a4815aab766992f32d9f693c5c59e3c559272009e15646dc827d359173099f0d642c7aa02759073328b5d449c59e168912563ec5a275c58ef167859646758db0fd970151ac9620c553c31f88b7673294690c4c80e7c741eb07a93c10bec98a2039ed90a6c5e20bea16602782990bec5e20be816e230831162dc72e1d289712b8caaa2b84cb72e5809e7704abb3239539136c9b67ad84da75d85da2ae8cb561cc532542585f1679e894a9c7d64a9585733f98d95f3d6ba2279fa530be02a76b887113dcc2e13d4277088827556ccc1e31acc6a56c57bb8e4881d5afc96625a8575064c8020645507237950521ede3a26a48774bf8ea626a887a21d9e8132dc53e3098cb55adc94a2598765588c06e03d4a872a18a9a31d56171ed809d577c6ee2e5a00a7da502f1f6902d567cc1e339554705094a9499d266871550776789a9540c98e0c789f9511c5be14c9f125119e6679f9db93c5dd8a1428f1553ed4fa54099e60fe9729540c3f20fd978153ed7ba68983ee6e954f755287423b954f35bd98a20fa988d53ac3ea6b254e7226889e2b454e3182860e1e9809d3c4c46e3c448cf26088cd537c06a536ca765d6429b81582991c7c7e6185871d535c10a64254b72e38c327da54ab201a0ee71352ab20192aa7135493128a30e0b38026792415b0569cbd51aceee2ec521363e9e26484855a63b544b26389f9511c4620e184ed2f7c4722f7543327c89fa2418ced137e28a74384dd4ffc59e84e47c31f0a0e94f8e152449858e45053c3150a2594efc236175a0593e7c5d23e753ab299805e18853770e8873e38283a61b653730f683e252652e323e864d264c99279c52af23e88c5496c7da660465f027865e2e6524f4dca14a23288d643f52334ba9ba148ad682596856259c52137899915483db766c685626b2518f23788ca4df4ac72948b168038ae519dcac619d508b6b39b11420c59216691a53f6de122d9470f1c38fda567507b151a1e541ac83a20c8c013fec83a20ca2611b0c6c27d54f8b3e295a93f5d46256e88465644f8b56e8c4a54b4e7f0d0883a20d8b322a48a49379c51e3818dbd1c3c70e3f54d6b27a8cf134ce01e2ba4a7322b889209c82b609d4a5720c88a622486d61b687423c9400329c93c20009492295849e512804a0e3839e0e994b653694f20268ab235a94e61a78e7e34c8d120db84be12294d535ac09a0009492127944a0128832382867a1228e7e3fe94d5295ca72000949220c88a6224950235a838e0e783a652d94da53c8a563128de63c98e0a1b6873e1d094de53d83fa4ff4de753c8ab24f0809a0009492539869e2bb8ed2344836e12f84865354d6b000949235a839e5364d6b29c93c2512804a000949220c82460e383a652d94f20268ab22958c4a83994e6382867a8574a7300083a25244a072978ab22ba49ff36a8e46373445710b8315000c45600094da0ed94f20ec83924f0835e52d46c71a78f890d7d9066f9426b25889420b54003537800252d841e258895e15e883a20f826a0dd847909ad4e217a850622a88ae53584f615584ba4634003000883209a8a7629a8a5e53994f653c8de61b18a724ff426b000842a27f826a539806a50c975a53e842e000426b0d793fe35a8dae3a5800220c826a28193c21b186c27d594f281a873e2ac950253d8c4a2b98b9e10b94f9281ca060004d6b000807629cd3c2281c17610a943109ac35e4ff94ea09a8076281426b53a93fe36b8e9625688322508a7253c8ab235a867a09a864535acaea2bb8baa2e98c4a53d94fa2fb950129cc8321b18a0706093c10d7cdae3a58daa34d88320208a7253a8a0653c86c67ae93c219e804e0268e7e0d74a7302088322a0874253ca3e21918ab2540867a3128aed281c83237994f60208ab22ea8aea2b9867a312a06a540435f0d7944927fc9fe20c8a05000c8320008a0729a8a7229794f654094f283f8c6254140030008db636889ff0d38457018805a51293fe0d7c2b651a400353884c220c835e35a8d9e0009efa0db94f227f834e01a804e53986c64f0400320c8002026834e6f993c229d94f21b194e50d7d4de53884c222a850622b835e13f8962257883a20f857a11e94d675085562818455413d04e52a83e6524504f0fc83d653d503f51382464f250334ef8246511502b224a3d9409cab68898b7f4528b7d3fec45a34c4feb5b8817e5d44fdb1c595893f5c7125644fd31ff88064bc4fcf20ca3b9233c8ce7904fc71fd88064bb4fbf624966e0919aa93edd2322094fb336d9d2e1154fa3263a1253e7c29e8314f9b1a796bd189c69e1894f9317492293e2c0524934f8729d92e13dec8ea7b7425323b8251083c8ea0834f772999e29005c0360054f6b2c99ddd3d9c0c6577411f0479ecd261c9860274f633248fc5119c52a1194e8b25fa1913a0ce8a3a0401700c80153d6c8e27a646e316886e1125c1fe1254f5711f85fa2488e2e776a1210e2c38a13f4477325847539fc246))) (q (q (ReplayFast.packedGroup 6 0x60b4ac36ef99f60f7840e6b244e75a79b8e4da8afe8078495067d3aa2b040472d98045054c3a267d40cb73c982d011c04603283a267d9bbe01ba3c67f140fb06781c1032c04603284e65a789be6ef8dfa19e83a66ec8a5201fa3c604f9aca041982e025838e69b8ab23a79d162fa8dc23719b8e34f8e962bb80fa2ea9ba103eca9e01f8e7a04f828e03e89be207877a3b1815203782cd37ec07e04f810660b882605f9ba1175df1200f44e701180ca6ef99f60f79aca5a789be13985d66e8a3c60209b8e19e841a6f1881e1de8b16105840e60b9a6e409a2261c4cf8636d45d70f79aca105817e60b44e726f84e62099ba1139c41a1399b8e161c0828f144e71759bc66ef8ba21c292f1125cb9e88a404701183a216140471c49b8e37e8f265e3969e011a3160e3839e07f849669b9b3e12298aa357845a6c64497210849607f9b3e13998a91c4c5860e88711161d78e16191511c4cb6637e969e5e3871219e9bbe299906a3918eda0fa9aca1039a6e0e99bb22ac81762ba982e2e7843e6f14dfb5a7978e67d83da6b28d97105817660b4ac3108982d298c68e188471303289be2099ba2454978e03287123f446fb0609ba1175c6a21a49bb22989b8d161c3f667d44e709181cd052db8e5a79a6e2fa9bb1032de2e032814a2d99dc26ef414b13994fe263855216186fa45e8902901957255b8292052917a6dd8b666ef85d63108b0a6ec8d966f19ce62b09fbd365cb9e2aa91fa1678ac5052cc9205246fb901a1966dd8b666ef84e653f898e1758c422418fca1be83920ed839e0ec9a6e6ec99f65a78a52026a3322e79bc61e7c41a7f146fb3c79b762d99bbe87882926cf86fa60b879e108843273f9a6e6f18c9632684c254e91fa2e79bb11becf1e0a486fa73f8c96326953a31b8c7a3089dbd1bec77a3c789661be879a5af857a6f1840e2c59a6e4098b9e37e9bb1175cb666ef85d66cf83920ed839e0ec9a6e6ec99f65a79d0e17ddd4e4f645d777a850a1459126480458710a842e107841260b9bc669b9aca2c7a2260408585117cd9642440cb032845e139c31e652445f17d80ca3ca845e4b1926a4e385966dd85d649a938e32192c647e8eb675b445f1179ba21399b1e3d144e73ea84e53d1cf2a1179ba23d48f466dd842e7294fab1f98fc53d4c7f64a7445f3ca956e2099b1e4b2845e4d3994a3d19b760c09ed649c8c064e68c867938ca93d1d8ee3ea9275117cf2a4b2816e1e29b1e3d4845e3d14fab16391f53d1d26e47ba0224e5445f3d490a23d1845e4674f473d193993d4d0ae43f91064288f453cac2860ba4eb7143850a4e1a07a43e45f72079ba217d93361f2935517dc81e6e887f617d4d973f090d531ac48a13e4abb0a09c791bfd0b600390bd17fc3da5e340cb03294fe78b45f720793261f89ba1139c8264bb88026e840cb44f994a7898aba17d917e789956e55c916e032858a451909616387f644a9ba230da3de10689e22dc8b9648391721bf91861459b3e17f84e638788c6096865672c46ff3e98faa61c40cb78990961bf91861459b3e0e483b20e783b669b969e67d9bb2032835d1bfcfa63ea9b7631a9bbe176912a10b820a7889bc6811916a2e78eb66ec45f7263923e00385f644293d649f45f748f85f6162859242092863fc8ff630da3de54287f62e5850649485fe3d48e1d17ddb761bf90b21fd820617d8e1e24c92523ca923a1769e2246946ff0a08d9617686fd4f5d3d6164850a6dd85da47e523f48f90de5b0924548fc58a164859a465a3de2e5843284a923d2aed15a78992a200392d62ae858a4b790c24889f5208187f60a08b722e5a4264ac517b4ba881a6e84abb263917a40692de4a590c2488901e3078fca241820689f881a3638d767198b96141a04631e8c8a2ae4c6b307890631a517b6dd8f2a4ac814e10a982d44fde2e652913e454cb666ef513f44f9e4216b9b761049aca77a83ea0f7978e67d82b67dc839e62a969e0919b3d44fc98e3ca9e4216b9b76179841210a9aca60b9dc277a83de67da0be0e7a26a45e45af44f85ae4e9513f4549182165913d16bc5a216b9219790ddc22d5934649198fa45b5e3b16b85a24885e2f2d99bbe78ad38a2d59339789c3266525d4b294a331286ca1a7525e172cf8c9d784c10a6515df35da99ca0f69aa1636d94663698c50e2cc3a0e25deb4428b564375dc34b58b564a85db767b978a0f69ac109ec5b209e445f49d98ee11745f322b88aa78b445f082851611785f176bcb1e026914b2ad836a4528b7940bcb7640b5d9b1439505763cb4a1015cf7304850e73d4d073418dc575fca760d35d73082845d721c9ea0ca4dbb5388db941ecbfa41e462729686254eacba6721506b1c593a92f7cc962f74ffb2a290693ddca7e3fe40230148f75005c0220054a830208a8173fc9b273f51ab19e91a9221c062221591322d9911756ca5e88358671f5986573cc77e4095ccf1768f3d630c9b230e98c1732d10e14291fd72ec60a183961571ec5923654f57) (ReplayFast.packedGroup 4 0x1a88ed23b68d1234da23258284be62a84866c6415305480c91bec41a53a419f10680c9054dbbe0e9879e67d40cb01187066f180ca05483a25a7819e6ec8a0669b8d325e386c66e3873e1be4d332aa969e1c1874e1d69ba26e3936a2e98a5a34c8afd281c38e054419f0e981530329bc601199f60549bb20679a6e37e982e1059aca0f6978e1d3875a2989ba26e38e462e9868e3b68a0537ed9f60549bb20679a6e29780ca6f180468898db638f8a625e38d3f0169759298ca5e1c1874e1d69ba26e3806a298419f6f181526ec99f629780ca01187061039aca0f6978e1d3875a6e89b8e01a868e1888e3a393819d054d9f60329bc601187060e69a6e0549aca0f6978e1d3875a6e89b8e13983ba5a744e729d806a0268692492a21d054c0ca2cc9ddd032dbc60119bbe13980ca6b283de05440cb0e89bbe2c599f629a83f65e38416103982e69b83ba6ec8b9e0329b8e2b0c06a5d644e76f19bbe01187065a78ac234f9aca0fa978e0e99bb22948b9e13983a66ec87420e39ba269b8d971a88f0934fd69e6ef8b1601187061039a6e0e99bb22948b9e13980ca365978d2b0d69e67d8ac234f9a6d032c74210580ca6e84d3f6f19bbe0f79aca0138a6a105975a)) (q (ReplayFast.packedGroup 2 0x48940cb091936d011c0ca0548b263b099f605480ca011819e6b285fe1099a6e67d843260b8f6a6ec8ab229890c6745415301180ca6ef81526ec879e1be978d281c3f65e3479f1e799f628183a25a74a071e799f61099a6e34c9ba2281839e6cf4d331c187421b19b8d281c09a2ac9256) (ReplayFast.packedGroup 0 0x1530d09c82)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14315832778760),(3,16265550367),(5,53815435),(6,53560973),(8,22279761463817),(11,21035958691349),(17,131132),(21,31858448013),(39,105667),(43,14183769096735),(46,8670640303840903),(47,7226218226696768),(50,9714810557305348),(55,21640823327),(58,48318100),(62,18969802844676),(66,44646509),(69,3500820990655270020),(71,27702433451),(81,66940566),(82,4619862284085287484),(84,8847113526531722),(86,16383070518923),(87,7296518382493316),(89,3735817413582200452),(90,31998188167),(100,18706883419144),(105,14534585141962771),(110,12252775786643),(113,14112633700895),(116,6836921314907270),(117,3970782161138690180),(122,29031214213),(126,34282500279),(131,5438644695572),(132,62245027),(135,4620076147974136400),(143,34279360187),(146,19248976242696),(148,19257708261908),(150,211791),(153,12665898739848),(154,55388300),(157,7612490269921415),(158,8743762542106),(165,11016496293518),(166,17545251864196),(168,1010195468700350587862790668),(169,6838640511356036),(177,42018956),(182,4006951487064061066),(186,34279866010),(187,4186426006743361672),(188,8742560891423),(189,14789418527),(190,16248049867404),(193,11016497343630),(194,34273575071),(195,13078217176206),(196,16385488820934),(197,13078081645710),(202,27952979976),(205,65919716),(211,39217809924),(215,7220789252612),(216,39474187782),(217,42024324645),(218,39486770694),(219,20217230544390),(220,31455794829),(224,16930540973703),(226,15899748822678),(235,15478142811673),(241,20492646372874),(244,31455794826),(276,53167028794),(277,16445336005774),(278,13690644608068105),(279,2291078250188440113176),(281,8599100368693382),(285,32812922551),(286,16655125669522),(287,4474296614426),(293,12674016471205960),(294,29583818393),(308,201515),(310,17626476932761),(311,196865364094099090061385755273737),(312,17074301029576),(313,2002453400643193353),(315,13081444705446),(316,15145839962245),(317,8562883862291606),(333,27017948308),(347,25550480554),(348,17555459489951),(353,27432146573),(363,17479753064511),(368,17205015953050),(369,34288006839),(373,6838365628992644),(379,14596633102989),(380,17551836411551),(381,39622822409),(390,7473269964056657),(391,121575),(392,11406618723912196),(393,11406963394220548),(394,11406619798702596),(398,4602484373706075798),(400,15696548434117),(401,14595962014340),(402,15695473642116),(403,15696547383940),(404,32140284620),(407,2365496931657792978082),(413,16451656322694),(415,4602202074095644322),(418,19662509981198),(421,27432946341),(425,19662099984910),(427,4265433106771993),(430,8742382893884564),(431,16039743163012),(432,14596634151561),(433,7225763712521),(435,1996074744839839226504),(436,15970888681608),(439,1792762621681473227908),(440,12806283623967),(442,28327619383376),(447,4474758900519812632),(448,16451657373322),(451,8318039591262733),(452,10387169715718693),(454,47395929147),(455,5984763572326273548),(456,22830057036362),(457,14868009003144),(474,16245767637132),(477,14937676148390),(480,15146924730021),(481,16990771887641),(482,41759374),(483,8776878598490248),(484,8952115813512346),(488,2273262788112292355734),(489,16383207118022),(490,14321487285390),(491,16383207117966),(492,16383207115918),(493,16383071587470),(495,4476191176420889),(496,3418735989233672),(499,9023586220195953),(500,3418733987786271),(507,24204447889485),(522,16385488820878),(523,19257708261896),(530,23380216818244),(531,11969020535539732),(532,11970670340647444),(534,32935873173),(535,30254925989),(536,15147331848340),(537,127701),(538,33476151449),(539,2255724081859096),(540,92324429),(541,8742565606943),(542,3982511661936159),(543,2200999019570541593),(545,48470706709),(547,7588219999861902358),(563,23380213668425),(564,18775612117072),(566,14536653853441562),(582,62734495),(585,1989206343643592788557334),(588,28391902051359),(591,4265084138569241),(609,31734471363),(612,8810758510844570),(615,11300861057187350),(618,47274312280),(624,47270107673),(625,3419218116615180),(626,47270115416),(627,17626477227247),(628,47270113360),(635,17622442815696),(636,15491466895520),(637,17622442815648),(638,17622442811552),(639,20150530116117),(641,17611005130789),(642,1097585026607238968054920),(643,28642218644),(646,124653),(661,8177301155289736),(668,14524545833608),(672,31327619725),(673,8777844433973413),(683,62248133),(686,4474834533910),(687,1211226878936714068979862),(688,3912346520799759),(689,2274044048353579622),(690,17556945877152),(691,14504285088001032),(696,2165640512876349956),(703,22279223282185),(718,14872050244250),(721,8812479994763946),(729,121548),(731,30254932128),(735,10387101273607246),(736,12886153763527723),(749,8317824282959949),(752,33604335282),(754,33215563924),(757,13491067975685),(759,33081648827),(762,7504533933577),(763,64347885),(774,8777913827689634),(779,6676139503135),(783,3912960969022980),(787,8328092872223),(788,13237654830219801),(789,1118157698753278025784),(790,8811378326975639),(794,4440174873483496086),(795,17625670340792),(799,7085755747341444),(809,9022070767325344),(810,26267917806654),(811,42982998587),(812,28398218412575),(813,17556010027170),(818,8354875116201114),(821,17626477227246),(822,17626477227198),(823,17626477223102),(824,17626476174526),(825,17557085609150),(832,33348244168),(833,5318266220830557223),(834,7081983121665035268),(835,203559),(836,199463),(837,7498148007314492438),(838,15696548432516),(839,7298155903778819076),(840,4439367835568381575),(841,8847524773337740),(842,221977),(843,16318107055770),(845,207625),(847,3912342493732365),(851,217873),(852,219921),(853,221969),(854,7083676930625537058),(856,201493),(857,204565),(858,17695061942945),(860,174873),(861,215833),(863,8329029759496),(864,4511953607518947994),(865,34426707131),(869,2021525327351926281),(870,221983),(872,201509),(876,34426681015),(878,4294759441364491396),(882,199467),(883,22280833894933),(884,30230747679),(885,67482265),(886,213805),(889,20288368570934),(890,64346858),(891,203571),(892,19657937924622),(893,211767),(895,92324425),(896,8989158842413240),(897,204601),(898,28506688165),(899,15421806058644),(901,204607),(902,208751),(908,222017),(909,58137253896),(911,201541),(912,8050397425685),(913,207685),(914,208709),(915,199535),(916,4620670905344093727),(917,215881),(918,36544749580),(920,213837),(921,34291162807),(922,17626476174523),(923,7777669125134),(924,219989),(925,7568867561991580686),(926,30659676804),(927,16317441463973),(928,14183095640600),(929,19662509981206),(930,3806589403564044),(931,34404386976),(932,7444104811786046486),(933,208745),(934,215929),(936,28628561032),(942,17548613334159),(945,14388854860429),(946,15594727956),(947,10774465837557287),(951,6026877340764093974),(952,6838365632402564),(953,34418830032),(954,4439367835568378503),(957,4476745898278425),(958,217969),(959,2033040465122312136837),(960,34418831568),(962,2021525327349566985),(963,8777707397673143),(964,33604335251),(965,8743765175833),(966,62773988),(967,49903267),(968,15490927663776),(969,28507736741),(970,66952863),(971,4473440515669529),(972,8743630958105),(974,2310120247737570400922),(975,25549696690),(976,7224499296082059),(978,8777707397680824),(979,17556811380407),(981,3982508573867545),(982,9858297498448404),(984,2356399941743474734746),(985,13491065852421),(986,62773993),(988,22006489970231),(989,34558300883),(990,6675601830422),(994,4403832719413408364),(996,17556533231247),(998,2180467588098120782405),(999,34274632863),(1000,34418823840),(1004,20287561690163),(1005,4259294493974562956),(1006,6838846670842509),(1007,4618171645102674969),(1010,34425127632),(1011,17209721459866),(1013,4403831274281687125),(1014,8354806125139084),(1018,3752986010194548745),(1022,33350343379),(1023,17137338954249),(1025,66942642),(1026,8812476094559374),(1032,25147043463),(1033,3948291783413263),(1034,17209454072986),(1035,14539888238304782),(1036,3806888880018574361),(1039,7434091262669337),(1043,16246161098813),(1044,4476743348141593),(1045,34290114235),(1046,51199006),(1054,33484819160),(1057,2199422119913181192254),(1058,4186037739807864891),(1074,34273848982),(1076,47276409424),(1081,19662508932622),(1099,8949636802314815),(1100,223),(1106,4440942390562310),(1117,65331284),(1123,33341620825),(1130,5638856811778568),(1131,7473132145289357),(1133,18702051579912),(1134,34418283557),(1139,1182753896725525078054541),(1144,4475093413557815),(1146,4476743352091195),(1154,17281401581716),(1155,9020279890671675),(1156,13080635981883),(1157,8952248663047711),(1161,33737496202),(1162,3429010235613804040),(1164,9021520608333884),(1171,17072550654041),(1174,9021514410410575),(1177,34426680991),(1190,14527771484197),(1193,7473254390600256),(1194,7778326551564),(1195,4494255868762229910),(1200,16386830994574),(1204,15352405205029),(1208,8776605868591748),(1210,27702431825),(1213,8954110555025556),(1214,17073763356869),(1215,55465244191),(1234,7367579435083908),(1235,33477206732),(1236,17625667178168),(1239,211743),(1241,53577357),(1242,9020686553354812),(1244,28362954253),(1245,4277026867214125733),(1248,33472686152),(1263,3501243204868056196),(1264,8742568500798),(1270,39220169225),(1271,48318105),(1272,4474127651742712383),(1279,1173569424516829970999),(1283,2272847610726866517004),(1284,21516594318),(1292,17485003858080),(1293,27417448068),(1296,53549703),(1297,8774953510727330),(1298,34418827424),(1306,14525352717454),(1316,2032499012684277164164),(1322,7778326551560),(1325,66965179),(1333,31720030250),(1334,3910212189953540),(1335,7637133183503),(1336,62496963),(1337,16386434642598),(1339,33473005209),(1340,8315214024964116),(1341,9022689779198093),(1342,16248978085992),(1343,67224217),(1344,34418827423),(1345,4265087359810616),(1358,8777570231616674),(1361,9842077217288),(1362,30254925972),(1377,16861822276773),(1383,17557086395582),(1388,9024756203761868),(1392,34421718698),(1393,9859947972275220),(1395,8986886527348377),(1399,17551303472782),(1406,2143576213353649967630),(1409,52478545),(1410,9293629689696774),(1411,65631907),(1413,16382399448718),(1414,25543126158),(1416,13764333474438),(1422,18702455815688),(1427,29174362295),(1432,1921998196476869644842),(1437,17135753573012),(1451,55918233),(1453,17276559788172),(1454,34426711227),(1455,27296102066),(1457,89440853),(1471,32810299570),(1476,31720032396),(1480,8811378329066123),(1483,4294794424961043598),(1494,3912342493732356),(1518,8389301825016974),(1523,9024752974928571),(1539,8315216172996622),(1549,19664389029401),(1557,8989089315516063),(1559,8737188507161),(1560,16864779537033),(1561,7157447933465),(1562,4257882987718301721),(1563,4510438477393366148),(1569,24603865736),(1580,55918746),(1581,4511425017169654925),(1583,5438651252249),(1584,8142461599575702),(1590,16239850231868),(1596,19251257945108),(1598,8736113456671),(1599,65367711),(1601,8354394079863962),(1602,14320815146638),(1603,21516549647),(1604,2309813013807095421572),(1605,17143959761079),(1606,300138674135202012910626620570),(1608,27832172703),(1609,14311934431769),(1610,34288015031),(1611,8988952414484130),(1612,4475093413555743),(1622,1126103998659378928721982),(1676,8601227446249580),(1702,8316592448919611),(1706,8988952682919586),(1715,8949354383834655),(1728,17557086126263),(1733,8743226719769),(1735,54357663),(1744,8323796319769),(1782,18704735941132),(1784,8738527735215135),(1785,39219120644),(1806,9059527708198536),(1809,4620287392188786801),(1810,8390120394246725),(1811,47274312217),(1812,19666268864025),(1813,31858448010),(1814,25543392918),(1815,92324437),(1816,28360124552),(1817,19251266073110),(1818,8390129546748476),(1819,17622442811593),(1820,49102489),(1821,25854794034713),(1823,17075374762184),(1824,8847113526539938),(1825,9057867153842184),(1826,17135753573000),(1827,147225),(1828,9857680237408788),(1829,13081847623334),(1830,34418825929),(1831,17626474052795),(1832,15489718391438),(1834,13237654827074073),(1835,27836912270),(1837,39222266389),(1838,62490254),(1839,16383070510219),(1840,7118946850904203),(1841,213845),(1842,8738251655381561),(1843,34273849010),(1844,13353362459780),(1845,16383072345223),(1846,8425243860378778),(1847,55323177040),(1848,2125489689979423114394),(1849,2347050046295766572186),(1850,15489719176334),(1851,32808217236),(1852,3948291784199695),(1853,4265292310281271),(1854,14112631603743),(1856,8741764418586772),(1857,31998188233),(1858,8811378329081483),(1859,39487557129),(1860,147217),(1861,20217227660815),(1862,53310635),(1863,64072345),(1864,8600682262505613),(1865,3970004592727493764),(1866,8178677569393288),(1867,201523),(1868,54368969),(1869,4511953607518925965),(1870,62245035),(1871,10351841726713381),(1872,39486778407),(1873,15973171958408),(1874,4229835889331718),(1876,17144231334584),(1877,33484280503),(1878,3947874892925455),(1879,8705408049162376),(1880,4241209039393228961),(1881,1164056659022646367754),(1882,4511953608862430379),(1884,5786883705669185049),(1885,17140997254809),(1886,4151347050742367386),(1887,39209683460),(1888,28630398105),(1889,29569922201),(1890,26267917779511),(1891,20647668372492),(1892,211839),(1893,11439871954783236),(1894,4265087359810615),(1895,47395929144),(1896,59091651),(1897,8736112131609),(1898,31720032416),(1899,4440942374047241),(1900,8773574548860052),(1901,8385584916651068),(1902,25550483114),(1903,8777776389260450),(1904,53533248),(1905,9024343478686265),(1906,33476156057),(1907,33347178691),(1908,19662509981209),(1909,38541466632),(1910,220001),(1911,62248169),(1912,8601302889474189),(1913,16247378249356),(1914,27420318232),(1915,8989294401258658),(1916,6485628823828536),(1917,1750498386058690073),(1918,1551522721221837089444377),(1919,37740656665),(1920,2039045970500791316),(1921,33469329049),(1922,29039083673),(1923,59076255),(1924,31720030268),(1925,17488499274923),(1926,14311930237465),(1927,25549422222),(1930,30118304352),(1932,26289259703839),(1933,8989020060222626),(1934,24997821983),(1935,16936996032198),(1939,51422460988),(1940,38537559096),(1941,2291252317664278),(1942,29577003156),(1943,59076249),(1944,4295322534810848398),(1946,28636430489),(1947,66942647),(1948,8811239547181722),(1949,13700725567154),(1950,25146769038),(1953,14872043401864),(1954,5025262235161),(1955,17625670316183),(1956,47395928120),(1957,164633),(1959,17556950860472),(1960,32797451427),(1961,22830058348109),(1962,17544983164054),(1963,25854790888985),(1964,17625670340761),(1965,17625667169945),(1967,51304494647),(1968,9024341603627192),(1969,55937177),(1970,16248049867460),(1972,30252831392),(1976,3026854291336740506632),(1977,24603604110),(1978,48053902),(1979,1021823814835202903576708),(1980,49888921),(1981,3418733584072218),(1983,8743629372950),(1984,34291178679),(1985,8599032458211476),(1986,8600133716504724),(1988,93843),(1990,33479303328),(1991,16383207119558),(1992,27556656268),(1993,1163494918183321801921668),(1994,55932556),(1995,4494186185598529672),(1997,47270109209),(1998,6836922120737924),(1999,17075377129621),(2000,3419218117953556),(2001,4476743355236923),(2002,27017157767),(2006,567737463705964634997794),(2007,12803062398519),(2008,7754883076790411),(2009,22006489968159),(2010,34290130107),(2011,7614489725056148),(2012,14045656717961),(2013,11771248832978463),(2014,27971127435),(2015,17551438224014),(2016,3970500136136675973),(2017,2309849960703840557700),(2018,4006951489215751851),(2019,26267917808238),(2020,55465242143),(2021,4511425704498371204),(2022,17625668504248),(2023,8354737677247642),(2024,16449498068118),(2025,17622441763021),(2027,33067462294),(2028,4602484093718705294),(2029,2309561166894157608074),(2030,16314604524676),(2032,66940575),(2034,17623906076732),(2036,13764333998724),(2038,13770376155782),(2039,9024341599678647),(2040,8847524772546700),(2041,17281662946454),(2042,48054431),(2043,30253617824),(2044,30241010828),(2045,27417975428),(2052,33462235784),(2053,32140282060),(2054,4187236624387901576),(2057,17623909749816),(2059,1034912775659350690308),(2062,17131724417160),(2063,29046966420),(2064,13699912116360),(2065,17626477228782),(2066,13626626347143),(2067,8701967509033095),(2068,3699788616697973892),(2069,6836922119429764),(2070,1792762621682012202116),(2071,16245362606747),(2072,25146769049),(2073,13039860767),(2075,8318658068952716),(2076,16265806367),(2077,14595962014349),(2078,65355417),(2079,33460398215),(2080,17144231334553),(2081,34418831519),(2082,16383207118025),(2083,15967662721160),(2084,8706511870202504),(2085,17556546616507),(2087,42021512),(2088,4511425704497851021),(2089,8318657663932555),(2090,10315903189158404),(2093,17211460253338),(2096,34290888342),(2098,8740416812575),(2099,56404766239),(2100,34426707127),(2101,6677213244959),(2102,8317831813843536),(2103,33476151444),(2104,17625670339256),(2105,2165851621925595657),(2108,9023997977327673),(2109,9856649445257748),(2110,62235277),(2111,33350343380),(2112,31730014915),(2113,4475093415652895),(2114,8740414975519),(2115,17622441763019),(2116,62215845),(2118,4187377981426866377),(2119,9859947973849620),(2120,47274312284),(2123,8743639346719),(2125,4439367835569164935),(2127,4476101144938629268),(2128,15902170780814),(2129,4403903365836235324),(2131,47276933720),(2133,17626476934815),(2134,115353),(2136,29569924756),(2137,25543392915),(2139,13081841319566),(2140,1173497366922792041531),(2141,27556658836),(2142,2021314014958602756),(2143,21640813087),(2144,4229835351150095),(2145,151317),(2146,34290909855),(2147,29577003148),(2149,17626465926331),(2150,3806589404092940),(2151,4265089115931216),(2152,29576997004),(2153,11016497278479),(2155,24202298040397),(2156,3500503712829870724),(2157,8601641915870372),(2158,5992634760854028),(2159,34404386956),(2160,17622441762509),(2161,34274628767),(2162,4618382739772831283),(2163,8317816217294349),(2164,14316511238224),(2166,17073763371081),(2167,189281),(2168,53577325),(2169,8777846450663608),(2170,25549696675),(2171,47270109257),(2172,14247790450827),(2173,27832184479),(2174,17139119787144),(2175,9024343482921113),(2176,8777841881485974),(2180,81561),(2181,39487557126),(2182,39487557135),(2183,39489129990),(2184,39474187791),(2185,39489129999),(2187,131807),(2189,21043878587443),(2190,6678158253068),(2191,4582212389222514231),(2192,39489129993),(2193,27425327757),(2194,8740414977567),(2195,33477995161),(2203,12796871601695),(2204,54345369),(2205,35593931268),(2206,17205553882266),(2208,4204967343650319508),(2209,30113350302),(2211,26267914632251),(2212,8743630960153),(2213,65880212),(2214,1173551410118320487483),(2215,9859809325362184),(2216,8671741968485547),(2217,1750497355265752598),(2218,33603544218),(2219,39620463108),(2220,8809174864835733),(2221,42021516),(2222,7367579016694916),(2226,17615045032461),(2228,59091652),(2229,56732355),(2230,8741420821203092),(2231,29569659540),(2233,26267917517371),(2234,64078549),(2236,55932576),(2238,29033050774),(2239,8739634702),(2240,10463783487561),(2242,31998184587),(2243,6556962062936210),(2244,66940569),(2246,16383609769102),(2247,17625670340773),(2249,10387650223065160),(2250,22860087309),(2251,20217633197577),(2252,4229835351150086),(2253,6977933679333511),(2254,16240656597028),(2255,12252776573075),(2256,3595683144928260),(2257,16929735399062),(2261,15486599329848),(2262,24993110586),(2263,25147043494),(2267,4261783715721736),(2268,16248023851068),(2270,14539889302847001),(2272,4474699529750),(2273,4474699529753),(2276,8389301556581518),(2277,4602342396451191950),(2278,24271014598664),(2280,16383071587343),(2281,17623916041296),(2282,49115319),(2283,7049392791259702),(2287,16383071558791),(2289,27425315460),(2290,8177645701632135),(2293,4601426637876966541),(2295,17626474052791),(2297,27425315465),(2300,17488500085946),(2301,43646994948),(2302,34275423914),(2303,121421),(2305,95927),(2306,14664681469081),(2307,34157218490),(2308,2375008709441831408794),(2309,27425319565),(2310,65874060),(2311,8811378329097355),(2315,8742039296493716),(2317,36528232968),(2319,4261783587798553),(2322,8743630945817),(2323,17623898183757)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28147,get4 s28147 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28147 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe98792181a1e20c897865a49b826e99a6204c86c51e4c98e863a1a227a91f50bac0be08f860a4d38a3e18188262c283a2806423f2669de502fd3660ba8efe02f823e4079e120c8c5823fd40bf26180bd0bac03a4d98322261899a181a05e3bf803a0c9809e0ba854602789b233d87920e985ca5618c6d0c8c98602786060c88efe0c9a05e0ba9e2d0c8ca362878b5e3bf9da900ec32200ea2b50c8c32200e8a3628788362668b5e779483720d860b1828a4710c94e128fcefe5c4483753b88251e7c916757a1fd02fccf6236403b152936600e899a02789b275d801e078a0120e8949100ec09e4d9899a26c883628782ae00e9906840403b02789b275d86067b19e264d989163c8854a20d860e0678c820ab82b6266812629187ba1d39e3a00e80be1e4879e050905a4078a3e8bf8fe128fca3e8bf8fdd28fc8ca25e89c502fc6067b1900602f906273e8f8e3e58fae232897a4ff40bf02f900d00ec54a02789163c889b275d8a3e00e848a11e823e33d9eb27a3a28178ec03a8c384a208f856a78bccf65fd4f230c88f21789c01e00e8a467448789788d0621fc904511dc53a11d4bfb64b8a872fe8a8612c5e1f16f9db9753c07a0a6564f237a29911dc4765939d4d75ec5be0e29d796fac3566fa4b932e4831175bcb0a8465cdf444a0c9670c54675b58d30c7857317485715fddfca5fd9a360f999c15fdc3d60fc9b052e8cb9e2e89c215fac9ea209570b0f997e95bbd6ee5b783fa5fd56ef0fc83ee5bb56fb5be83f20fb97095bed6fa0fe98d172ec8de1f6902e73741ef23f81ed4bee32a86e92f93bfc41a1059cb907bc1ee3bf491f2478279775ddd61a95dff87a83867c95c8f72398f1772caf67b05ca7038a3c909dc0da09d4d7335c98f16c8cc920a98579444c97e25e9331426e1ca6c84f5b199866e206486b4269111214c8d6214453777f8f5907cc1f22ff886a14d88c28204b9b2c98b993a8dfe6339479f287879d07ac8fe3a881ea86c5beb2fe84b121ac1f21528bfe21a9dca7c15b3f6fa855a6bc49930d19ea117cc83226444f717485f111ac46a13d5aaf1fc9ca537be0f26cf44df37b8d0e13747c725b9fa115cc5726aba1c51b9c7c61b949331f28931771c0768ae4ac72aa8ac5125ca52125549379694912b1cb9e2b14abf3088abd4ddd3763c95d6f2f79d4f54e8c75744c16e027a05573fcc9a82d5cd77469e1625c528b81c92890b2c1f626682c96aac5462fea0e11c6c58e1c69c4d64bcc1e64b8bf26aa42cb04e82c972cc5de7bc5ca725f81322714e6f1779e1d236c10a66346e704c814e1b9818e39b8d4224888d971ecb9683458bf0ec8c79249d29624990c1619c5ce86540cb01280c924cc14e24c8d4204c818d46dc0d246d512f23a80d21fa9ee139de0860c782862289ea9268d8be77198651b8d12e1b849274b792b2456865b19687d626888ee081814e62f986639d8c462495b1b03488025b25ac37f69f8102cc0b273a583760d9d1258e595b2e49e3d64ae0aa0d3563b1f89639447cb9664a87a5438c14e447509b426800e43858ef2b598ed654d95a65446e31b8a23e471590b64292e56add15a16c91c1642de3a45646e31b899096abc43e85b591705095dd642df5e44758ef2f8991561cc10a61a580b1f88931601c59e16891295ddd8fe47556c378391f92edc7f62d58bb555cc59655c56170818ab955cde4e8b9556b78391a51bfc6fe4234d972948d953facfea05d818260253d72f19f59454d1524f5550b2848a262da54eb60183da5fb53ab4ea95d5189c052189544f03a9dbd4f5db925a2869e6de53ab59683da58c539b5ce978257586c65de42976ae83da679422b08a8295182c60a18399094e5c1067ee538f22b82714dcc0024dc94094e1d9e65e083da6ae536f6769aae0f697754bee32a5c052f304d81d2814526f49b96114bbcb1645252c7230a04d4abc62e4be529f6ada1ce5df527719e882549bd70205d97d13bac0aa3ba526b5849702060993d495c8fa2438e09349c94a34949cf30789ce811524b2529fe148fc94e81b52032089cd620951f71278c6d47bd65a5a483ea57551cf2669e7140fd03e546479f28f860e32d879d467daa26cd83de672517b67b83de6b0517305e95d5454d1526df86a25a151531a386925a350c74319ba544fd6325a483de59650a34289b95449daae67683de6db51070ad9e1143fd8265b983f65fb50fb0fd9775420d08269850c767983de6ae50bf5fb83de60150b720c92ad42bdb9667883f65df50a36ad83de6785083665906b0f79a3d3e1c2ae7368f853f4cb0a2084fc70c99e113f0df3a5044fab7ce83153e1c2be473819d3d4c56a2f684793d1c53a7f74d230c4889a870417301f808e1dc40b705c80b63484ec372792263374eb722a895e3354e9f22a819d37eda6a69588466204d332c59cf102dc0b605c45d755a9542211944d0e1c3861754b7f19e8819298caaa2ad9a5d1e7c60a58546fb19e864917fcab62dfa241067c2be0ab8971) (ReplayFast.packedGroup 6 0x28f83e20f5973158fd63e0f5966566dc13a64459b304181368e4591304d803d5c5d7165da579767f97960fb9b6d5f0cbaa2e997c159fdb360fa9769521c69e2bf8052765547f5b3968e0f996654eec6a259f9b454ebd4764ee947e51c94862e993ad633d90264f83d663340b702d8445603d8ce65d83f264f572b22b88a620f99115c2c89a22880c15b7db2e6d483f267343671308366147512766d912542fd80e42f83f25b750a3428970a0f983f266c570b6bb83d6686562f58b83e659056df5c2980d54cd7aa0f89aed01cc2c67c880723f754eb53a96dd431c99a19f90c54e1d52e54c8b9e54a40374e180360f89729669d9a65d183ee6a859c36bf9bb60f59a2d5f0d7c26ed83ee68b56e33ee86055b7d6e25b783d65b9572b0f59729431cfde0b44f8f3e390c55d5c3e65f157175d183d65c556ef4be9d6a28b403700d975543fd6ee43f59b766d83e60f599fd66dd9ae0fc9ad1635c06e01e8265529c59e17e8e1e38b9d92776a14e76253ff652998e0fc98d54e5c50a76742a335082a23514d070b3a4160b441d707981d51fbc97e1fb4cab341836d24ec20616885fa7958e1e389893a7648d768a78ca909ec21609e4f872e994a511de1ea11d4c1726493fd249cbda2494acf1519be9269c07e4e5492f0d18bd229243870af8f850cfc33e0e1492b08185a28de8acd09ec9a624b892a09e49a72698c16223a0cd659c2860c798b1646ce0a5fd52a74a9929157bd5f20f995ed290ca4284f5913030803d63ec76e746971158dc68e1a8965e0f59635467d19e63e99a60fc9aa563ec3d60f999d1249c56a785465b2498582451928642c92521969239413d04e000955a0f79499636c1f6076803d61bc1da07d809d1ebc7b21eb889a84353b32c781020f153af01494a54e3d3ae4ec89711e6c8924e347031e687015d7d93e5c183ee63340b3262867a09086ee203992602c9ac203d40b302980b159fc69e1a3967d5bec7f24cc505b07781d284d90591e8c9b21e84f3b1d18f395b1c7f21fd93895aacffe7da56773328a8e2da4eff3bfa095583c8e277d558706e803d54ec3d20a78fa953bc5464058c6d538cbba87789d1529ca5a1a38aaa80b484b5b188492c3c2862c39f21528c5328ea4bf71818bf602f449b126938a7979109126d37a265910a8939e6a126939e037917d513c3460ce81e215284a12fdc5ca3ee4abb44280d24c645f37448fc107bc5822ae41d7245853e089827259d8c1e26d88322659d1e07b81d684d8bf602b8fde6308ff617c544745fa07a42be15a33f467f04e90ad11ac1e22a1846a19f53ff3068c754efc6061b8536769496826d99b6a2fa9b6d4d5d69e59b83e257a534f6cd8c4a6e941b706d85668c342c30b0a0a14cdc24689d80d511dcc263b884fd007c01e11d53270079d794bcc01e77f415f007815d059c01e059467f007867d07ac01e07a51f700799c142dc01e51350af00792f10e1c01e0e1415300781513f0c01e3f04fab0078fa941fc01e64650730079445306c01e306506300793bd417c01e816505b0079eed411c01e7ce503b0079911407c01e61b4f630078f6118ec01e18e4fbb0078fb93b8c01e3b8501700795390a9c01e0a944670078465403c01e81450030079dbd074c01e0744fff0079e353fdc01e77b4fe30079d253f7c01e7344faf0079c811b7c01e1b74f970079ce1292c01e292403f007803d084ca220844f8f3e39a260f59af53e3c3f20f999b528dca3642b4f836e483fa5e94f6f0079b2128dca360fc83fa5c94f2310697113bfdc9e3078cfd320c91631d48b322a88b274d4b0f04d813a2c34c536c298922119ae52c3c01e7ce9c5928fd9be0fb975d281ca0667d97360fe9a35281ca3e2819bbd28fc3f228f4a470469f2128fc3ee5f14a3768683ee5ea4a2f5be98d9287d93e0fe970523ec06207346b747e8b5647641d723ea0de07586b642d499f8d69245261d4a252989711f2c99e26187ca1f79335267c7e21fd88064c949874d587f24ca488b042997520dde9226a450330d833e0d185de08d8501183cc92583460b0c780be7538607263831e858432304c87f206541172679f65027c01e0d0811500dc3ee66d402b13b91f9007c02a007860618290464079ec68b589967688f8223d90627888516270903a3de8eae2228e9a3958d7677e8c5100ac02a41f401f0078a1e28d860a2d6401f00a801e00d9dcd007c01e2618a1e027a11a40e801e261802a411860641f905e41c8ade18587e60c89bfd182c01e28d8a1e2d7898500dc01e027860e2048a46728401f182802a287801e28d80364118b5a33fa1e204fa44d1e4c31a8ad460b28d8a1e2d7802a33f809e28b8a1e41ca1022028b0e1e4860a41f479370d9bb20f98efe6be460b2b790390c8d96627a9c110bac58263e423f049a2b502fc2860c79ff100ec68e5aa402b28d8a1e2d7803a02f8a3e08f802a3db90164008ffe2d581320e895e500ac0be182823e0078a3e151803a027802a0ba881203d838e)) (q (ReplayFast.packedGroup 6 0x2689035124d6e202f426714b8106635826609ac0a600f41232588eea3f740670e881220e78a72048826a0e9807e0ce82b612f80660f98002103810e1059729019c12209a82b60e98066124839e20c83aa382959254b95aa4fa94621a7824643344bf124839e20c83aa38295424f2903e553869e433426b048806666b849e121940a1579426042412325889420b583a202188320ea8e0a124806625689421dc933209a833a20f881a057895a019894220c83aa3828772124933209a881a0ce88a61ed8426106812109ac70e50594221c29419019c942224806609a84be0ad8f8a27c44bf22a88ae0e7826a0e3848613e80860e8833a25785d61c58002048842a10c8a5509ac61a12f826a0e783a24f188320ea8e0a54884920e9838e3e2952a52e95264ee930a1fd86c5186c39e0e8879a12488320ea8e0a2588942433910a0b583a63e28802566800a1a7958912fc3a20e7833a256883e229903e09a807e3e284be186815e1ea461b12488320e3807e0e8839e0ea833a258895e22a92ea4a9850a16081365ca841610a857a4bc919912fd45a0918009019c0660e784be0e9952912fc39e5468b260e893c620c83aa38295222a484920ce896225688a6250869e4a49306160922e0b5807e0e38f8a34b87a61869525019cb260e8849220c83aa3828e7e01984be09194561a786264a48e3a0e3850a344a32e40c44bf0e783a21e6849220c83aa382896225090ee433910a0b587fa1a78f8a56240672c984be0e88a9220c83aa3828962257895a25093d24f293b6019a1122d98f1a33f80021c193ee31083e22b8938e3e2800939fc3a239f83a64f94e7f0e783a22c9879a12488320e9945e09190f52c9c4be0e788aa224849e0e98c7633f44bf124839e20c88aa22b8e7e2c9953612783a60e3848657295ae53484fa5458c4a12f91e539fc39e22a889261d4b270e783a21e68b4a12488320ea8e0a49394664fc95963f590f243b90ce4428ade1a494e1124c49239f8f8a2c94fd754d82464fc4f8b2a483aa25688a61d389a6805972d2c9cb2639f84920e383a60e783a23e2896222a88ae2508fd612284fa3fe82ce124838e01f839e0e88f8a1e6905d3fec07e20c83aa382833a20f894222489ee3fe8b6633a86061c181364ef85e600f94524f3951e55d957a0248246521505f20c83aa382833a20f8326744972a7de8b653f5cb260e78f8a20e883e12a847a0e788aa0e388ae13f83a23e2895a229842a1ea80c21198fd539fcf8a09a4b273e284920e88a920ce8962257883a22988aa25082d601f83a60e38d2e2b48e7e292857e1228b2534bc962257841a805857a04d941d2c9c9423e289620b584920e3807e0e8833a25688a634b8b2610a972a1ed80163f5c8320ea8e0a20692ea562945a21195a13e2c4920218f8a0ad83a60e38b660e8833a1d381365ca84321c183a220c83aa38293ad3e2c4920e380860e8833a1c5812210c833a12483a2021838e1c5812210a88aa124838e22b833a02185d61c580020e7848613e895e295cce6295896220f88ae41786e1295c8a622a88ae224953e0f8940d048c96225681211c5c38e0e988a622a8e7e1068ad1175c486258895e89ea2b1124c49212185d5048c1225ca45d725889420b588320ea8e0a124848a17587160f99426000471712488320ea8e0a121848a3f544931c595122508f8a258955a29580020b5840e532839e54b849e12484be106841656d943e2ad80a20db8db674b8ece104855655f47173e287161038a56000471722a88ae0e784fa256894220c83aa3828f8a1dc93fa500940612f946e0fe95421c591d951bc8320ea8e0a505a3ae476540750183fa546540354383fa50053fb52f83fa4fe4f8b5028f89507c42a5ca4f8b5098002507849e15783e651b455f22a88920e783a631d942600095123e2955a1579285507d42600083a60e788320ea8e0a0e8879a56e959254b946254495aa4fa869e091941e15790a956ec3e6507542701f833a103810e10583a25ca541f0e9839e20c83aa38288aa22b951a550950e55383a20e39c624f2903e13e94be1a784be427540b258895e8aa4a57674955a0fa9409124d4260fe95b90eac3a60ea99a602388323c9833a127941d0eaca560ea99a60238a5620c8f260ce84925074a570e98a5612199a602388323c9833a507c96220f894222482d60058742729803d47fd1c214490c1295d9a620c88a622a88ae2248a5675493765bf838e54b95123e284fa47f94c9295d41e54683fa5bf83a22959405507c8326698f2622988aa22b889275496fe0e8838e29586da13e881650783fa33f956d507d426500941e67f93f947fc4be47f546f0ad946d67fc4be31291fd674c3e60f8942166bc96225082cd669c8a622483a60e886d561dc3a631e57175c583e266953f70f593f55ccd87666b83ee5cc58774db83e25cc445b1168d5e032574f5d383da0f898795d3d88e0fb98752daca3a2da57334db974e0f5971d599d4ae52c897128fddb6) (ReplayFast.packedGroup 6 0x5109dc64a6530b6099a624b499ea1d0929b2b09b8117bc0c64b49692609817e6e599ea01385ee0e68a8269894da6e045ef67a98264b4969205f99460ad98a26e5804e0259ba6297929a0e49b36091834e4cd8da619e869e3599b8223e884217b529b67a9ba62979692013929a60952d360997864b481765a452d30ee971210399ea6e98a5e5e1805a4a6d75a698492f29f892d3ecc49e6ee464b19e869e1929b81357cab202884d63ec8369332d49a550943a55894de52f4b2f52b83d655b49872cb8b322ca89864a692d233248476889ba20f59af100bc38e4c282b6697936e6eb802e608809a014989e21181ce3578d1288983626ea84c210b9b694dbc49e122989e1169b1100bc09a01f842a7fd9b6a1c182b61308416627824639083626eb8db61229d2e6c4908a00b530b09182b6627530768e83f270f52eb5d083fa6a452a701192a66c183fa5d852a70f8975509ac06e0418269316c9ba0a18c591c0c72e1c04c5b31683154a7c89e82452930fc804e607975a696524f6e683f2687523362598826278bea628522f2c08aa1007cc260074cd314e8cd1487ca8a74e51e76b3918946fc0d260d4bdf2f78a4946cd29e54c83fa0f9975145ec3a68c7517326d897100ec03a5a99bce1a79bdd00ec03a5a886a26f4403b1a48039455c06a6f9513f5af9d1943ed98665a96261b198e519fcfde19f98d943ccf267b48e0943bc05615a9d35159c96e2558962253856675a50e30439f61433cc92489452b2968529431cd8259d506b22f88ae90487b5417d7aa5e98b9e5eb504b251899a5ee503f5f697e22e797dd40cc8e27804ffb1c186c5247d932248891d3f5c292266907d3e9c41a5678cfd3e8c10e7469226067452b1a78ab214a8aed3e2c70634b4f87245854e7724f7f2ca8c9d3d6d7324db4ed755e95822e7957d2f2dfb625c447b12b8bca11e4eb717993be4494e7f64d99560fc98c919fc1367c844f326684f1057c15e8ef803d077c67e43181de0b14e77263a1a139ad17257c470b609870a6064dbb0578db937ac5ce8fe4d87670870e0f983f266f433f04e81360cf4d2f65b998a58a86c663a4d2344f962e0fc83d659a4cd73359ba133ac17e05e95e60fc95d1336c34286f4cd768883ee5ed4cd3309890631e4ccf05d817e5df4b270f99b0a6be8c4a2c94ca76dd9bf60f99ad5320e41a2f04c536ad92e52e3c2be7e14b8760897fe57b8bea6064b270f98c524df4ae345692de03792c92b2dbe24514a730d083ce5aa4a5766683f26a04a43330844527fc3f268897fa05f9645161c742161414b0529bbd268da2a68499a25918bea68d490b6809b760fc9bf5226c34629047a71608ff11c3d17a670467780e88c2320465f5e5865e0fe83f25c7465f43e99d9196d71677c45a7169865a0fa83fa6a8465b5d183e659f45a76a997720f89b3514aced638f81322bf41b326893e245585a646f402739d865e1c3874e1cb87422039c9a1c184be226841a10b84262428c923228cce196a15a04e813627f89e20ad94f606c802614a92f106cc6ba0e783b20ed8bd612b913e3e38be21e999de1b19995009c47a00981b219d9fe527fc41a784490b26d8cda22788aa0678ca5226c70e361865e1d3880e273890a726889a196c4be8568659242c38e5fd489b1c389ce19787421d38ca21c197f60e983a269b969e1f19bc66ec9aca2e79dad1f1dba61b19b811e9c7a671f8f8e1f19be62ac8d9e3449d0e0da913e02496211f1d06a69847a768c83de6b1470f1979c9a262870612f89b63b99fa627e889222788a224297ce1c382b60aba3d61f18d223388cd6196842a107896632387a61d68dea6418d022a48a4e2f589fe2268a722b28a566f08f866e24acb6258f866294a736778f8667b4a5772d8daa3918dce6069b865d69a55226da5a60799e25d69b991f1c65e2629fa622489fa5f3890a22788a21c382ae8f582b63b99c9a1c184be26d842e2e58426336865a25987a61d68bee6418d022a489fe1f1989a6de9b9e22699e11f1c7c63a049ff6799b7e6eb989e226c9fe72d47c76f29b8e69b98aa211868e1b1930e48b92928db91611e9d91a1d8470f1788ce21f18cd9197c65e3c0889e240890a1c384be54096ba2e5865a48c470f1978ee63c0890281d890a227889a2d984be3388e6a335841225987a64ba9f72540841e428800a19683a66e59a5a6de8bea6e4465f19789ce2d9870d273c10e1048ec11c3d7f61978eb6263801a26d807e0e9a2460e39ff67e58446334870e0d58ff5197c01a1068b8e10b8b962e1865e2d983565fd49a34f8921d256c41a5fd494337b881a0f99af9206e0267108c4a70d455f43891b112fccea15784be20690021518cea2419dc9206cc8e27347fb0e798751c5c3ba62f470f3d68ad1186c04e5d645d70819c8e1a9455f1519e9d12fc3420ce890633a84be72695b25c4855e3e844bf86283420ce8cea241898e2b284be87095b25c4855f0ad84fb15180e912fccea24194fe307904a3e98f7e))) (q (q (ReplayFast.packedGroup 6 0x48e92960c6909232190da3c59775448d23a4a582ea45a50934a5931e427831e8569092448858255c51234a5913691290a9424d2964c7909e856831e45990929019121459d29691290d9424d2964249166856909d448d2969128f3244851630c79169408c5ca5b847934c587927178ea6764935e4279c72408931e78191d51e4d09e1e496ae81e930d1e4c2924c587929029d8207191691e4d3161e4909e781930d427d316458909e4c6831a1e28c423288cfa05b93164c08822496509f4c5909e458e07245a509f47293160a1931a42790aa7138f323a991927b99b1e0509161427d09e79e814287d9cba4c0509f23792d2427850e52952d3237851652991d5472e292436516340b9301408de3245a479345891ca2479cfa5be42677c4831a1e287920788265320c46214c85be787902232083ca63652c333f80454a6c8ae1059f494a2d72204383aa413521714294a5481c216238850a8a951f327a969d477da8a1a79a7d46ec2863ea51573f795852fecc1e2fe4b9319b8b912daca222da51036ac85fe69550ef44090ee485510316485a24a290ef168859a90192053fee15a4424fb30819c653d0c24602694853a7c94a25b82d112ec4c212e9a4514ac4ce14a897137bd7f20fc984531bcc6e31e8c224004d173a78059250d3920719185206cdee206a0263458c4a2504f074d595ea84483fa5b64e9f6ec8b9e6f14daf20187e24d64aeb2ba84c24ba4a470158a4671549c327081328e6451344291fa144939d345c3e66c24c4722a80612cbd1f244085124e44aeb6fd83fa5e64ae76bc83e25ed48e76e49aea0f59a15216d44689b91f91f1c6f690746876b883d6683464b1bba141153e15a1538cf917bd3aa05f94e915ac13604e85f1000c0024dc83e24fd456719b995914ac95646e9665133cb2e000436f0a38f410d7c22a10aa165072c56643b40f73009f3e80f40eb02892ed02ac9b63a78ce5029d73a0fa9a3d016c0a60169bb602a96920e88f2102ac0a65e1805a6ed817610c9825029c0a6698805a6ed841a6af994602a969202681ca6cd835e0e9807e6e980f62ac9ff660982b674598a2370804a0918d36035867a1a780e90d7c0aa5a481ca0299a626cd805a6ed99ea0ef804e10b84326db9826130817e8889b9636d8a8236885ed072c3b602a96920e799ea01380a6698835e6e940f702a96920299a620169bb61c1843260987c605f87426e540ab6ef81ca6e5805a6ed80a6698842e0ec84320e883ba6db9b3660999ea6e984c20288a5e2ac836e3718e9613387e22008aee310934e6ee80aa33b8b9647740ab01ba1ea13b87762f48cee32d90ca8c48a9622f80aa1b280f5133dba62979a626cd9b6e130805a6ed9d5a86091fa1a38c424d3a1ea13b9b826ee8a962f48cb633b41cb031994604980a6698805a6ed87ba10c89ea06598260ee8d4e35583a26e98eb23c199ea2ec9d5a87b9389029c05a1099bb5016c05a0e39a6207296920299b96016818205f978660999460ad8416628839e6af804a6cd840709185fd072c3a201640eb1a59b81029c05a02983a25a440a765180a60729b82161978610580e9072c05a02983a66e9840e6988ffa01680a60e99ba60e7840e69887ba0ce8b72891978614a8c424d39bbe8dc9bba5fa881e33e8a9a105841219892c23ffa395029c05a0e783a20e9838e6cd96926e99a62298809a8908dc23718d363a580a60729b82296869e2bb960a4d38fb262841cb016808e2a78d1a192960a07f98a1029c05a6af83a25a4838e698a24236d84d20e9839e2c787061f187425e180fe0f180a610a80eb05d9825029e24236f8e066cd805a6db9a9a130848a1219bba628934e027c2461494063067856a3e8405b67a80625a4804e0168406108841669897128908db636885ee01dc7420209ff5018c68610183b26cd805a67a842a0e59b6e1059a625c49d3e041806e04f8db61d08da24559b81016c4ce5a483b213396920ee80ea67a805a628806210184ce5a480a66e58b726e99c6a2978aaa6f98da636b84b23598e962ba867a1a39b8201d8a961939fda0278842090819a07240eb67a805a628806203a840613396926e58b725c4806e09a819a0ee9ba671a8a5e2aa9be63698dae12c8d663a58aea19e868e7f49b820908a96193884207246870ee9ba5016c05a6e984ce0ee9691016c40613396926e599ea2b58a5e2aa8ba60168dae3a58ae62ba934e1a19bb9016c0a667a834e01697860ad986e76a468719e868e2169b81133db96101868610599ea1018422698804e6af971217f84ce0ed9b3517fe2423708d362c7809a03587d620085fd1a1d9ea0139b962dc9ba671a8a5e2aa86a285e45ef75f9b81133c24662882b665144072dc85ee5a492d2049982667a955655783b24a683960ee9b366e59c6a6989ba673c80a22978b122c7a3327569abe10188e63118c4a1a386860d083723768d166ee9b820a482021338a964c991f94a6c5ee5a492d260999ea0ee9ba60e58a5e698930a) (ReplayFast.packedGroup 6 0x3f782aa36e80920de84060da83a607a81cd0dad68a5a5964a2009149073c1d603480ce3a09b9a696989a298836a86181cd101c1d64ea80ce10145ff2d9873e01085da2698ee502ec9ea4be40432ef8a8e02e8e0a1938642010808a1cf9d3a101c1d687493aa1a88f1a00d83b628f839a19683aa17b8406091974e5bd45ef68f83da5ce440717f81825d243ab61e99aa101999502ec0ba1cf8b6502ecb6674c8a8e3c68b660ea828a0a386361cc89be02e833a31fa1fa4b040bb0ea828e0a49c5625589622a3804618d8bbe874821233f8cf63f7905a30780ba17b43ab2a38752011862a2ef9d3a0ea47332a38b661d4862a74e873118ac95e25486291ccc7322d980462ef877e0eae22e0ea477f18d8a8e0a3828a0848c7e4d689027b4937628282aa87e83b68b647332d980462ef8d8218d87321d48a8e3f6821274ea22e33f8cf62ca905a30783aa258828e0a28fde31f80ba4dd94ea874877e28f4d831d4804618d87322ef8a8e26b89023f6821274e8b2a39e8fde0eac3aa4dc8d8139edca60de83a62c2a1d24ea8a3e33b81821f88ca25d29dae5ce4d6b0ed84b12efc75a2d94b8f1b581d52d3e2ae89049a72198ced18ac96e64141c32a39d3901dcc920a48f39012c06601fa0fa012841a88b9e1227a82ae2e38cbe33d404b01d806683e805a0e7804a01f8b4a2e791925598a9e1d085861a58f2639e813e1119e124a288663308d69012c07e0ce95525a39a5e6ea9b32026a2426508db637089ea0ab82b63588d362e3989e58289660128246070867a5ee819a480991101dc07e0e7842a10c89a67fd807601687064d98b522d391925a39a5e6ea9b326df809a298a2420d584c2180805236d8dbe32a8e3e3818bbe188862a03488421498c422f98c0285151932e796966998bea6e1516b58499421a79939458d16275251676ae869e6ac51633108cf134cd64a5a5968a34c95f1454d59e33d50f363d82b662344eb13a84b12dbd0ce33d46cf7b48b6e1b344eb13a84ad384d6966e1869e6ea4d0f5929a561a79a5d2dac6d245481d5280c33a0d08b6a5fd45bb2db90f1001c5ba3848d0e7508362280800675951371a781d5448c03e0d4a30d436c5e2105841a7ec50d775181d5038c0e20754f933188045264c1f601b82c5198dc3a26445d3183a1c6174828613c80163e49539176ccf6011453f7679f3511ac662075438b176853e089838a2458c3611a50d388081d542ac902075502f71b81d51f6c7da40b8ea67cd509f4ee9b4d424e2ca5c341eb08881e90eac3aa44c8d811e9c7a6406505b24392e140ddcca4b743ab20c83aa38242b3258895625b82920ac96ed408dd560754f9f2f392093d8c6d2075489b288833a2264ebb3088ad131bc54631b40f303c81d5170ded2075429f0a785c1283ca0e0754e871bb8d7f82281d5323c98a50c47a379887b11e5ccb60d5a1b51a2cade0348d7e470445f089a0c1075d31a1e5845e0a1868a30781d648e85d23e78f9211c8316228907a3d84797117868a1e8831e1e58cfe49947a31a285721e5d23a075c68a11781d64c580be181831e01e90360a6450f7a58251075c50e4a581d616387951e4d3967cd450f4a5845e075858e143a1223af8e3281e85fa14290d9143c97a4e0445f45a82de1a292961e481d6085859a1e8931685684be4359f66143845e387a3824d7980a42a90e664593011e8c68a1e88c1e4a581d6166a0664c08c8e4159239323e0d64e047a34a581d61668797766931d075c1d647547934a581d61e493163d591d51e4d2961a281d612f87921e592364748282142847d1e5d2960759b4290f91911e4d29607585521e485161e585fa75c91d51e5d296075859a47547931a284be4c7468b1e49321075c79207593210c2c59258341d71a281d645a91620c241d7075868a12f82420b79e6e44d468b07592964c59fc245a82062019c4e3a9935e0968e861e841d7436a15a07582267f08c3640d916a053930271e8e6633f8dd62578c8e322853e6308a4a0788a85075ceba4369fc21e5916a4a5931603796060759c5e3a9935e096868a1e8d23a32490211e5d42e5f9822630d89b64c5960640d8cfe37597d614f9c8a76c95ce20888261e5905a3ba80721e899b13aedfc24c588063ae8ebe71790d2436916a4c581d740d9312075931d3aed2967f08d9a45a868a48e82923ae50237c08e662dc9f764c04c8316099491e4d0224c58c824a590928bc9312232909e4c790361e490da4859121408d29685690da459931e912902245a51674a5909285690da40d902245a9da6448c33e475502332090920a49ff240d9021424d296424a15a448931e472923944dd2964c7923a4369b4245a512348e909244d91224755137321a15a4368f164a5512385690da4a5858258598fe45a50934a590921609239424cca233d994a320d09232094a24484c834a591364c58c82238921647551370c7916a320929676991d5320d122436929685687910cfcc8214ca35e0cf9071448d122)) (q (ReplayFast.packedGroup 6 0x10802a01680a65c440d7010802a006805a01780d65c440a7011840e02940d710380fd017d77a0fd99dd010c34a0108b4a017840a3788e7200a838e5ce809a0cb801a5de80521808a920e9839e5e0976a4e69d0e1a78ab2296870636d8dc23718b6238f8d363a58b1218980d65828aee35689822f98851017c38e00a80ea0e9801a0cc8d0e00680d204a81320de9b7e01798226ae843210a8e122c7a24236d84d20f1908a121848a6278e426eb437b006916a0e7812a19e8b6a1a78ab274380926069b2a36d8dbe3719ab210c842a1348e063868e126d98b1e13083c64da856227a9b0e208848a1de9b8a2e08c4a165851d0ccc39e04c812a0cc9a565ff9a5e6928a5a10c841610a8afe6999a3e6948e3a3918aaa2c78dca3b683c62bb85623129a461229a690ccc12a026833201798226cc9aba10c842a6ea8b1e8908db637084d234d83c6582908a121989d0ccc09a04c812a74386c636d8dc2024981a6ca84d234d9ab210c842a5829b866d998962c784860f185626c341a364e99421b198dd03ac17600a404300a838e00683a601680422da80ea01180a7029841a10580fe5e296e65e0973a2e7809615340ff105805e05d8bea5ff40eb00683a6010838e00a8416169805e05d813260686c65ff40a75de809305d8416606405f05d841660840430e9801a016805e0e380a600a8bea010405f5de83ea6ac40436ae83ea5e0402b575802a59680fe4ea801a5a181320e9838e0e7968e592967a2ac805e57c843210a96965a08b1e1309d4236d84d238f83c60109229017c02a4ea83a65a3838e5928ab20069686296839e59e95d604c965a03f8332180805e74580a236d9d2e38f8d0a024969610b80ea59c922a3b381a25a6849e58040eb00680425a1409338f84d20cc801a5a186022c793b2356844e59c8043121848a5808dce5a6402b0069686575805e10595f200a841a103969659283a6536963100ac01a5a1802a575805e006968e103964a10595f25a1841a5a58a5a844975a58c402b575801a016840e592969e00a8b6a5a3841a10591925a5926e57c80ea27a80a2328916100ac3f60e99631006c042006802a02491ee105926e0de91f202d409300a801a010809217f84065df978e27a970117fc09200a801a169c41649b837a02d89ea5e340930608176024802a006841649b80b627a982d024c182010805a0fa802a00694d646c89ea4a9402b0068042016802a5c491ee0e3839e02985a6024849e12294f21169a960fa9765101c05a5c4838e02983a61ee80ce06084325e0978a71a8d9500ac01a010805a011840e104841a105837a02d840600a8176025978a5ce854e2d48b9e5e083a61869719153cb1603a9026328877a33e88223108b0a752978100ac01a010805a43f982a605839e0e98092604802a6084407006804201695d65a596820fd96320e783a6024967a5a3802b12284ba2e780290dece6a033c17e06096e502dd68a333981d006c042020801a1d587361d080b618f837a07580ce101862a01181360ad82ae40a85fe106840e10484165ca8c5a02a819e0c988b6153827118ac40626b8662043840e105972a06740cf0de81d602d801a1d08042016862a198841a103841620aa15a1af924e5a299e2696981e0338c3d1afc1d62008e820348d31198cd2242880d22008ff918ac37a07580b6006874201080461a590a220087fe4e2437b011837a18a86621a5c10e2db466318a837a01180b6010805a33f85da3108b0a3288cbe3e38ac6361462b18a863f006874218f8416584864364f817e5f4463f0109e1118ac042006873602d837a1d580460ab85fe106841202a8cf517fd04e45c85d9101c34244c904e067437b02d801a1d087361d5808201089ae7fb837a4a2819e20f904e4a6834200f437b00687427fb8046279863218b80b6010837a2c29d2a12f8546198a08e0ef8fae103831e0ad8eb50dedfee0de82b6226437b0de8afa3fd8ced0dec9e60de40b700687421cd80820ce83a60e78a9e44c804602d929e1019fee2799ca61b688be16e837a25b833a31d849e12281ba64445bb019819d101c0b600687422a783a60ce804202492c24958bf274a85da4008ff632d959e1048b4502dc04638280b60248bfe33f40b73828046006874244c8a9e0e380660ce873602d85b90daccbe29040b7279813607f8866181819e33b90ce32f8ff632e8cc22e480b5006c082010805a006944204f8fde044836a0e9839e2a78f261a5913207f886662c8fce23d92c28569dea0de8f021eea3565a7824662a437b27a8cee74a8ff50dac08204f81127fda3c6010805a34890be05f9e1242882b61af934a3e3867a294836a27a881e5ee84262e5908233e8ab27438c428c9436b020a3c601097f5024c0460248cfd07ac05a71a841a4288baa3e340930e783a64958091073d78a0fd99ed024c04633f8e021764043070804220c88422ef8a8e2d982123c68b5e1cf875218b863e2c48b2a49a81d617f8ca226d90c61f1828a) (ReplayFast.packedGroup 6 0xa802212180a60ad809d029c042016802e008801a0e9838e0e796865a5967a592968e5a696721808a662988b162e7832e31293d5027c022017870600683a60e381a1017c022027849e121805d027c02a00680220e98b6a00b807e7fd813e04497ba856898e0ce94423f78042016838e0e782ce27a969e02792320918d16442405f008802a010807e8f1839e44184a9010c02a00680220e9805d00bc01a00a80220e98b6a00b8a921d3a01500bc01a00883a610b8432106838e0e7805a2e1802e5a1965a59e964a5a38b1a04080a28868db61348e3e0f1922a12284865a696023128dce2d59d4900bc02200a801a0e98b6a0e3841a016842e4d980420e78066784913202785ba252896e00b8a2a2f68c8a73985da13b84ba7b286b500bc02a008801a0e98b6a1069e12033913201085ba2cd842e0ce8cb600b848a15b8c9d010c1121c0402f006802a00883a6106838e0169e120e7809e00b801a00a80220e9839e0e3805a10684322e19e12025842e4d9804211282b612a4043006802a00883a60e7838e016809e0108e3a3928d1234e9d0e3439a465828486620409f0299b31010c04200bc02e6df404301680426959b8a6c39d0e1308c4a1218dbe48c8e0602740cf0d58021029db2a2fa9a49010cbea1899a461218df9008c0221098042008841a3da8d2210c90be05f90a278480a627a97f5029c5da4b08b963f4404300a801a2daa0fa0068022106805a3488f8e4208bea67783de6ac402300880a61058041029c40e008404300a801a0108b6a00880a683e802a104810e01180ca2db8fa633d40cb0068b6a104936601680460d089d627aa15a12489de032910a03481d620586d634188ba25b829233985ad032c01a2d581a1029d64a57c9632006968601a8a765d69695024c74a1cb80620b34043008801a0e680425a196325a5964a01a8a7610580cd010c39a0ed802200a801a1048416010a0fa02499ee6e1982a7129b3a6999b720138096130a2ae0d840930ed839a105804283e805a10483c20498b1602499de525949e0ff97ee672999667686020148a6637780962ada24213098c636d8dbe3708caa0ad8d623818d3661e824658286821a6852630280fa22340930e68416010a0fa016809263785f689040930e68416010a0fa0168a6a0138092332975a0eda0fa01693da3698d660ad839a530988269282463e880ca23e83ce691884237e892e2bd9d01024c04e60680d65ff404319082b6024805a2cc8a7a2d88706029817e5fb804260a40a72f59b7a6789a5a6e694da60740932d28092678a0da4a49b99024c17e5fb982a1c2804360684e65ff402300a801a008804202496966e18a760138b661c1874e03a9b99024c042008802a0068092029805d033d75a57c40a7006968601a8a760ed839a59e964a5d6834e57c8d9e10a8d1274f9681024c042008801a0248b6a029804e0ed839a2d987060339b7a0359a59033c04e0338246440804e29d80eb1a49929029c04200680922da802200a80a629d839a03a801a2da8b661c184e60119dde88b94be75898dd03ac04e2d39a59029d8960ad9939024c02a83e8043008802a006805a348870e0f7804e6ac80420249aba459849622190f1024d0be0168a6a1c3839a5d69081010c04e0168a6a1088b4e420402367b801a6778042024802a58c8022428839a420809a8878db63708d3638f83b646780a619e99f68ce802a00699de0ad987a27a88261c18dce4b08c6267c40a7582910661e4023016802205f8e3a5fb8d12108a242420409300699de010805a29999aa58c8f8e1a78aaa2e78f0a66584963b48dca3938b1e0dd842210791fa2de90be44985aa4ec404300699de58c802a010805f83e8b69010c04283e99e1010c05205f97ee10883b663199ca0ad83a900ac0a600a805e010809205d97ed033db2e6ca9b3a1399a49024c0ea033805e029802a00680423d9809205d840e104841a29d97fe604981660aa2ae74f40eb033805e029802a006809205d81320ed83925ff86c660840cf029802a017804205d94e9017c0a6017802a00680423d98416108843210a8a3e3d680ce0f685ee6ac80d78908a768ab40cf04c812a3d999de66a99962c7809a1b1a2420a58db636f8dc20ed84d238f8e0634d865a0f184c215899c6033867a03485263108d01033c6225828a6e61e848e67c40a702996e6108802a010971a5ce809a02996e6006977a29d8f6610c978a2ada341029c01a5de80425c68a76017802a3d980a6075869e5e08a7a0e6973a5d68f1a5e240a700a801a5de80425c68a760178f6619e80a60e6973a8fd86221c186525d69789029c05e00a801a0108f665de971a5e08a760d38daa391a3fe2bf405f00a80425c4805e28d8416033405f010802a017971205d841643f405f029801a010805a017802a035804603a867a5c69712016839a10684165ce81ce43f809a153871289040eb03580425c4801a3ed841a1059049035c0421699711029c0425c480d6169801a)))) (q (q (q (ReplayFast.packedGroup 6 0x618b963998182259910a58387ba1ff8d7d171d17e16b927e144938a33f939e0378c8116bc5124e2917e06185ae33f939e36c80de39491f916bc18632485124e2917e16b91fa1718b720bd8e664d845af0618c1e144938a45f859a81990564d844db16b900d060c5120618182136451345f92d618d818612f863e856910a144a38649f463f45f92d618d91fa166818612fa15a442851218f933e794863647e917e4b5859a06186a6050814e577936118fc18612f939e26f800e45f46374b5818612f939e856910a061863679b927d18dc5168e1917d18cd09e3d8462f1048fa518ac9b241a462733a8019188c34254e41232558121186d5fa3d845ff424994917dc59a48145ef37b981d0acc94e0ac45d74c19bc516ecae66e845b347992e516bc1f619f45ab2959a5913ac41a273447b13a8479169c54a19d40432328041168c99a1f1457f3c78f6d0ffc0820ff436f04d836d15ec67a208456319e864d14fc67a19141d71b681d5149c6ca075451f20281d5141c62e075449b18d81d503bc0ee07544672be81d5113c63207544432c181d510dcaf2075428323d81d509ec66a075425719981d507bc90e075418745f849a856910a4b582824e9818633b939e7268aba24a4187126a15a442844e23582824e981860318aba2058b0a87e929e22f865609e91fa755837614e8c6a823418741b849a856910a11388d64b593a61688206061936205386a63638d76095850a47e833e07b41870a0849a856844e4b593a644288d606185a20819cae74181422dc86a632c8d9a35b8f5e095a28e141850a49f91fa1108435061d06e168a15a442820623581d63cb91fa14793622038186050882a73a864a2dc8b8a19c8cb235b824e06f9002119418785681d644282061a985d636481be35381860498e7607bc1ee49f451f168814e1f59dd50a0c49a856910a26f828203481d603192d645f93a64cf85a2003939e2c29d4624c93610a0d3a64b5849a856910a147850a47e8516113917e41b939e0a0907249f4283241933e26088d621082827748c8621f8d8a36393627318e5614981d618587ea23398ee1ac45272418c2641e9d6d147d3a64b5849a856910a24e917d113d2d645f937a126a15a442820626f853e219a2d28ba8cee1848be23b985261ee9dd23638e561479c9a07580d223a844e1aa88826c5451f147939d153c86607f9f2a33b94f514fc53e126a15a44288668ba8be23bd939d14fc49a0a4886623c89be33b93a23b9800e2ce9345126c53e33d938a4b5939e45f93a684b80de43b905247e995e12685be892927d14fd17e219937a4e2897a232853e47ea1064e9453f4e292d67178ea64d78cf6528853e4429dd249f453f309891607887161c945274a08ef649e451f00393467bf9241098c2623f8446310296c910ec96625a811e15e44371189dba79d9c965af843610e87b5139c8a68c644e32c281d50e2c816075418333f8182404944633d938a245854a078838a2fe92190e2c8664ae9012835838a47e418333f84e24e28cf6060854a245944e0788bf9138c45e33d418347e944649f817f1f4917505ec17e576817a57d417f05f81825ba44bb60c979205d96a50dac8c222f8369125c6f6008445b1a3869e0ca444f4a093a2460a36e4b6434b1b4834a07543675db97925c9973e5ec8c4a17a8365109ca5e186442317a84c2157441f00688e61b4832a075869e59883d6681440b708869e70240cb0328019101c9ea76a43ff1d08d1900ac02a10183e60ff9c35101d89259b845a6a743ff5b6869e70643f76ba9c1e0f99b910fac3a642843df22b94690f6cf82707434b00683aa0d283e259843ab0ea9b910e4c3926e443ab5e983e26ba439368583ee5e940a700680a60e4869268283d66b7439358f8019029d636006409f0e983a2006809e51f80a61a483e66b7437b16080190dac41a8a8434f45385b24ad434b5e795e25e983331b491350bbc812075429723a8d7221341cf1628f3e1b841c7442853e4e241a318387a504ac12a4b2414b24481d504ac58249c40ff4008c1a2f740fb3398cde567889e22e8cfe1b384e103ac46e12840cf0a4857d032d6620f98f9a70040a75b38692703409f1a8868e5ac83e659740774939c2500ec03a3d8405f1e381d5010c97a7d0402f26d807500ad1de59540236368fe1006c046008802a00683a62da80a6033910a0e3802e01087ba0d2812601783c20ff8de27768d527cd81960329389017c02202780a6033910a010801a0e98b6a0e7805e61c89ea3f1409f008849e027405f008802a017807e00683a62da81360e7833a41180ea10a816e0588fba5b888224558cfe1229f2d03ac02a008913200683a62da805e019807e0e3828662d81360ce8fc20da89ea17640d71788445033c0a601780ce511801a00883a62da804200b838e0e781e2827a15a0bba04220887a24e28cf610a81c68c4885a4d940cf00680220e980420e38149029c04200b802200a801a0e98b6a0e3804a345409f) (ReplayFast.packedGroup 6 0x4a341170559146051922204584be03f81220c7928e7c687be61782ee49441633d28b8d055c1560459221055c0fe04881a248841470489222055814604589be0a780fd051c146469415705191a6048922205585160458c1245180fe1ab90aa263851602f831e181812627c81be1ee825235e8d763538e26063990e17e415705192220558fee4688116058860a4504163488814646880fe04589be0a78121051d286488812214581460588156491914600383ae85f897e14d81be8a59b01051c162488812208f927203f9286451814624f8389051c1563fc818204e81363b88145060c15608f927205880fe48891463fc899a048824a0b5801625a828a24f8181092d222048815608f927205880fe451820606fa11e35b8d7a34a935e0968d4e3cd893e42a81de49487e23b7963a19588820319caa2b581d508fc1620928156328823e05081c7451814e494851e071424b26f8122090832648888e20348dfe3ab8d7609882c606f824a09385160819141098cdfe3af8d560499bd908fc9be0488242058832608f826204992aa03f42633a9935e048899a0b4827e37c914508fc12223889aa03f41630558502177849249c8e6e050812203f985633f88062dc843e4a192aa86781262d292a5055d22205592724a381224a1a44a3cc956a451415726f811604888e246992864a38ff241491460a19ee605581620509aae491899a7c498da66d82d507fc99607f82d508ec38a40b41df11a82ee447418326690aa0e28766060849a00f418742a838a27c41831138c3626d823a09e9fe6231883a18e41671bb8181048d0b2048a15a49c412342c812205980c603c8dfe1ff8ebe355818651380c6065812649180e703980da266826207741e70798305061cdfe3af8d561ffa435059c16606182662b281660319e0a8ad814a0498dfe1ff8e363af418714b93dd059c0c626f922204591a281c818644687f21e296ae0c68142466823e1f0412326f90b2488811604891a6488832205998860c6925e81c91390c8c842078889a0998aca62141874468186465412342c89be0489221061c99a061416723f9e85048c866078944e245927204591a64988c261c99c5e0318ebe35581660488322491412326682d60398121059c1e2245872604980c6065880603f4117059811681e914616692728198166045854a245944e21981e244c84b649892522329c5e7bda10a3a98eae09f928e4d78e5630790e603f8a8681f81422018b96139821680e88c603180f2195866e1aa8ff6185900a491421722f821a8c29121045c16649c81165ab92863139145045c386085859a49c928646381150e1c1660789272451918e0c6878a85d81426ab9245059d0b205992710d6c256149430726582d50a7d272068c59a14285fa387935e1a981423888e62602847e24d89227a29da606841c7494928e2e5846a1ec41a31c892524a392460bb9f7d062d04600f827a812417f0318019059c8e2142820a03f88063d590327138836529879206f8eaa3af858a1638e62355928e06891460a18f2a4949ea6491899a13c80160b58faa0498e5903fc0fe05f92d6062938a059831a44288e207191fa14294a64e941c7071817e0a1829e13c9f1241b90610a7c18a4e2817e059831a44288e203f92d64e9933e0a7921647e429f062938a05f81660c6910a23896c686b8eae395897e03f93a633d92d60a7927e1659f4685c939e301888214c88664de912e07b84e231e429f071818a4e2817e059831a44288e20a79e7a906814204989c50a6c16e7b941c707181660ad818a03f8cf60ce8cd9071c1fe07681f605981be05f831a442818a4e288e205f82864b5937a7178eae35d9c9241891f9059c17e0a1816685d9f22076906e15a416705f828662c818a03f8cf64b5938a44481c60a6910a23889ca3ab8d760c181be07d81da72491fa08d941241b81650c1c29a442818a03f8cf6071817e0a1938a4b582ce2518306504830e22f823616287aa47e87ba1e4430705b817d0a6c18a03f8cf6071a27205f41c7062938a20799821fc81c503fc17e17880fd071c7de4ca40ff05f80fe30d82367eb40ff03f927e05f9ef247e818a44292d64e2858e142820a3de88e207185fa1fc8e2638b8d767769c9271789ca06f89764de933e0a0850621840ff062817e0a189ba183a1c6324829a3ca94b673f83ca3bf926613d843e3318cfe0c5862208c98da03f85d20d683862d98f210a6c57205f418b3fe92d605f829a0a1831e18180be821950206f812622890aa1ee830603481420628d4a35da0f65b0429b05f831e18180be06f807a1649e0e17191fa16b829a33b45af4b5817e0d183424198fe6094921235b85e2764a2e641d459305f84be18181be1649e0e47e85ae171cbf61728f1d16bd2d64de88d67248d6e76493a67af927d164d96605f451342aa085061c2860c69d8505fc17e4b5418311a87a905fc5124e2917e16b927e171818205f91f9060c5c6144917e4e285ae49f85928199362)) (q (ReplayFast.packedGroup 6 0x28dd8e345409b1068416001a3e620a84120d084920ec83ba01b89ae00e80fe04382b610389ea279809a33b84760288802038803e20f80ea3e840a303f806a2b39d3901ac06a07a409b0ab810e4339f0233980aa22e88b21cd81ea149880201ad6de42185ee10885a9001c10e0ad84121058342001a3e601b83ba0ab91ba0c9825e03c80da455803e20f806a025ccf61a5862d01ac0fe200841a13a8926473857a5699c2e2e881ca70a400700e810e0ad8412105841a01a813e02080960c989ba58683de3e888a222f8efe33d809a0ed800601884a1026c0fe2e3880249d8461025c03a103809615083bd025c10e01a813e0209ec60ad82be8b783420eda0421e6800601489522cf9226325806240586b9001c3b601a8b66006803a10484161069d1a0478efe1ec8cf6001890a0fc9dc217a99d501ac01a0af82ae00e80fe04382b61048416103834201a83b604e972a46e8326810a33600f821a06e82722258dd60529f9e024880227f9c2901ac40e00e83be0438412105834204e91ba8a1403b04382b61048416103841a0d080660e883a60e7807e04f91ba0ab803a2548966018806a0c9a0428cfa33666d406b10384120e7810e01f806610684160ad83a20e9803a259895201890ce48982be0ab813e844834201a89e227a9f6e0d5810e4898c9625480660d08fae0da8abe1ae406b32589661d88a9e1538fae1ae85620958eb900ec10e01f82ae0d091ba04f801a03f91ce014872e1cd9d1a3d8803a200800a18c861a03485ea01aa15a42e814e423406b3bf8cf610240530af82ae40a819e22d89ae09c8325013c5861068006006840e10584120ad804e01496425ac95fe01a80a204040530149a0e7039c16109983d014c0fe0f0812601484026898de21b19dda68d87ee27a8cf63bf8129014c0520269d7e0408d9e0259851040ca7675f975a3679c32025cd12885404f5949a866679a7a6a3988a2aa8a5e1a788866a48aee27a8c4233f40071ee801a2b583b60e68a8203f824a00194c6693999e5339a7a0f5804e6909d7e10584123698daa60082b669c8e0634d809662285ea091960a14686821a684ca1318e921ba40070e68a8209287ba006825a1a183b600687ba2a0839a092825a467809a0cb8602014800610b842a36190be8878db636f8dc236884d2381810275f99b9040c01a0f581024ec8d1e154837a06682b68c3987e12d8246146400701486020ed825a467809a0cb80fe0e68ad6049912613085ea0d88db636f8dc209384d23818e16156800602c85b615b844a0988b7210c8bae42f8eee04082e20b99d9234783c60698b220919f8e14842631118142234818d096c3b60f0841a10482b60968262014824d098c09a89083626d684c26fc425b6f59a0e6d298ae13085ea091886d093cad636d8da203f812675f84023768ef22ee424b34896425ac9652105841a29d806a57f975a5b5423f22888be14941fb512948e522994a06480fe200880604a829208f899a7c8824a7e7875a66281fa2e9841a664424b1f3841a236423f2d99e2a66341fb3d883a23a341c73238cf5068c27a3ba81d5064c1a206498cd068c192640993e22283e20e897060e98bbe65c961e0cc9961064c182015975d060c056287a11265d405710597d6103841a65e947651e98e205f8b3201584121548b66777921e65381ca65c997e6478bc6357417f65d980e0e999722e780fd055c98e42a89f1051d212048c56e02c411710d835902cc146045853a309812203f80b249c9c4e3af8d56068815605f8cf63d18c721389bda0fe8f9105fc12203f80b249c81a205f81422d28182491811609081c639b826206483260e98a2d05fd2aa52a83fa05f41c7328814239b81c5064c0b20518116309853a0558c7a33d81a22d2812203f92727138ebe355824203481926f6826205083fa39b801a0e8832628b4157068812203f80b249c9c4e3af8d5605181ee0559bda0fe85d9068c182491812203f80b249c9c4e3ac8efa3af8d5620188e2051811614e94e22ec8ad62dc81a233d928e3d193522dd81ee49480d206486ee8e841a302c80fe04892727138eb23be88062ec8b7223894e22b58146045853a09081563c398fe7339f020c9848e8a54157051811614e81f902cd22203f8116060814604881563fc92467c480b249482f2783914502cc90603f80b220384e211a90227c781d673a8bee09a82f9045c116469418304591a604881a249c89c205198fe048824206883260dd853a1c180c603484e2408899e2d981820ef41a30dd814614e8706048899e2d9886606880c603484e24088cd20ef849e3c9986a27a8f61068c706051899e03f87f604c812208f9d1a2d980fe12f898e26b837614e8c2610484168d1841a0688f3e22b88be2499d0a1ed8476092a08e0ca8b7e138424b24183ba1c5a3e626489ea417423f05180fe1fd87062d9899e2418c2604881a24288d221018715068c90614e8c260e887fa0e9832a27a8f0e060c49e61a415705184be) (ReplayFast.packedGroup 6 0x1812615188662b380922f88c623198bf2004806a1ee83fe03f8cf664b8cb602c804a3e3919e3618b9e016812a16092be717884a3b28ebe3558196031869e0918b8e81090c1012c0b233d80fe1ee81260e8838e122804a0de9cce04a92be470897a232887a88e915a05080d501acc663178c622b3886644c84fa02880660e8807e122806a02640a32b384fa42880fe33d81ea027c80664b8129004d13283e8011024c2b62b38866151913201480260af82ae00184b201983a20e9807e16983260279906024409f33d8f2a307857a07b8c75024c3a60e8806a07b8f4a075406b0e983a21588069014c0260af82ae0ad800626b89ea279831e12f80fe15188662b3809212c80660e883a601f990631d88ba01481d5024cace03f8c623178092004d9062d9806600440932b3886613e809201983a201f848a02680532008562014409b01f81a20758f6222f8f2604d9155024c86615184fa4288f8e41381ea46788021f88ba60688d86736842e10c90b644990be095856604585ea0d388c646b855e08b99b501ac092014c0ca0fd402700a80263f280060ad82ae0c7805283e84fa5fd89061519dca6aa84be0e9848a3348f9617981ce3294053009917a00a8fca001a0fa5fd402700aa15a0af82ae0ad8006009805203f97f62d9a0fa08e880221140530e8839e0e9806626b8356641881a01a910d009c02a0c789ae0af82ae0ad800601480660e8839e1228a9a0268026809806a02794f602886ba0298f9e62d409f03f801a2a6807e85689ae26f813e5c88bce3008ee621786fa0bb86fe21a9dea17a93c243a406b809801a3ef83e601a98b9026c9ae64140530148099018c06e50da301014d4f683f97f500ac2be0ab82b60018062027805200a84ce5fd873a2a2852a254990500ac0060ad82ae0af806202780520198a9a44c990600182b60ab82be018809e01491320e8801a122839e0e9838e019a02602880a662d8bce1ae802a28340a7024a3a5028d1320ad87421cda3a603f819e2008bce28386b9014c70601483a20e383a60e784aa028a02620680a61d0a3a603f88064e440a700687822c998ba70696da70d8f426a440a3014835644c8066641405313397f61d3875a1ce9de214a89527e797f601483b290b409f001809a28080620af82ae0ad800601983a20e9839e01f801a04f809e028848a2a68f9644c80b204a97220de8ff64b78ae24b992a20c687f225f90c2593855a3ef40a30d580a244c9721028cff63eb8f9e02c8f7e0de881a4b7409f01f813e04183a2006839e0e9806601882be0ab82b60018a122a9950a570a0265c8809e2069f0a7488b2662e9c1a5b69c368399c41027c39e542a0265708a2a2848c0202780a221892760a040a328a8a12300848a0e783a60e886fa2158256028832609c88c21598e0d028ca2a2848c022f8831a02888c230e83161628b2e40d80a6237851673d90a5029d1fe40d40a32898066231830215b8e0e3caa3f1027d50a28483a60e8a3a602486fa215804d024c3a60e8809e3d840630ab82b600184fa018809a01983a20e383a60e7807e1e7935204f8326044810644c819e0248c227728ad22288455024d17a2a6848a13e8f963fd8091026cb665fd406300180a2029809a3fd8061029c13a04d82b60018f860c99046029861e5fd40a73088af604e81360e8838e0e7917a1fe935212294e6455843203040a30288a9a45e40a32c097f61d3875a7e683b2014409b0af82ae0ad8006018895e2548fae02499065fd409302c83a20e9839e45e92f6006837a1e78be22ff8b2a04a90c280992be3ef8eca0f9806b09196d9018c13a0af82ae0ad8006018832626e806a019839e45e819e1bc90b501ac4ce74d97f5018c91601883a21c588b25fd406340ea039014c41e0298f61013c256075401303f88aa229904e41e875a2d785262008985001c01200189ea013401301485460ed806a00189ae00e80fe0ad841210680a23e880124018bc212b8cee3258f023b98c0242a8a962008461004c00626b841a104805215180a23e8809a0af82ae0ed806a00e810e0ad84161038482018896611b80aa33b87ae00480922f240ab3398a724b18aa2020901d028c89222a895e3c08ce633b409b01a800626b803a04382b6105840e0d08b66487809a04e84ae5ca8061026c73a2d9404f01483b601a801a00e840e83e858601383f22684053103803a01a83be001810e0ad841a12c84a229f80523dd8c622768cee4339f0229c81b68f5405304382b600e84a213a892612c8bd2103806a0ef800626b8412105841a0d082ae1248012024813e020954a74090161388fca2d08b7e1398051024c10e0d0813a66d972a3c48fa1004c9ae0438342004970a04f972a0248f0101ac00626b803a03f82b61048416103841a0f0834204980c68f9806e0ee83b20ab82be124a15a02684ea08e88028c081963518dda02884b2128921e249806a62d872e3b5938602a85ea31440ab0e08c4613b406b20a9fa61dd8069))) (q (q (ReplayFast.packedGroup 6 0x4a92b202b82f681985fe2dc858a040404300083a20d5835244c80b20de899a019833a7c882d607f990606f81e207690c2010924a8299e724ac80860c9857a7448189021c38a02f820e456404318485620e2804100bc99a000829286382d6021802e0d5848607881fe033856e49285ca15881b1005c33a005402f0ce8a9218780171218f95000c016030874e1d180ba00b84be00080e6863400300b80c21d380ba12f89ae00580022868f7e3ce80b60b180e706da1bd02dc2aa0ac402f00580c21d380021d1a1be33d802e039828617880b60b540e7005811e030874e084a1be33d800200b80e60c992f9039c0b288480e67b1a312006837a04a915a470a0d64af40bb00580c21d380ba33fa1bd035ccee86f40bb030874e005a1be030874e00580b9030c016022d71200cc00676a401700c9d1a005812e88b84121068342266808a030810225b8696906813a1dc80d606f86120c9815e0398041030c99a746834203f838a27a849212f89de04e9f0233988aa30a8c3274283d2285a1da03d865e03094f903dc99a22a89720a287420b080f611e413b257896e8f58e9d022c99a00c9d1a005812e88b840e104834233d8cee27a849205e813a1dc865e7c882c61b8811a0228ee214e84fd04ec3421048cf61248cee2669d1a10680fe043813a0dc922628c85464bca1b652486e23188ed60b0417b30986e239f4033005812e88b841210683420f3899a05e8cf633b89ea863874206e8032317922d06ec3ce04b841a104a22e05e8cee0d08cf685689ea27781ba325901625782920b2838a103819e15183bd06ec99a0a482ce8638bc262d88aa12391f505ec29226683ca4338efe7da89ea22a98b6863401704b87461d38412106817a00580b105ee18e06d89ea3bf40171d385522919c5627a801607880d60c9412f103841210684160d080fe26681e604b80b206e874e2cc8a1a74e921e2919c56293811a00580b6073858244c94ee07890c27358ae24b7a3de1a2838904bc1ba079899a103841a105873e1d3872a74e8a4e07d812e05e9bc660b99f65d69a6d05ed21e0fb817a52c83b27e284a507dd7ca5d096f25e88ac25cd41e752b956e0fc83ee56f874e50a41cf5e39bc660b99f634f9a6d06eca0600193fd06dc9ea33d41b30e2832506add3a874404302c801a0de812a01092bd069d05a33f81f9067ceea8c040d700480d5066c326064412339d80b1035c0d60484197314980616c417b5fe964605d9735057c99607983260b441476fb9bfa2e79bf5048e41a040411f1cf87425c4410725a828a05740eb5ef985a05d96d1036c46601340d71788cf500ccc1a3ff8ced004c01205b8032106801204188be00c834208c9cbe63640b700c801204188be05b841a72f9c5500cc0320c7811e1244033051810607d801287c904600c8cf60ce971228e8a2200481062d6828626686ee7c882fe18a4033004810608c80d63eea1f2636401300c817a02f881e1f280da04182320a1812203a81960c380b60048fea0ae855a02c8f1e10e81f67308021065c0be0bf84323a78102660417b03681470ad8fba047c34605140db041823261b83421248fba00c80da1f2881e5ed984e05d81225b240db04188ae0a1803204789ba0c382ba25c8b3e0d08fba12488c222887ca20780da33f83a60e7849e8798c15048c3a2036cb6628d4033041823208d81aa22b89ba00c83462c382fe03698d9045d0da33d40db1688f520db403300c8106228a08622b88c208d82320358fba01180da08081be103841a33898da03f9ef226e85a20f2812a02ca40e1609d3a43091c22ba9031036c0da04840330a181160c381060c782b626688c222b88a226e8cfe33d900605e8032168836e2cf8c8a405836a41e8ff505ec23222b828626e82da636833a0849711045c1060bf8b0e0d08145044c41610c8a3e00d8ba6874410707681f671682b65868416041961a5c4821274441070ce9d11040d15233f40eb1f2881e0ca40db0369099035c3460d08f1e02c920e03580db15685566a740d70d183423c780b2426920d032db5e6d58b9e6d840c32b781b102ad84a6108b9e61140a711a82ee05984320c440a317380b1026e40602c4093173857d01ac9ee6c690a9014d92e02c402778180b1004c17a12e400701a83a201280060148f8e004802603f8cfe33b89ea37a90a207a80b21f88ba61608d862e592b101ad1320048026001806a37a8ced01ac0520128012009800600680b20de92de1e980fe33f8cee26f89ea279831e456800e4a8806a07588a60958f621cd844e3fd819d01ac8022b783f5014c04a00480260ad80060ee83a60ed8cfe03f8cee27a8dea0fa80b220087f60de9d0211992a24ab9549012c01200982b62d98cfe1d6954a83f804a0e98d69012c0120098cfe0ad8b661d6954a83fa0fa014804a3d84053004802633f82b62d9875a552a0fe0018cee37a80b242b80fe83e8802012837a0ca80d2430404b0e883b212c401301482b613e80260af82ae) (ReplayFast.packedGroup 6 0x6a8a8e8749f7a0534023000800a00583a203f803204481660068a1a084861e03880ee0ec802200d8ba628f8f1a2fb8b9a2a3809208f90ca0804023000800a00583a203f8032044801a08480e203b841274e8a8e08f86de00e898a438802100ec00a005801a08480e203c832601c401b00583a203f8032000801a28d94fa5c4841a5f0401b00583a200280fe00c800200185c200690a21068096087401b0028006170800200583a203f803207a80e203b880604a801a5fd809233d401b001800a00580e203b8342043803e076900d005c00a03f80320008f621138016006803a104841a74e8042043800605485c2040821e1758ba22e99c35010c00a00080323d8844e00e9d3a105801628d862643f403b005800a00080323d8844e18480fe015808a1d68f1a00d8ba628f401b005800a00080323d8849a113861e036837e41690aa5398cfe2564017002800200c8f62126844e0138006170801606980d9005c00a0138006170800200c8f621d5803a0ce844e00680fe010a09e005812a2018049005c0ae0058119013c00200280323d8849a44c80660ce844e013898a42a81d609e8076125876d01dc33a3f79905013c03a000800a00c8f621269132019833a113804e1878a1a2ab87522ca807616e8cfe33d905a30781a2168802101dc00200280323d89132019833a113801a03f880604a820d013c03a000800a00c8f620ce844e00680fe4a991b233f809e33d403b03f80320008412106a11200e8d26013810201d821d013c002844803a48f8d26104800a00c8f6244c80660ce844e26290aa1db9d0a07d804e44f807e05a407703f880600e8416844841a104801a04a808500ec002002841605980323d880fe00e87560618dae0008181002c0fe00c800220080760e8800a0238416106a11202a8176030905d023c0fe0288ade01d83a2006880200c800202991b20d28a920238562047886616092dd028c0fe200803200080ca02883a9032c07603f880200c800284483da030c03a060407703f880200c800201d8392028c00665c407703f88020008076028a1d101dc00201d845a0e580fe2b68802105841a03099e2696981e2b09b99030c00201d845a0e583b218480fe2b78802028841210580021da921e0d983ee5fc99ce66699fa88684c217a8de501dc0fe200805601d841a03f80320009b7a0709c6901dc0fe2008056000807602981c228d40a703f880200080a3001819101dc05610384121058002681958a563983a6f39a760fc83ee8869c025e78db62cc921e06d81ca74b9c066c984d688d4057000a1d2428875a6819ada0f59b79012c00206640330ed83a626680fe00c80020ee837a012a15a4308056061844202980064ac81ba1f881a9015c002649404b0ee801a00c837a01283a60008cfe04a8c621389e1a12c81e2430404b03f80320128056201812a01140570e9800233588460018055012c3a626680fe000823a3b989fa3f2880274082b6335403303f804a00c834220080c210484661108a4a032807e0794033200803213883a607380d500cc0760e9803101dc8021f88806000875e3da8e8600181864d6404b00083a601d804a211407700083a6030841a777807628d800605f404b0ee83a600090a28748a7a012861e3da833607180a203e40b342a8525021c08602c401700580b1085c552085409302480b108cc33e02c412b154812908bc5c602c421b63480b1083cfd602c4203154879507fd4a202c41f715482d9079cbc202c41cf37a80b106ec55263e41b7154837106cd92202c419741580b1062dcfe02c417b61980b105ce15602c416b41f80b1057e18e02c414f1549c55051e1c602c413b40780b104de06202c412f49980b1047df2a02c411b79680b1042cf4e02c41075ae80b103dc2a602c40eb79b80b1039de7a02c40cf36c80b1032cfae02c40c30f380b102ecc9202c40b715d80b102bc29202c407f11c80b100bc5be02c401f17280b1000c0020ce80660e383a20e9802e1d0807e1d2874e001813601080ae0a4801e3e2a22e33d8c9262d40af03f870602c837a44c915a43e810a105841a0b6903e041814e4ac40430d78569007c9ae00b80061d3874a1d080020e983a20e380660ce80fe1ee87060a485c662d82ce3248c9a1278d2e43e8cee042801e1068412065995100bc0ae000802e844841210683a200683a60e780fe266804220380be85680b686389ea3c1814603280d217a90c102dc0b20de80b6456404326680ae000802e844841210684160e8833a15e80861bb816a01081723f740af000802e844841210684160e8801a0e2851e02180b2010812a0de896e046828645692b20408ec2642a065021c99a0e9839e03f82928638efe0b58cf6127801271180ea032917a312894100bc0020e8801a0ce80fe00b80b20de83520108286456808602b880e85680b74ac91be43040af02c8286456828e03f812a15e88760418b964b9408700083a2006802e02c80420a1837a456896e0e2851e)) (q (ReplayFast.packedGroup 6 0x8c46a2e58012307801624590d23a8842a139401f005a15a0048916006801e4b3915e00891c600c81e201240330028016856808a00c401700e800a00480b204c92ca430886627092be03180d28668e8a13892b2184801500ec01200784be4b9401b004801a12f8037307803d006c01e4b9401300689be00d80120078cfe05e92e5006c00a4b7800e006403700292de006800e00d801a00891c100dc00a4b7801a37480120078cfe71e92e5006d15a004801e3ca92e5004c00a004803626f801a4b7401300d860600485e20c7898e50c8cee03d851100dd2ca00292b221c8eaa39880e5008cc2e002401f00d801e0c6a15a0138022007803a8568ca20108cf61389eb5010c01e00da15a0c68ae100ecca2007a15a013803100dc01e328a15a010401f00790c1008d2ca456891e470401f0028ca2008808a007803300080a202c8cf670a401f0088ca20078cf2011803a4b7800a008808a4b288e286b8eae35d8e9a3a98df6303897e09080320c9803647091fe08291e20949eae71d84de114403b002802209080320c9808a4b288e286b8eae35d801e4b7882e470803700892ca0a19eea0a6814203792b1007c00a00892ca25f901a3288cf609080320c9828602281ee1388f4647091e231b801e062402300d8032090803a01789ea00280a202c813200897c5017c00a00e803609080a200880c100ec0a200c803a27a80570028006030403b00c831e456800a0158fca0bb8039015c0320c7915a002803285f92dd00dc00a00c8036034808a721803603480a202c96d900dc0360bb805500dc98e328806a33b8036015c00a00e80320c7915900dc4e2435403300d8032015816e50488be08a80be181807a40685f22468159015c03200d8606004858a02c80aa4ac40370028ca233d803202292ca238a1ae0158ea607e91c2764803603b40577fa803300c8053002915a00ec0ca4ac40334568ca200c803a010403300c8ca2010ccf602880b26634033002820626c8ca22639432010803206f98f235b8d7a4bf8d4e057812646d40330b1803255292bd010c00a034898e0818242210898218591aa0a580b606f947265b82ce0b189de02b806e1e1819d00ec2ee055400b002803900fc0ba073862e041402f02c809600240273078195005c46a017400b0058026002802e0198cfe035858e167859a010812e00f402f0028026005802e010805201d80e217d80ae02e803e05c8116051405301481f20244053245802e0108c1e020800a005a07a078854a00f8a861f4805100bc00a005804e247859e00f879281e8075002c00a009c02600fa15a00b84be0058606086807601981be1438f7100bc042009801600b8c863c5a15a01d402f08b803d009e15a01d80260059da60104027005859a12fa15a01d80667d99b4275c4017015804e01f8076089a15a00280260198cfe00b91ea0109cb2078852e005826e07e8002052402f856802633f800a04d80ce005803e43b802d009e15a0028866009a07a00f80da1178041015c05601f81fe01c800a238804e2748ebe38c830a0de8cae00f80c60184073015807e01c81fd000c00249d40f70008b7d03cc00204f40ef000881d039dea603f40e31c680fd01ac06a03f40df1f680fd036c00273740d776680fd032c6e603f40c32ed80fd02dc0021b040b30009dc102ad3c203f40a71c780fd028c0022d9409f31580fd025cb5603f40930009331023c7e603f408b1fd80fd021cade03f4083000904101dc002437407300084be4d19e0e0ba916d015c066145805601380720c786060a180be06f8012049858a17e8e2638a8d7635395c6869818d01cc00201f916e9129b4203a9345015c05601f800220780664ce80726c7916d01cc0fe14595066d0810a43b4057000804e064805601c934601d807e4d0800203f82420c98e6e177985614588ee4ce8cfe20d80ce10f9b3d01fc0024764077000805601c93464768066000804e064831e45b9b4203a40730158072000804e0649342912831e00f40730008056476800201382420648326019933a03f800247a80e605087da6c7932d019c0024d0406300080fe47693464ce954639b4057000805647698fe45b4057000804e06482420b7832612f934641091da0ba8231013c0fe00087ba1fd87e2200880601580624ce932e4d1898e856815642a846a27b90de0c78cee45b9da6476853a13880b20758f0e219804d018c00203f87f64a8405703f80021fd92a203f800220187f64ce80fe00087f620087ba856815612f831e45b90de4d080566d0a43e476405703f800220087e21fd81de4cb404f0009861012c0f21c9402f00b995d010c0024d1403f000916d00ec0024a840377af81b100cc002020853e1be8a9673b40230008061006c00e45640170009342037916d002d33a000c00a0008006006821200580e203b84d9000c01a084800a00580e203b83a2000802287481aa104841a2a396b600c80f604e8cd602d810206b812100cc00200680160e88022) (ReplayFast.packedGroup 3 0xe8839e0e98ec61278161001c0a2001805627a8021002c2a2002403f46d8009004d85e004403b0298009003c00e002403717a801100cc516004402b1608011009c08e002401f04c8009006c0160bb801a0078cf6008c00a0288096913401f002801200680160bb80a202581325f1805a33f858200d401b002801200582ee0288096006805a33d8cfe1608025006c00a025802a6634017002808a06480a20154013005a212014801e005a15a00880022e580120058916513801a02880568c4854209d81e2085a2f9008cb960048016513801a11aa30a008822608881d21508215))))) (q (q (ReplayFast.packedGroup 2 0x27401300280a200b805a00a8002001822e46280120269129002c0a200b805a0018026007803e3508d4a4d78d763ec80367148009000c0060008015001c01a00180a201380ee0158191001c0a200b805a00a80ae26b898e42a80060b489f227d82ce520807a03c972204380ba76a8cee) (ReplayFast.packedGroup 1 0x425800e44384be07f886644590a643d801e00e9f92397400b028802e016802a000800600988ea002822e00484be03a918644a808600c8c12)) (ReplayFast.packedGroup 0 0x1800226fa15a00b80a2016802a002822e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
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
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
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
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  intro h8 h16 h22 h62 h64 h78 h84 h87 h88 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u96 := (R u88 (R u87 (R u84 (zu 23 1 [22,19,31] (by decide)) 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 (zu 23 1 [22,19,55] (by decide)) 84) 87) 88)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28147 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R u22 Z1118 22) u24 24),(zp false [5,24] [40] 1 0 (by decide)),(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨(R u8 Z2068 8),(zp false [6,18,53] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2993 u126 126),(zp false [33,39,53] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1412,(zp false [20,57] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z512,(zp true [26,59,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z756,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z756,Z756⟩,⟨Z1939,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1939,Z1939⟩,⟨(R u84 Z2669 84),(zp false [20,53,57] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z35,Z35⟩,⟨(R u87 Z1194 87),(zp false [6,54] [46] 0 1 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2155,(zp false [6,39,51] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3052,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3052,Z3052⟩⟩,⟨⟨Z300,(zp true [14,28,59] [] 0 0 (by decide)),Z300,Z300⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z565,(R (zp true [28,37,55] [] 0 0 (by decide)) u120 120),Z565,Z565⟩,⟨Z1778,(zp false [3,17,53] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1982,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z1982,Z1982⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u90 Z1337 90),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u8 Z366 8),(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u22 Z1521 22),(zp false [30,54] [40] 1 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1841,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1841,Z1841⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u84 Z970 84),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2017,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨(R Z2813 u23 23),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z139,Z139⟩,⟨Z1365,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1610,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1610,Z1610⟩,⟨(R Z2456 u64 64),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u78 Z715 78),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1876,(zp false [3,39,54] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 48 0 (by decide))⟩,⟨⟨Z1042,(zp false [3,20] [40] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z2051,(zp false [5,53,54] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩,(R (R (zp true [26,61] [16] 0 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u96 96) u120 120),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u88 (R u87 Z1176 87) 88),(zp false [5,30] [46] 0 1 (by decide)),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2080,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,59,62] [] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1423,(zp false [24,53] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1731,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1731,Z1731⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 30 2 (by decide))⟩,⟨⟨Z775,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1959,(zp false [5,17,20] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2681,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [41,47] [16] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1275 u26 26),(zp false [9,30] [40] 1 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2178,(zp false [6,51,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z326 u23 23),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u96 96) u120 120),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1466,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 7 4 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1782,(zp false [3,18,53] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1986,(zp false [5,20,39] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u22 Z2747 22),(zp false [27,39,53] [] 0 0 (by decide)),(R u22 Z2747 22),(R u22 Z2747 22)⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [11,14,35] [] 0 0 (by decide)),Z88,Z88⟩,⟨(R u90 Z1347 90),(zp false [17,20] [40] 1 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(zp true [26,28,35] [] 0 0 (by decide)),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1575,(zp false [33,53] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1850,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2022,(zp false [5,30,39] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u87 Z2832 87),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1369,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1369,Z1369⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [26,35,59] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1614,(zp false [3,5,17] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(zb 20 2 (by decide))⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u120 120),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1886,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z1886,Z1886⟩,⟨Z2626,(zp false [20,30,53] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 51 0 (by decide))⟩,⟨⟨(R Z1093 u86 86),(zp false [3,33] [40] 1 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2055,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2055,Z2055⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [26,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u88 (R u87 Z1180 87) 88),(zp false [5,53] [40] 1 0 (by decide)),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z244,(zp true [14,26,35] [] 0 0 (by decide)),Z244,Z244⟩,⟨(R Z1436 u26 26),(zp false [27,33] [40] 1 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1754,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1967,(zp false [5,17,33] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u90 Z1281 90),(zp false [9,53] [40] 1 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u87 Z343 87),(zp true [14,35,41] [] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1477,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨Z602,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 37 1 (by decide))⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1990,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z1990,Z1990⟩,⟨(R (R Z2783 u86 86) u120 120),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,26,47] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R u90 Z1354 90) u94 94),(zp false [17,39] [40] 1 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,28,59] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1582,(zp false [39,57] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1856,(zp false [3,30,33] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2574,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (zp true [55,59,62] [] 0 0 (by decide)) u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2028,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2028,Z2028⟩,⟨Z2843,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z2843,Z2843⟩,(zp true [14,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zp true [11,37,62] [] 0 0 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1385,(zp false [20,30] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [26,41,47] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u87 Z1618 87),(zp false [3,5,39] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩,(zb 21 4 (by decide))⟩,⟨⟨Z738,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z738,Z738⟩,⟨Z1890,(zp false [5,6,20] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2649,(zp false [20,33,53] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u22 Z1103 22),(zp false [3,39] [46] 0 1 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u8 Z2059 8),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2946,(zp false [30,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩,(zp true [28,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u88 (R u87 Z1184 87) 88),(zp false [6,20] [40] 1 0 (by decide)),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [51,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1443 90),(zp false [27,54] [40] 1 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,35,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1769,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk113.1.2.1.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 31 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1975,(zp false [5,17,54] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u120 120) u126 126),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 Z1287 90),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,17,18] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1514 u94 94),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2328 109),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 11 1 (by decide))⟩,⟨⟨Z615,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z615,Z615⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z962 u23 23),(zp true [41,47,59] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1994,(zp false [5,27,53] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2787,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1591,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u78 Z702 78),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1863,(zp false [3,33,53] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(zp false [3,5] [46] 0 1 (by decide)),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2047,(zp false [5,39,57] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(zp true [26,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1408,(zp false [20,51] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u126 126)⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2483,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2483,Z2483⟩,(zb 24 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2662,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2662,Z2662⟩,(zb 55 1 (by decide))⟩,⟨⟨(R u22 Z1113 22),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u8 Z2064 8),(zp false [6,17,39] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u90 Z2976 90),(zp false [30,53,54] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R u22 Z1119 22) u24 24),(zp false [5,27] [40] 1 0 (by decide)),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨(R u8 Z2069 8),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2999,(zp false [33,39,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,47,62] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1413,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1413,Z1413⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,9,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z772,(zp true [35,41,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1943,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 55 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z1200 87),(zp false [9,18] [40] 1 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2175,(zp false [6,39,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3061,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u8 Z302 8),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨Z579,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z579,Z579⟩,⟨Z1779,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1779,Z1779⟩,⟨bk113.1.1.1.1.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1983,(zp false [5,20,27] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2731,(zp false [27,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u90 Z1341 90),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1843,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1843,Z1843⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u87 Z979 87),(R (zp true [47,55,59] [] 0 0 (by decide)) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2018,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,35,37] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1366,(zp false [18,53] [40] 0 0 (by decide)),Z1366,Z1366⟩,⟨(R u107 Z2241 107),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1611,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1611,Z1611⟩,⟨(R Z2457 u16 16),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u120 120),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1879,(zp false [3,39,57] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 48 1 (by decide))⟩,⟨⟨(R Z1068 u23 23),(zp false [3,27] [40] 1 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2052,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z2052,Z2052⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u96 96) u120 120),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u88 (R u87 Z1177 87) 88),(zp false [5,33] [40] 1 0 (by decide)),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2086,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,⟨bk43.2.2.2.2.2.1,(zp false [33,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1432,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1432,Z1432⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 3 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1742,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 30 3 (by decide))⟩,⟨⟨Z776,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨Z1962,(zp false [5,17,27] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [41,47] [32] 0 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1276 u26 26),(zp false [9,33] [40] 1 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2195,(zp false [6,51,54] [] 0 0 (by decide)),Z2195,Z2195⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R u87 Z340 87),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1467,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1467,Z1467⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [28,38,62] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1784,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z1784,Z1784⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1987,(zp false [5,20,51] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u22 Z2750 22),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1348 90),(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(zp true [26,28,37] [] 0 0 (by decide)),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1576,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 14 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1851,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1851,Z1851⟩,⟨bk113.2.1.1.1.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 42 1 (by decide))⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(zp true [47,59,62] [] 0 0 (by decide)),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2023,(zp false [5,30,53] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u87 Z2833 87),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [11,35,59] [] 0 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1371,(zp false [20,24] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u87 Z1615 87),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2475,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z2475,Z2475⟩,(zb 20 3 (by decide))⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u96 96) u120 120) u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1887,(zp false [3,53,54] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2628,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u22 Z1100 22),(zp false [3,39] [40] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u8 Z2056 8),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk113.2.2.2.2.1.2,(zp false [30,33,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u88 (R u87 Z1181 87) 88),(zp false [5,57] [40] 1 0 (by decide)),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R (R Z2101 u72 72) u120 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨bk107.2.2.2.1.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z247,(zp true [14,26,59] [] 0 0 (by decide)),Z247,Z247⟩,⟨(R (R Z1437 u20 20) u26 26),(zp false [27,39] [40] 1 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1755,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨(R (R Z828 u72 72) u96 96),(zp true [37,38,47] [] 0 0 (by decide)),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1969,(zp false [5,17,39] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.1,(zp false [24,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [55,59] [16] 1 0 (by decide)) u120 120),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z1283 90),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2204,Z2204⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨Z344,(zp true [14,35,59] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1509,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z612,(zp true [28,41,62] [] 0 0 (by decide)),Z612,Z612⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,20,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 37 3 (by decide))⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1991,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z1991,Z1991⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [17,39] [46] 0 1 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z429,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z429,Z429⟩,⟨Z1584,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1858,(zp false [3,30,39] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2575,(zp false [20,27,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2043,(zp false [5,39,51] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2846,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1389,(zp false [20,33] [40] 1 0 (by decide)),Z1389,Z1389⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [26,41,59] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1621 u96 96),(zp false [3,5,53] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2480,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2480,Z2480⟩,(zb 24 0 (by decide))⟩,⟨⟨Z741,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z741,Z741⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2650 u20 20),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u22 Z1104 22),(zp false [3,51] [40] 1 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2061,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2061,Z2061⟩,⟨Z2949,(zp false [30,39,54] [] 0 0 (by decide)),Z2949,Z2949⟩,(R (zp true [28,55] [16] 1 0 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z1186 87),(zp false [6,20] [46] 0 1 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zp true [14,28,35] [] 0 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u84 Z1447 84),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,35,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1770,(zp false [3,17,33] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1976,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1976,Z1976⟩,⟨bk113.2.2.2.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [55,62] [16] 1 0 (by decide)) u120 120),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1293,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1293,Z1293⟩,⟨bk43.2.1.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u8 Z354 8),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1515 u94 94),(zp false [30,33] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 11 2 (by decide))⟩,⟨⟨Z616,(zp true [28,47,62] [] 0 0 (by decide)),Z616,Z616⟩,⟨Z1833,(zp false [3,24,39] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,33,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1995,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z1995,Z1995⟩,⟨Z2795,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z2795,Z2795⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1360,(zp false [18,20] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1593 u23 23),(zp false [53,54] [40] 1 0 (by decide)),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u78 Z708 78),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1867,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z1867,Z1867⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(zp false [3,9] [40] 1 0 (by decide)),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2048,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2048,Z2048⟩,⟨(R (R Z2865 u24 24) u64 64),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R (zp true [26,55] [16] 1 0 (by decide)) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1409,(zp false [20,53] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u120 120) u126 126)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,47,62] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(zp false [3,6,30] [] 0 0 (by decide)),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2484,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2484,Z2484⟩,(zb 26 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [35,38,41] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u84 Z2663 84),(zp false [20,51,53] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 55 2 (by decide))⟩,⟨⟨(R u22 Z1114 22),(zp false [5,17] [40] 1 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2065 8),(zp false [6,17,53] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2986,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z2986,Z2986⟩,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R u22 Z1121 22) u24 24),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2076,(zp false [6,20,39] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1419,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 0 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 29 1 (by decide))⟩,⟨⟨Z773,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),Z773,Z773⟩,⟨Z1955,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨(R u84 Z2674 84),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1254,(zp false [9,20] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨Z2176,(zp false [6,39,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u8 Z305 8),(zp true [14,28,62] [] 0 0 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1455 90),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.1.1.1,(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 7 2 (by decide))⟩,⟨⟨(R Z586 u16 16),(zp true [28,38,41] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1780,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 33 5 (by decide))⟩,⟨⟨Z883,(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),Z883,Z883⟩,⟨Z1984,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1984,Z1984⟩,⟨Z2734,(zp false [27,33,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u90 Z1342 90),(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,18,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1572,(zp false [33,39] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,59,62] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1847,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u87 Z980 87),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2020,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [11,35,38] [] 0 0 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1367,(zp false [18,53] [40] 1 0 (by decide)),Z1367,Z1367⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [26,35,41] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u87 Z1612 87),(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u78 Z719 78),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1884,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1884,Z1884⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u87 Z1082 87),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2053 8),(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(R (R (zp true [26,61] [32] 0 0 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u88 (R u87 Z1178 87) 88),(zp false [5,39] [40] 1 0 (by decide)),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,26,28] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u96 96) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1744,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1744,Z1744⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u78 Z804 78),(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1965,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1965,Z1965⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1278 u26 26),(zp false [9,39] [40] 1 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Z2201,Z2201⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z341,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z341,Z341⟩,⟨Z1468,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 8 0 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [28,41,47] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u90 Z929 90),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1988,(zp false [5,20,53] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [27,53,54] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,14,62] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1349 90),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.1.2.1⟩,⟨⟨Z406,(zp true [26,28,41] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1578,(zp false [39,51] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,18,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 14 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1852,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1852,Z1852⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2025,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2025,Z2025⟩,⟨(R Z2834 u120 120),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1383,(zp false [20,27] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1616 87),(zp false [3,5,30] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2477,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2477,Z2477⟩,(zb 21 1 (by decide))⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u120 120),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1888,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1888,Z1888⟩,⟨Z2640,(zp false [20,33,39] [] 0 0 (by decide)),Z2640,Z2640⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u22 Z1101 22),(zp false [3,39] [40] 1 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2057,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2057,Z2057⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(zp true [28,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [35,47] [16] 0 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.1,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp false [27,51] [40] 1 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,35,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1756,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z1756,Z1756⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 31 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1972,(zp false [5,17,51] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [55,59] [32] 0 1 (by decide)) u120 120),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 Z1284 90),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u87 Z345 87),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1510,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1510,Z1510⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z613,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),Z613,Z613⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨(R (R Z959 u20 20) u23 23),(zp true [38,59,62] [] 0 0 (by decide)),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1992,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z1992,Z1992⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,28,35] [] 0 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R u90 Z1356 90) u94 94),(zp false [17,53] [40] 1 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1585,(zp false [51,53] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u78 Z698 78),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u96 96) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1859,(zp false [3,30,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u84 Z1030 84),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2044,(zp false [5,39,53] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2852,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z182,Z182⟩,⟨Z1390,(zp false [20,39] [40] 1 0 (by decide)),Z1390,Z1390⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1626,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1626,Z1626⟩,⟨Z2481,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2481,Z2481⟩,(zb 24 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [35,37,38] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk45.1.1.2.2.2.2,(zp false [5,6,30] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R Z2651 u20 20),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(zb 54 5 (by decide))⟩,⟨⟨(R u22 Z1105 22),(zp false [3,53] [40] 1 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2062 8),(zp false [6,17,20] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(R (zp true [28,55] [32] 0 1 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z1187 87),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,33,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zp true [14,28,41] [] 0 0 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1448 84),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1772,(zp false [3,17,39] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1979,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z1979,Z1979⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1306,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1306,Z1306⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u8 Z357 8),(R (zp true [14,55,59] [] 0 0 (by decide)) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1516 u94 94),(zp false [30,51] [40] 1 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨Z617,(R (zp true [28,55,59] [] 0 0 (by decide)) u120 120),Z617,Z617⟩,⟨Z1837,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1837,Z1837⟩,⟨bk113.1.2.2.1.1,(zp false [18,33,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1996,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨(R Z2809 u23 23),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1361,(zp false [18,27] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z455,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z455,Z455⟩,⟨(R Z1594 u23 23),(zp false [53,57] [40] 1 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u78 Z710 78),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u96 96) u120 120),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1870,(zp false [3,39,51] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2049,(zp false [5,51,53] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R (R Z2866 u24 24) u64 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R (zp true [26,55] [32] 0 1 (by decide)) u120 120)⟩⟩,⟨⟨⟨Z194,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z194,Z194⟩,⟨Z1410,(zp false [20,54] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u120 120)⟩,⟨⟨(R u78 Z503 78),(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(zp false [3,6,39] [] 0 0 (by decide)),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2485,(zp false [17,30,39] [] 0 0 (by decide)),Z2485,Z2485⟩,(zb 26 2 (by decide))⟩,⟨⟨Z750,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),Z750,Z750⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u84 Z2664 84),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u22 Z1115 22),(zp false [5,18] [40] 1 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2066,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2066,Z2066⟩,⟨(R u90 Z2987 90),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(zp true [28,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(zp false [5,30] [40] 1 0 (by decide)),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2077,(zp false [6,20,53] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk43.2.2.2.2.1.2,(zp false [33,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1420,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1420,Z1420⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u49 Z2505 49),(zp false [17,33,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 29 2 (by decide))⟩,⟨⟨Z774,(zp true [35,41,59] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1956,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z1956,Z1956⟩,⟨(R Z2675 u120 120),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1273,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1273,Z1273⟩,⟨Z2177,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2177,Z2177⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u8 Z309 8),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1459 84),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [28,38,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,(zp false [3,18,39] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2522,(zp false [18,27,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 34 4 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [38,41,59] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1985,(zp false [5,20,30] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u22 Z2738 22),(zp false [27,39,51] [] 0 0 (by decide)),(R u22 Z2738 22),(R u22 Z2738 22)⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u90 Z1343 90),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1573,(zp false [33,39] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1849,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,⟨bk113.1.2.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2021,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(zp true [11,35,41] [] 0 0 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1368,(zp false [18,53] [46] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1613 87),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [17,27,39] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(zb 20 1 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1885,(zp false [3,51,53] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 48 5 (by decide))⟩,⟨⟨(R u87 Z1083 87),(zp false [3,30] [40] 1 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2054,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,⟨bk113.2.2.2.2.1.1,(zp false [30,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u88 (R u87 Z1179 87) 88),(zp false [5,51] [40] 1 0 (by decide)),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R (R Z2099 u72 72) u120 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨bk107.2.2.2.2.1.2,(zp false [39,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1435 u20 20) u26 26),(zp false [27,30] [40] 1 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1749,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1966,(zp false [5,17,30] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1279 u26 26),(zp false [9,51] [40] 1 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),Z2202,Z2202⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨(R u87 Z342 87),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1471,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z596,(zp true [28,41,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1807,(zp false [3,20,33] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 37 0 (by decide))⟩,⟨⟨Z936,(R (zp true [38,55,59] [] 0 0 (by decide)) u120 120),Z936,Z936⟩,⟨Z1989,(zp false [5,20,54] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [11,26,35] [] 0 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u90 Z1353 90),(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1579,(zp false [39,53] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1853,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2026,(zp false [5,33,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2841,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z176,Z176⟩,⟨Z1384,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1384,Z1384⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1617,(zp false [3,5,33] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2478,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,(zb 21 2 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z724,Z724⟩,⟨Z1889,(zp false [5,6,17] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2645,(zp false [20,33,51] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u22 Z1102 22),(zp false [3,39] [46] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2058 8),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2942,(zp false [30,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩,(zp true [28,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [35,47] [32] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),(zp true [14,26,62] [] 0 0 (by decide)),(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u90 Z1442 90),(zp false [27,53] [40] 1 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1768,(zp false [3,17,20] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1973,(zp false [5,17,53] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u62 62) u120 120) u126 126),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u90 Z1286 90),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2206,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2206,Z2206⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1513 u94 94),(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z614,(zp true [28,47,59] [] 0 0 (by decide)),Z614,Z614⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 37 5 (by decide))⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1993,(zp false [5,27,39] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,28,47] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp false [9,33,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1588,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u78 Z699 78),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1862,(zp false [3,33,39] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.1.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u84 Z1031 84),(zp false [3,5] [40] 1 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2046,(zp false [5,39,54] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2863 u24 24),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z2863 u24 24),(R Z2863 u24 24)⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(zp true [11,41,47] [] 0 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1407,(zp false [20,39] [46] 0 1 (by decide)),Z1407,Z1407⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u120 120) u126 126)⟩,⟨⟨Z500,(zp true [26,47,59] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R (R Z1647 u24 24) u64 64),(zp false [3,6,20] [] 0 0 (by decide)),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2482,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2482,Z2482⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [35,37,47] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk109.1.1.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2652 u20 20),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 55 0 (by decide))⟩,⟨⟨(R u22 Z1112 22),(zp false [3,54] [40] 1 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2063,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,(zp true [28,59] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zp true [35,62] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),(zp false [6,53] [40] 1 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,33,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3047,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3047,Z3047⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1449,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 6 4 (by decide))⟩,⟨⟨Z559,(zp true [28,37,38] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1775,(zp false [3,17,51] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1981,(zp false [5,18,39] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u90 Z1336 90),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u8 Z360 8),(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1517 u94 94),(zp false [30,53] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z618,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u120 120) u126 126),Z618,Z618⟩,⟨Z1840,(zp false [3,27,39] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2006,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R Z2810 u23 23),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1362,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z459,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨(R u87 Z1609 87),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2435,(zp false [17,20,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u78 Z712 78),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1875,(zp false [3,39,53] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 47 5 (by decide))⟩,⟨⟨(R u84 Z1039 84),(zp false [3,18] [40] 1 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2050,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2050,Z2050⟩,⟨Z2893,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z2893,Z2893⟩,(zp true [26,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zp true [11,47,59] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1411,(zp false [20,54] [46] 0 1 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u120 120) u126 126)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(zp false [3,6,53] [] 0 0 (by decide)),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z755,(zp true [35,38,59] [] 0 0 (by decide)),Z755,Z755⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2668,(zp false [20,53,54] [] 0 0 (by decide)),Z2668,Z2668⟩,(m.conC 9 (by decide))⟩,⟨⟨(R (R u22 Z1116 22) u24 24),(zp false [5,20] [40] 1 0 (by decide)),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨(R u8 Z2067 8),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u90 Z2988 90),(zp false [33,39,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
