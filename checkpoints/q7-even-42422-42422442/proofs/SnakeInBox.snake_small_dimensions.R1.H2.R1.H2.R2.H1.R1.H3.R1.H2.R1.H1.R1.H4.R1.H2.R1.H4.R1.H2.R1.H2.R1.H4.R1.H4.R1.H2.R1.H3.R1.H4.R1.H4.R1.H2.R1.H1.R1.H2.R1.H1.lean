import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s19039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (node (lf 105015240155307) (lf 1004399484933111844) (lf 105015240155307) (lf 105015240155307)) (lf 8781650092016033906830) (lf 113643749955258445950943320)) (node (node (lf 2885804043) (lf 1117009263874179096) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675520786580) (lf 8560226073697495678984) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 16711885013) (lf 3318163)) (node (node (lf 31337759301653) (lf 13422362664) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 8707691956389057855526) (lf 16980123837) (lf 16980123837)) (lf 8929278100447367282850) (lf 3490125)) (node (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 8781587031169715273788) (lf 13490512007) (lf 13490512007)) (lf 16846250155) (lf 10939072536))) (node (node (node (lf 1335435) (lf 105557411561496) (lf 1335435) (lf 1335435)) (node (lf 131404458746023) (lf 1153037515701092412) (lf 131404458746023) (lf 131404458746023)) (lf 123159329751244) (lf 8389615675)) (node (node (lf 81605370723245044522893318) (lf 1116987276192055326) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076626847213796245654) (lf 6936804512115580141582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728667) (lf 3522841)) (node (node (lf 12550627467) (lf 954863188104085558) (lf 12550627467) (lf 12550627467)) (node (lf 4228243487) (lf 7010609518202224869418) (lf 4228243487) (lf 4228243487)) (lf 16443613413) (lf 3440993)) (node (node (lf 31339370061833) (lf 9298167921729048674362) (lf 31339370061833) (lf 31339370061833)) (lf 128106595147913) (lf 1135037413930598572) (lf 1116999920575774750))) (node (node (node (lf 1613957) (lf 819750793317302296) (lf 1613957) (lf 1613957)) (node (lf 105564995961004) (lf 6936723444023752441864) (lf 105564995961004) (lf 105564995961004)) (lf 9003002018649834406084) (lf 139104664527069)) (node (node (lf 663567) (lf 102265185058846) (lf 663567) (lf 663567)) (node (lf 16711688377) (lf 8707709960891962720276) (lf 16711688377) (lf 16711688377)) (lf 16980353229) (lf 3195179)) (node (node (lf 794655) (lf 1117004869317623884) (lf 794655) (lf 794655)) (node (lf 70922862534705) (lf 8560136023695180660784) (lf 70922862534705) (lf 70922862534705)) (lf 15638257863) (lf 3162479)) (node (node (lf 8633913991695749628042) (lf 113263388508236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5302231115) (lf 111830139851395719213236274) (lf 136350985904248))) (node (node (node (lf 11208417415) (lf 1135009369000722456) (lf 11208417415) (lf 11208417415)) (node (lf 16443187379) (lf 7674674271766769500168) (lf 16443187379) (lf 16443187379)) (lf 2023623) (lf 8658034785)) (node (node (lf 1243039678052057092) (lf 9150593953745941037086) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 173727132655674) (lf 8707709969688055742500) (lf 173727132655674) (lf 173727132655674)) (lf 942187) (lf 3178813)) (node (node (lf 1315106069256880132) (lf 109962840309806) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 8560226100085774745656) (lf 1613893) (lf 1613893)) (lf 128108541542600) (lf 3539321)) (node (node (lf 61026184060971) (lf 136353669906516) (lf 61026184060971) (lf 61026184060971)) (lf 15906480325) (lf 16712114389) (lf 1135017068199903304)))) (node (node (node (node (lf 155659) (lf 94568603435032) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 1004399485067329574) (lf 97318524477583) (lf 97318524477583)) (lf 5436465225) (lf 136905775554793)) (node (node (lf 1663115) (lf 1135030259721961496) (lf 1663115) (lf 1663115)) (node (lf 34638441930791) (lf 9445669789237164769288) (lf 34638441930791) (lf 34638441930791)) (lf 761931) (lf 3178761)) (node (node (lf 3825410057) (lf 13825065000) (lf 3825410057) (lf 3825410057)) (node (lf 4362592315) (lf 7674692302657953431590) (lf 4362592315) (lf 4362592315)) (lf 7047258181) (lf 3391829)) (node (node (lf 31339370061863) (lf 113261912113206) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 8781695117560772362300) (lf 57729259987013) (lf 57729259987013)) (lf 68726792429645) (lf 107215269134360))) (node (node (node (lf 1089541) (lf 136347495235608) (lf 1089541) (lf 1089541)) (node (lf 8781442908838841073806) (lf 7674485120582419595272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 942163) (lf 16980598971)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 7674692289463813898254) (lf 66524816023607) (lf 66524816023607)) (lf 9224371956932425629850) (lf 3195173)) (node (node (lf 1302559) (lf 1135007173199233078) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 8781496949281563050026) (lf 106115691372719) (lf 106115691372719)) (lf 16443547813) (lf 3228003)) (node (node (lf 89464347826477860678582280) (lf 113262583201856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 119310502109321) (lf 7449960527) (lf 1335336))) (node (node (node (lf 1105927) (lf 1116988373152940056) (lf 1105927) (lf 1105927)) (node (lf 12886352044) (lf 9002758780282980319240) (lf 12886352044) (lf 12886352044)) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (node (lf 5436219401) (lf 8265006123018195828766) (lf 5436219401) (lf 5436219401)) (node (lf 33539064487979) (lf 8560036937906308562980) (lf 33539064487979) (lf 33539064487979)) (lf 1827023) (lf 3178801)) (node (node (lf 794689) (lf 14228488276) (lf 794689) (lf 794689)) (node (lf 141300197744817) (lf 9445579739234849751088) (lf 141300197744817) (lf 141300197744817)) (lf 16577781927) (lf 3482023)) (node (node (lf 11611234469) (lf 9298167931624653324364) (lf 11611234469) (lf 11611234469)) (lf 13893197963) (lf 2007157) (lf 13087653934))) (node (node (node (lf 2751668233) (lf 1116998268757737496) (lf 2751668233) (lf 2751668233)) (node (lf 16443138197) (lf 9445561702846107680776) (lf 16443138197) (lf 16443138197)) (lf 1777753) (lf 70926889590849)) (node (node (lf 1220741) (lf 9298275992726942973982) (lf 1220741) (lf 1220741)) (node (lf 106115557187757) (lf 8781695104366632828964) (lf 106115557187757) (lf 106115557187757)) (lf 1990885) (lf 3350935)) (node (node (lf 30239724216359) (lf 9150503890549486485550) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8560145037491505184828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925227) (lf 3416479)) (node (node (lf 61026184060943) (lf 138553498501216) (lf 61026184060943) (lf 61026184060943)) (lf 61028331806735) (lf 991351) (lf 13826023502)))) (node (node (node (node (lf 1204357) (lf 900806791724777496) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 950362887279837232) (lf 131403519221903) (lf 131403519221903)) (lf 6510223437) (lf 136904835801273)) (node (node (lf 1417355) (lf 900806791724859422) (lf 1417355) (lf 1417355)) (node (lf 93696104730989123407757334) (lf 6936714440123032567822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12765696388744587329562) (lf 3178773)) (node (node (lf 1302683) (lf 15033172008) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 9002857875967457067046) (lf 34638576148527) (lf 34638576148527)) (lf 7315693605) (lf 3359063)) (node (node (lf 57728185999399) (lf 9150593966940080570422) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 9445804925813288452156) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590604) (lf 1335320))) (node (node (node (lf 2483200005) (lf 109962706092056) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 6493992579054663139336) (lf 1450033) (lf 1450033)) (lf 1728659) (lf 2072701)) (node (node (lf 927828394254614662) (lf 8264961087021922041886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953443865) (lf 9445579720543152078862) (lf 35737953443865) (lf 35737953443865)) (lf 6241820749) (lf 3326245)) (node (node (lf 999886538786652302) (lf 1116994973712973882) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911309471) (lf 9445534703238575964208) (lf 105015911309471) (lf 105015911309471)) (lf 7047274567) (lf 3228009)) (node (node (lf 10994736874783047434250) (lf 138551351017536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 128107132035209) (lf 131407344877774) (lf 109962706837576))) (node (node (node (lf 4765048839) (lf 918834384642424856) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 6936768480020026228744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1777875) (lf 1720445434587955262)) (node (node (lf 1543675923) (lf 112160789856286) (lf 1543675923) (lf 1543675923)) (node (lf 138001528610987) (lf 8560081973902582349860) (lf 138001528610987) (lf 138001528610987)) (lf 12987084341976316444752) (lf 3227955)) (node (node (lf 417827) (lf 16644407416) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 9445669812326908952626) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 66527500509225) (lf 3228021)) (node (node (lf 130304007577765) (lf 116562057658446) (lf 130304007577765) (lf 130304007577765)) (lf 59929625468997) (lf 13724936101522781798484) (lf 12215148598))) (node (node (node (lf 79791760605869319544422404) (lf 1008918473160097816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443187365) (lf 8560136001704948105224) (lf 16443187365) (lf 16443187365)) (lf 5973385241) (lf 141303956119745)) (node (node (lf 2080579607) (lf 900815587817930792) (lf 2080579607) (lf 2080579607)) (node (lf 1548475) (lf 6936768496512700645414) (lf 1548475) (lf 1548475)) (lf 1990887) (lf 3227973)) (node (node (lf 88859811120682653817520134) (lf 123156980039726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9445588753031174275132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7181262891) (lf 3383707)) (node (node (lf 34637770743823) (lf 1004399483054063624) (lf 34637770743823) (lf 34637770743823)) (lf 12322920481182758518798) (lf 16712130791) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 10603446296) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 1044951124644003900) (lf 105015105904783) (lf 105015105904783)) (lf 123709085573321) (lf 9445854497302006923448)) (node (node (lf 112161729888388) (lf 900814494077878302) (lf 112161729888388) (lf 112161729888388)) (node (lf 135802102669479) (lf 6936768483318561112078) (lf 135802102669479) (lf 135802102669479)) (lf 1810587) (lf 3326229)) (node (node (lf 10671579283) (lf 16912449576) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 6936768498711723900970) (lf 4228341791) (lf 4228341791)) (lf 15906709733) (lf 3391835)) (node (node (lf 57727649128485) (lf 105565599039546) (lf 57727649128485) (lf 57727649128485)) (lf 99135754527527676485861384) (lf 139104127590605) (lf 138551552344088))) (node (node (node (lf 11074084997) (lf 123156845821976) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 8781388844198808289288) (lf 4362477609) (lf 4362477609)) (lf 102762089264516544363790356) (lf 68727329366077)) (node (node (lf 122889) (lf 7379535385880762466334) (lf 122889) (lf 122889)) (node (lf 11511308769138242404392) (lf 7010609506107596963860) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 15101305037) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 13423181896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8707691961886615994416) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 3195245)) (node (node (lf 6862972516324592599178) (lf 9298086864632337252424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8560226109437932765320) (lf 131407076245678) (lf 123156846370912))) (node (node (node (lf 13355786375) (lf 918836583665713176) (lf 13355786375) (lf 13355786375)) (node (lf 133603213631667) (lf 7674647250169005228040) (lf 133603213631667) (lf 133603213631667)) (lf 1728711) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 116558836432926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 7010609514903689986084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1153045214564942040) (lf 3473719)) (node (node (lf 1466531) (lf 100067235512366) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8560136028093227171896) (lf 565315) (lf 565315)) (lf 13282196222757233557544) (lf 3408249)) (node (node (lf 8707709976289488486564) (lf 138552290541646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432139) (lf 139104933028069) (lf 1008913531800387648))) (node (node (node (lf 109960357789828) (lf 13825064984) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443023509) (lf 9445579717244617195528) (lf 16443023509) (lf 16443023509)) (lf 5973286937) (lf 3187075)) (node (node (lf 12282159251) (lf 1116992771199516712) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 6936777503711955402790) (lf 1581245) (lf 1581245)) (lf 1925315) (lf 3408201)) (node (node (lf 1035927981531652258) (lf 138550143057966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302198343) (lf 8781532987974186729532) (lf 5302198343) (lf 5302198343)) (lf 15906726059) (lf 3506559)) (node (node (lf 61027123585063) (lf 950373879711924232) (lf 61027123585063) (lf 61027123585063)) (lf 131405532684431) (lf 2039929) (lf 1135030264486920288))))) (node (node (node (node (node (lf 90117) (lf 1135043456478969976) (lf 90117) (lf 90117)) (node (lf 97318524510351) (lf 950362886474530852) (lf 97318524510351) (lf 97318524510351)) (lf 1712209) (lf 113643749955258445950812216)) (node (node (lf 1171595) (lf 1135023662652096536) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 8707800026287440527368) (lf 1499191) (lf 1499191)) (lf 15101272265) (lf 3326211)) (node (node (lf 1677893641) (lf 1008918473160097832) (lf 1677893641) (lf 1677893641)) (node (lf 1548461) (lf 9445561719338782097446) (lf 1548461) (lf 1548461)) (lf 1876069) (lf 3440975)) (node (node (lf 31338833174565) (lf 9150449851752004452406) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 9002947960054632546364) (lf 15503843527) (lf 15503843527)) (lf 15772246187) (lf 13086556184))) (node (node (node (lf 1597579) (lf 112155286634520) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 1153044112770859068) (lf 131403384938639) (lf 131403384938639)) (lf 123159329751240) (lf 1007675)) (node (node (lf 96217938911371) (lf 1135001674701570078) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 8781478919489890746382) (lf 1515577) (lf 1515577)) (lf 2056395) (lf 3440927)) (node (node (lf 1269909) (lf 1008906383632629814) (lf 1269909) (lf 1269909)) (node (lf 106115691405495) (lf 7674692304856976687146) (lf 106115691405495) (lf 106115691405495)) (lf 15906676933) (lf 3490145)) (node (node (lf 57728186064937) (lf 138550948364346) (lf 57728186064937) (lf 57728186064937)) (lf 128107132035269) (lf 1067481769849749676) (lf 116561319460904))) (node (node (node (lf 11074183301) (lf 837765192095219736) (lf 11074183301) (lf 11074183301)) (node (lf 11879694508) (lf 7674593206973476683784) (lf 11879694508) (lf 11879694508)) (lf 8117540287063797563540) (lf 9445872513900345131196)) (node (node (lf 5436219407) (lf 7379562407478526738462) (lf 5436219407) (lf 5436219407)) (node (lf 1531963) (lf 9445579723841686962196) (lf 1531963) (lf 1531963)) (lf 1810637) (lf 3244331)) (node (node (lf 532505) (lf 13825835086) (lf 532505) (lf 532505)) (node (lf 8657575985) (lf 8707709976285125509168) (lf 8657575985) (lf 8657575985)) (lf 15638257831) (lf 3244399)) (node (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (lf 5167996939) (lf 16577896691) (lf 136352529481848))) (node (node (node (lf 13356032135) (lf 918839882200645656) (lf 13356032135) (lf 13356032135)) (node (lf 12685041829) (lf 8560117987306438590472) (lf 12685041829) (lf 12685041829)) (lf 1630359) (lf 8658034753)) (node (node (lf 1243039678253408260) (lf 9298167906335885885470) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1423205656265465914) (lf 8781496945983028166692) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 106994141370981130044981282) (lf 3244349)) (node (node (lf 15369347237) (lf 9298059828740921819182) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 8707908139066776682552) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 3187075)) (node (node (lf 26941189316623) (lf 138552693194836) (lf 26941189316623) (lf 26941189316623)) (lf 15906611405) (lf 16980549861) (lf 1135017070347386952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783713199668314136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 950362886608748582) (lf 131403519221927) (lf 131403519221927)) (lf 6510223439) (lf 136905775456441)) (node (node (lf 11476787339) (lf 16643981336) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 8781695088973470040072) (lf 30239992635415) (lf 30239992635415)) (lf 1007709) (lf 3293449)) (node (node (lf 84628054252196339615170568) (lf 1008922871206674472) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 8560136018197622521894) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3424597)) (node (node (lf 26940786663433) (lf 8265096208204882935862) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 9445777904215524180028) (lf 40136939708425) (lf 40136939708425)) (lf 1639378441399517284) (lf 112163272884248))) (node (node (node (lf 1409359877) (lf 138546786926616) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 6936642379230459625480) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1745107) (lf 16846315707)) (node (node (lf 113810124955783) (lf 9150368773764572102686) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772715033) (lf 8560136005003482988558) (lf 31339772715033) (lf 31339772715033)) (lf 6510321749) (lf 3227941)) (node (node (lf 10551816850382935736334) (lf 900822191598796858) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115691372703) (lf 9445579735936314867754) (lf 106115691372703) (lf 106115691372703)) (lf 15369543845) (lf 3342691)) (node (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 7449731119) (lf 1597480))) (node (node (node (lf 1006706695) (lf 1135002771930857496) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 6789167505832317108232) (lf 1466419) (lf 1466419)) (lf 729159) (lf 9445872510601273245884)) (node (node (lf 663601) (lf 105563719991326) (lf 663601) (lf 663601)) (node (lf 34638576115755) (lf 8781397866791225835556) (lf 34638576115755) (lf 34638576115755)) (lf 1826975) (lf 3211569)) (node (node (lf 303139) (lf 1117009267364134996) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 8781505959779352690736) (lf 141300197695665) (lf 141300197695665)) (lf 15503777959) (lf 3359091)) (node (node (lf 130303739125925) (lf 136353133035596) (lf 130303739125925) (lf 130303739125925)) (lf 1679437) (lf 68727597867093) (lf 1116988376039227438))) (node (node (node (lf 4899151881) (lf 13422362648) (lf 4899151881) (lf 4899151881)) (node (lf 12685090981) (lf 7010609499510527197192) (lf 12685090981) (lf 12685090981)) (lf 6510288981) (lf 141304224751841)) (node (node (lf 14295408773) (lf 116559775957032) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 6494019617145101828134) (lf 12953559227) (lf 12953559227)) (lf 1876163) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 113261375242286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 8707718990081450033212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449976939) (lf 3441021)) (node (node (lf 34637770743847) (lf 9298276029010826690656) (lf 34637770743847) (lf 34637770743847)) (lf 12322920481182758551622) (lf 8121147447) (lf 1008922877850550356)))) (node (node (node (node (lf 1335429) (lf 918821190502694936) (lf 1335429) (lf 1335429)) (node (lf 105015105904807) (lf 1004406082808283184) (lf 105015105904807) (lf 105015105904807)) (lf 6510223433) (lf 9445854497302812360920)) (node (node (lf 1679499) (lf 1008893184392364062) (lf 1679499) (lf 1679499)) (node (lf 101717107957927) (lf 6936723447322287325198) (lf 101717107957927) (lf 101717107957927)) (lf 1827037) (lf 3227925)) (node (node (lf 1269907) (lf 1117015860944044072) (lf 1269907) (lf 1269907)) (node (lf 34638576148511) (lf 9445579733737291612198) (lf 34638576148511) (lf 34638576148511)) (lf 7852564549) (lf 3424599)) (node (node (lf 57727112241161) (lf 9298167919530025418806) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9445831947411052724284) (lf 57729259970569) (lf 57729259970569)) (lf 1639378441399468108) (lf 1597464))) (node (node (node (lf 4630683653) (lf 112161729380376) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 6789140484234552836104) (lf 35737416622121) (lf 35737416622121)) (lf 1744981) (lf 70926889558125)) (node (node (lf 927837190347636870) (lf 100066161770526) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023593) (lf 6936714443421567451156) (lf 66524816023593) (lf 66524816023593)) (lf 8389369941) (lf 3162407)) (node (node (lf 999903581552459926) (lf 1135009372222488634) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911243935) (lf 6936804530807277813808) (lf 105015911243935) (lf 105015911243935)) (lf 7047274535) (lf 3309929)) (node (node (lf 90068884532267569981440010) (lf 112163608428616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 128107668906121) (lf 131407344877742) (lf 109964250415176))) (node (node (node (lf 9597689991) (lf 1008906378532012056) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 7674638242969750470664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1777863) (lf 1720445434587889726)) (node (node (lf 3422724115) (lf 9150503881753393463326) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 6936804524210208047140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 141302345441489) (lf 3359031)) (node (node (lf 1351843) (lf 16912842876) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 7010609525898806263864) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13282196222757368004648) (lf 3309941)) (node (node (lf 15906250925) (lf 123159127523406) (lf 15906250925) (lf 15906250925)) (lf 12249052440094493458500) (lf 13724936103172250566740) (lf 13087719478))) (node (node (node (lf 9195012228) (lf 13690830872) (lf 9195012228) (lf 9195012228)) (node (lf 16443187349) (lf 8707709954294892953608) (lf 16443187349) (lf 16443187349)) (lf 8120967257) (lf 141304157634784)) (node (node (lf 3691192343) (lf 11677319208) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 7010555472807673069606) (lf 16980091067) (lf 16980091067)) (lf 1892547) (lf 3293509)) (node (node (lf 127005875364007) (lf 9150593962542034059310) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 7674728343549600366652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960235) (lf 3408255)) (node (node (lf 61027123585067) (lf 950360685572194312) (lf 61027123585067) (lf 61027123585067)) (lf 114912858300559) (lf 16712130743) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 1116979577059786776) (lf 1335431) (lf 1335431)) (node (lf 131404458746027) (lf 1062972120223285308) (lf 131404458746027) (lf 131404458746027)) (lf 123709085556937) (lf 9445854496202495295672)) (node (node (lf 1171471) (lf 954857689606422558) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 7010555459613533536270) (lf 105015642841255) (lf 105015642841255)) (lf 2056415) (lf 3375385)) (node (node (lf 10671579275) (lf 1135043453861691432) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 7010555475006696325162) (lf 34638307647519) (lf 34638307647519)) (lf 16443580645) (lf 3318163)) (node (node (lf 31338833158153) (lf 116560715481146) (lf 31338833158153) (lf 31338833158153)) (lf 128106595147973) (lf 139104127590573) (lf 878307491057238046))) (node (node (node (lf 13221568645) (lf 1409048) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381430824) (lf 9445471630853560107016) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 102762974726248130400632852) (lf 114852675792889672658419804)) (node (node (lf 3288457225) (lf 7527109338470707314718) (lf 3288457225) (lf 3288457225)) (node (lf 11511308769138242404376) (lf 7231970434992514236436) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 16980386013) (lf 3326247)) (node (node (lf 253977) (lf 1117002670294368328) (lf 253977) (lf 253977)) (node (lf 35738356260921) (lf 7010609521500759752752) (lf 35738356260921) (lf 35738356260921)) (lf 6912794663) (lf 3244397)) (node (node (lf 8633913991695816810658) (lf 123158724870216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8560262138234951729288) (lf 1076488969238724782) (lf 123158389948512))) (node (node (node (lf 10134610055) (lf 954865381221548056) (lf 10134610055) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 6936804508817045258248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1728663) (lf 8658067577)) (node (node (lf 1220629) (lf 9150539910550412492830) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 7231970443788607258660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1153045214564942032) (lf 3522871)) (node (node (lf 1315073083908046852) (lf 8264979110216524578862) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1614019) (lf 8707709980683172020280) (lf 1614019) (lf 1614019)) (lf 136904835915977) (lf 3424633)) (node (node (lf 1433647) (lf 9298276019115222040654) (lf 1433647) (lf 1433647)) (lf 15906480331) (lf 139104933028053) (lf 12886237248))) (node (node (node (lf 13422895238) (lf 1117005965339246616) (lf 13422895238) (lf 13422895238)) (node (lf 846777896962130068) (lf 7674701293364533772296) (lf 846777896962130068) (lf 846777896962130068)) (lf 8120901657) (lf 3219847)) (node (node (lf 10671546503) (lf 1008908577555300392) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 6936804525309719674918) (lf 16980123837) (lf 16980123837)) (lf 1925283) (lf 3424585)) (node (node (lf 1035923583015338118) (lf 9298276001523035996206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6912860231) (lf 9445615774628938547260) (lf 6912860231) (lf 6912860231)) (lf 16846282987) (lf 3539327)) (node (node (lf 61026049777679) (lf 1044957718224109576) (lf 61026049777679) (lf 61026049777679)) (lf 8781650092566125297862) (lf 70926621122665) (lf 16644333688))))) (node (node (node (node (node (lf 90119) (lf 1135043458626453624) (lf 90119) (lf 90119)) (node (lf 131403519221931) (lf 1004406082002976804) (lf 131403519221931) (lf 131403519221931)) (lf 53331750412365) (lf 113643491687329514818043960)) (node (node (lf 1269899) (lf 15033171992) (lf 1269899) (lf 1269899)) (node (lf 34638441930803) (lf 8781587002582412951560) (lf 34638441930803) (lf 34638441930803)) (lf 16711950553) (lf 3350935)) (node (node (lf 3825410069) (lf 13690830888) (lf 3825410069) (lf 3825410069)) (node (lf 2072765) (lf 7010609516003201613862) (lf 2072765) (lf 2072765)) (lf 7315726437) (lf 3457359)) (node (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 9445669817824467091516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 107214597963800))) (node (node (node (lf 1597587) (lf 123151745089560) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 6789041405042750504968) (lf 131404458745999) (lf 131404458745999)) (lf 123159329734856) (lf 16980599027)) (node (node (lf 113810124955787) (lf 7822203200455068467230) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558569) (lf 7010609502809062080526) (lf 35737953558569) (lf 35737953558569)) (lf 1663131) (lf 3473695)) (node (node (lf 1810581) (lf 12215222326) (lf 1810581) (lf 1810581)) (node (lf 106115691405487) (lf 8560136020396645777450) (lf 106115691405487) (lf 106115691405487)) (lf 15906676901) (lf 3514795)) (node (node (lf 57727649128457) (lf 109964048269376) (lf 57727649128457) (lf 57727649128457)) (lf 114912455598217) (lf 1135037413930401964) (lf 123156241842216))) (node (node (node (lf 13221666949) (lf 1008901980485435416) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961004) (lf 8560036922513145774088) (lf 105564995961004) (lf 105564995961004)) (lf 9003002018649834406036) (lf 9445872513900345000124)) (node (node (lf 401417) (lf 7527136360068471586846) (lf 401417) (lf 401417)) (node (lf 34638710399027) (lf 6494001601647080685604) (lf 34638710399027) (lf 34638710399027)) (lf 2072797) (lf 3309867)) (node (node (lf 794649) (lf 1117005968829251662) (lf 794649) (lf 794649)) (node (lf 106115691389105) (lf 8781496952580097933360) (lf 106115691389105) (lf 106115691389105)) (lf 16040911047) (lf 3285391)) (node (node (lf 11879686315) (lf 123158993305676) (lf 11879686315) (lf 11879686315)) (lf 13893214411) (lf 16443662515) (lf 138550009159804))) (node (node (node (lf 7305658333200028598407) (lf 1008911876090232856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12013838485) (lf 8707691939896383438856) (lf 12013838485) (lf 12013838485)) (lf 2023575) (lf 8657838145)) (node (node (lf 1220755) (lf 136350046027806) (lf 1220755) (lf 1220755)) (node (lf 173731159212093) (lf 9445579732637779984420) (lf 173731159212093) (lf 173731159212093)) (lf 1892581) (lf 3277117)) (node (node (lf 1026915284114751620) (lf 8265060175009817395246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 7231979464182001549372) (lf 55531042086981) (lf 55531042086981)) (lf 136355080093896) (lf 3219847)) (node (node (lf 61026184060967) (lf 9298276022413756923988) (lf 61026184060967) (lf 61026184060967)) (lf 8707854109071898132676) (lf 16980549845) (lf 1008918479804039244)))) (node (node (node (node (lf 1106053) (lf 819741997224149016) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 1004406082137194534) (lf 105015240155279) (lf 105015240155279)) (lf 53331750395977) (lf 136905641238745)) (node (node (lf 13624270987) (lf 16912449560) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 9445777875628221857800) (lf 34638307581975) (lf 34638307581975)) (lf 680011) (lf 3293455)) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 8707709970787567370278) (lf 4362592303) (lf 4362592303)) (lf 7852630117) (lf 3490133)) (node (node (lf 57727649128487) (lf 116560447045686) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 8781713131959281877052) (lf 57729259986953) (lf 57729259986953)) (lf 1639370194860933196) (lf 116561319460888))) (node (node (node (lf 2483101701) (lf 100067101294616) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 7674512142180183867400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1728707) (lf 16846250171)) (node (node (lf 113811198828687) (lf 9297942726354516951070) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524279136297) (lf 8707709957593427836942) (lf 66524279136297) (lf 66524279136297)) (lf 6510321741) (lf 3260709)) (node (node (lf 105014032031887) (lf 954865387127341114) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691307167) (lf 9445669807928862441514) (lf 106115691307167) (lf 106115691307167)) (lf 7449944167) (lf 3178857)) (node (node (lf 10994520702000933650442) (lf 123158187999296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 128107668971721) (lf 13503516619794991923246) (lf 136352529055784))) (node (node (node (lf 2617319431) (lf 837769590141796376) (lf 2617319431) (lf 2617319431)) (node (lf 11289668611578869858322) (lf 6936741458422261956616) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 974919) (lf 8657952831)) (node (node (lf 1225023082331226120) (lf 109961766567966) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015911276715) (lf 6936741473815424745508) (lf 105015911276715) (lf 105015911276715)) (lf 1843297) (lf 3244337)) (node (node (lf 319523) (lf 15033794656) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 9445804919216218685488) (lf 869299194305118384) (lf 869299194305118384)) (lf 9076870068535266164902) (lf 3178869)) (node (node (lf 15906218155) (lf 138552156323916) (lf 15906218155) (lf 15906218155)) (lf 59928551710789) (lf 13724936103172250681444) (lf 1135002774548742190))) (node (node (node (lf 4899282953) (lf 1117002666804314136) (lf 4899282953) (lf 4899282953)) (node (lf 16443220153) (lf 7231970428395444469768) (lf 16443220153) (lf 16443220153)) (lf 5973385289) (lf 141304224751809)) (node (node (lf 1745045) (lf 1409064) (lf 1745045) (lf 1745045)) (node (lf 139101174472891) (lf 6936741474914936373286) (lf 139101174472891) (lf 139101174472891)) (lf 1876131) (lf 3178821)) (node (node (lf 88859811120685952419553314) (lf 8265096203806836424750) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 8781505966376422457404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315742763) (lf 3506557)) (node (node (lf 25841409253391) (lf 138555109113976) (lf 25841409253391) (lf 25841409253391)) (lf 12322785372643846045710) (lf 974903) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 954849988058529816) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 1044957720908464176) (lf 96218744414351) (lf 96218744414351)) (lf 114912858317001) (lf 9445854497302812360888)) (node (node (lf 1417349) (lf 10603528222) (lf 1417349) (lf 1417349)) (node (lf 105015777091751) (lf 8781397854696597929998) (lf 105015777091751) (lf 105015777091751)) (lf 1810635) (lf 3277077)) (node (node (lf 1269899) (lf 1135030259721961512) (lf 1269899) (lf 1269899)) (node (lf 4228341815) (lf 8560226090190170095654) (lf 4228341815) (lf 4228341815)) (lf 7852564517) (lf 3473751)) (node (node (lf 31339370061861) (lf 136351656640566) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874249) (lf 9445777908613570691140) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639757) (lf 136350381572120))) (node (node (node (lf 4630814725) (lf 113261241024536) (lf 4630814725) (lf 4630814725)) (node (lf 3288719401) (lf 6936714436824497684488) (lf 3288719401) (lf 3288719401)) (lf 64327135043605) (lf 70926889558077)) (node (node (lf 927837191354310794) (lf 9150404802561591132190) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 66524816023577) (lf 6936723450620822208532) (lf 66524816023577) (lf 66524816023577)) (lf 8389369933) (lf 3211559)) (node (node (lf 999903581552459918) (lf 12886310976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864796144299327662) (lf 7231952435987167510576) (lf 864796144299327662) (lf 864796144299327662)) (lf 7449927751) (lf 3342697)) (node (node (lf 102816082665643) (lf 9298077857433082495048) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769540) (lf 1076488969238724782) (lf 116559776604244))) (node (node (node (lf 10134560903) (lf 12214255640) (lf 10134560903) (lf 10134560903)) (node (lf 12550856883) (lf 8560081958509419560968) (lf 12550856883) (lf 12550856883)) (lf 2023641) (lf 1720445434319454270)) (node (node (lf 10134659219) (lf 113260301500446) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 8560118002699601379364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9445746397716005191888) (lf 3408183)) (node (node (lf 1368227) (lf 1135043457082949752) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 7231970454783723536440) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13282128667113555558440) (lf 3252619)) (node (node (lf 12684992677) (lf 9150593980134220103758) (lf 12684992677) (lf 12684992677)) (lf 12249124504285802504266) (lf 139104933028083) (lf 1008913531397734458))) (node (node (node (lf 109960357789828) (lf 1117004865827602456) (lf 109960357789828) (lf 109960357789828)) (node (lf 12684927125) (lf 8781496930589865377800) (lf 12684927125) (lf 12684927125)) (lf 6510288921) (lf 141304157634752)) (node (node (lf 3691241495) (lf 864791188308672552) (lf 3691241495) (lf 3691241495)) (node (lf 16980091067) (lf 8560081975002093977638) (lf 16980091067) (lf 16980091067)) (lf 1892515) (lf 3342661)) (node (node (lf 127005875298439) (lf 9298167915131978907694) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 8560172059089269456956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846266603) (lf 3441023)) (node (node (lf 61026049810447) (lf 950362884595482632) (lf 61026049810447) (lf 61026049810447)) (lf 114912858267791) (lf 16577781943) (lf 1117015863829921888)))) (node (node (node (node (lf 1597575) (lf 1134993975837704216) (lf 1597575) (lf 1597575)) (node (lf 131403384971407) (lf 1071972722408276028) (lf 131403384971407) (lf 131403384971407)) (lf 1008921229322191048) (lf 2056315)) (node (node (lf 5301854223) (lf 1008900885134966814) (lf 5301854223) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 9445525677347623534606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728715) (lf 3408153)) (node (node (lf 12550660251) (lf 11678351406) (lf 12550660251) (lf 12550660251)) (node (lf 4228309039) (lf 9445525692740786323498) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3375457)) (node (node (lf 57728185999397) (lf 123157785346106) (lf 57728185999397) (lf 57728185999397)) (lf 128107132035271) (lf 139104127393965) (lf 1008913529518686238))) (node (node (node (lf 1220741) (lf 136350985551896) (lf 1220741) (lf 1220741)) (node (lf 106114751783085) (lf 6494001586253917896712) (lf 106114751783085) (lf 106114751783085)) (lf 102762974708232082422267924) (lf 114852675792889672658288700)) (node (node (lf 5435940873) (lf 7822257243650597011486) (lf 5435940873) (lf 5435940873)) (node (lf 12953526455) (lf 7674692292762348781588) (lf 12953526455) (lf 12953526455)) (lf 1843421) (lf 3457321)) (node (node (lf 4362330137) (lf 1135017068803883080) (lf 4362330137) (lf 4362330137)) (node (lf 70922862583857) (lf 7231970450385677025328) (lf 70922862583857) (lf 70922862583857)) (lf 16040927463) (lf 3260781)) (node (node (lf 8633859947400709554314) (lf 136352864600136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8560262142083443769480) (lf 1990771) (lf 1409187))) (node (node (node (lf 11208351879) (lf 12482723864) (lf 11208351879) (lf 11208351879)) (node (lf 12416606373) (lf 7010591485112017682440) (lf 12416606373) (lf 12416606373)) (lf 1827015) (lf 8658067553)) (node (node (lf 1243006692703223812) (lf 9298113863140357341214) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548349) (lf 7674692301558441803812) (lf 1548349) (lf 1548349)) (lf 843877) (lf 3211577)) (node (node (lf 1315106069458231330) (lf 102266258800686) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630403) (lf 8781496956978144444472) (lf 1630403) (lf 1630403)) (lf 1117020816129425608) (lf 3449251)) (node (node (lf 26941189349415) (lf 123159530176596) (lf 26941189349415) (lf 26941189349415)) (lf 14027432133) (lf 16980582645) (lf 13087801408))) (node (node (node (lf 13422895236) (lf 1008922871206674456) (lf 13422895236) (lf 13422895236)) (node (lf 1098981675520901284) (lf 7674728314962298044424) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 15101272277) (lf 3252619)) (node (node (lf 12282224791) (lf 12885426216) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 7674674288259443916838) (lf 12953559213) (lf 12953559213)) (lf 1990851) (lf 3457353)) (node (node (lf 1035927981061849222) (lf 8264979114614571089974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 8560226102284798001212) (lf 13893181639) (lf 13893181639)) (lf 16040943819) (lf 123158389325859)) (node (node (lf 61027123585039) (lf 950362884998135822) (lf 61027123585039) (lf 61027123585039)) (lf 8191291231262545068174) (lf 66528306077753) (lf 16644595832))))) (node (node (node (node (node (lf 155655) (lf 86864103194648) (lf 155655) (lf 155655)) (node (lf 105015240155303) (lf 1044957720103157796) (lf 105015240155303) (lf 105015240155303)) (lf 5436465229) (lf 113643749955258445145505848)) (node (node (lf 1400971) (lf 1117015860944044056) (lf 1400971) (lf 1400971)) (node (lf 31339772796967) (lf 9002947931467330224136) (lf 31339772796967) (lf 31339772796967)) (lf 16711885001) (lf 3547567)) (node (node (lf 31337759285257) (lf 1117004865827602472) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 7231970444888118886438) (lf 1564735) (lf 1564735)) (lf 7852597349) (lf 3375445)) (node (node (lf 57727112241189) (lf 112162400469046) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 8707908141265799938108) (lf 1646665) (lf 1646665)) (lf 68726792478797) (lf 107214866432024))) (node (node (node (lf 7158066364012550996100) (lf 327704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 6936615357632695353352) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 696403) (lf 16980599019)) (node (node (lf 113811198697611) (lf 8264925058224903012382) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737953558553) (lf 7231970431693979353102) (lf 35737953558553) (lf 35737953558553)) (lf 2056347) (lf 3178789)) (node (node (lf 120958896783508) (lf 1116992774689718326) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691405471) (lf 8707709972986590625834) (lf 106115691405471) (lf 106115691405471)) (lf 16443547845) (lf 3162467)) (node (node (lf 57728185999369) (lf 112163071557696) (lf 57728185999369) (lf 57728185999369)) (lf 128107668906181) (lf 1135037413527748780) (lf 123158389325864))) (node (node (node (lf 13221798021) (lf 11677319192) (lf 13221798021) (lf 13221798021)) (node (lf 12886352046) (lf 8781397851398063046664) (lf 12886352046) (lf 12886352046)) (lf 9002984002601856041108) (lf 9445872513899808129212)) (node (node (lf 663561) (lf 7822284265248361283614) (lf 663561) (lf 663561)) (node (lf 34638710399019) (lf 6936723459416915230756) (lf 34638710399019) (lf 34638710399019)) (lf 1843423) (lf 3326251)) (node (node (lf 6510092313) (lf 1008922876307046484) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744825) (lf 9002857881465015205936) (lf 141300197744825) (lf 141300197744825)) (lf 16040911015) (lf 3342703)) (node (node (lf 130304007577771) (lf 9150593979034708475980) (lf 130304007577771) (lf 130304007577771)) (lf 15772278987) (lf 9224480056519836713138) (lf 138551552737404))) (node (node (node (lf 1122313) (lf 12885426200) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 8781478916191355863048) (lf 16443138213) (lf 16443138213)) (lf 9076798002143725928598) (lf 70926889590881)) (node (node (lf 14295408787) (lf 138549069316126) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 8560226089090658467876) (lf 12953559227) (lf 12953559227)) (lf 1925349) (lf 3326269)) (node (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7674701321951836094524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080077512) (lf 3391869)) (node (node (lf 61027123601455) (lf 136354475212896) (lf 61027123601455) (lf 61027123601455)) (lf 1695823) (lf 9298276040563618513108) (lf 13691805772)))) (node (node (node (node (lf 1138821) (lf 864777994168942616) (lf 1138821) (lf 1138821)) (node (lf 131404458762415) (lf 1044957720237375526) (lf 131404458762415) (lf 131404458762415)) (lf 5436448841) (lf 136905641238713)) (node (node (lf 13624500363) (lf 1135043453861691416) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 6936642382528994508814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1007691) (lf 3375377)) (node (node (lf 3959676955) (lf 1135023662652096552) (lf 3959676955) (lf 3959676955)) (node (lf 4362592287) (lf 8781496947082539794470) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3539285)) (node (node (lf 31338833174537) (lf 123157516910646) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 9445795918614033694780) (lf 57729796874309) (lf 57729796874309)) (lf 1639378441399517260) (lf 123158389325848))) (node (node (node (lf 4630585349) (lf 102266124582936) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 6125057697579801018376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990867) (lf 1135045111048913082)) (node (node (lf 783713206178758790) (lf 7822239229252087496734) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136281) (lf 8781496933888400261134) (lf 66524279136281) (lf 66524279136281)) (lf 8389402717) (lf 3309861)) (node (node (lf 105014031999119) (lf 12483657786) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309487) (lf 6936777509209513541680) (lf 105015911309487) (lf 105015911309487)) (lf 7986815079) (lf 3211625)) (node (node (lf 10994736881380318601250) (lf 136352327729216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 119311039013001) (lf 131407143362735) (lf 138551552344104))) (node (node (node (lf 2617368583) (lf 864791188308672536) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357227327522) (lf 7674611221371986198536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 12618104419557378146326) (lf 1720445434587955310)) (node (node (lf 1204243) (lf 9150485867354883948574) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 6936768495413189017636) (lf 105015911211163) (lf 105015911211163)) (lf 8657838161) (lf 3162419)) (node (node (lf 352291) (lf 1135030262943416416) (lf 352291) (lf 352291)) (node (lf 9445602264933595545776) (lf 9445579740334361378866) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1908841) (lf 3195253)) (node (node (lf 11879686309) (lf 9298276018015710412876) (lf 11879686309) (lf 11879686309)) (lf 59928820162629) (lf 13724918087124272316500) (lf 1008913531129298998))) (node (node (node (lf 40134926082057) (lf 1135017065582231576) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416491669) (lf 7674692286165279014920) (lf 12416491669) (lf 12416491669)) (lf 8120901717) (lf 141304224555201)) (node (node (lf 14295408773) (lf 136350985551912) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 6567833615037838524454) (lf 12685107373) (lf 12685107373)) (lf 1925351) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 116559910174766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 9002866895261339729980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449960491) (lf 3359103)) (node (node (lf 61026049810471) (lf 1004392885984198664) (lf 61026049810471) (lf 61026049810471)) (lf 12322920481182758551566) (lf 16712130803) (lf 14228676692)))) (node (node (node (node (lf 1138823) (lf 1008893184392282136) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 950362887816708152) (lf 131403384971431) (lf 131403384971431)) (lf 123709085573325) (lf 9445854497302812229816)) (node (node (lf 1679533) (lf 1134993975837786142) (lf 1679533) (lf 1679533)) (node (lf 101717107859607) (lf 6936741461720796839950) (lf 101717107859607) (lf 101717107859607)) (lf 2056413) (lf 3293461)) (node (node (lf 1532059) (lf 16643981352) (lf 1532059) (lf 1532059)) (node (lf 4228341807) (lf 8781695105466144456742) (lf 4228341807) (lf 4228341807)) (lf 6778560549) (lf 3539287)) (node (node (lf 26940786647049) (lf 138550679928886) (lf 26940786647049) (lf 26940786647049)) (lf 99135754527527676485877768) (lf 139104127639725) (lf 136352529055768))) (node (node (node (lf 1122437) (lf 116559775957016) (lf 1122437) (lf 1122437)) (node (lf 4362477615) (lf 8560027915313891016712) (lf 4362477615) (lf 4362477615)) (lf 102762974726248130400632900) (lf 70926889492541)) (node (node (lf 927837191354310790) (lf 9297978755151535980574) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 66524279021593) (lf 6936768486617095995412) (lf 66524279021593) (lf 66524279021593)) (lf 15101305045) (lf 3227943)) (node (node (lf 999903581552427150) (lf 954873083708735560) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 860289795624386718) (lf 7674674293757002055728) (lf 860289795624386718) (lf 860289795624386718)) (lf 7449927719) (lf 3178861)) (node (node (lf 129205167055019) (lf 113263120072776) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 131407344681134) (lf 116561320181844))) (node (node (node (lf 11208302727) (lf 1116992771199516696) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 6936777487219280986120) (lf 12282388627) (lf 12282388627)) (lf 1777815) (lf 1720442135784570942)) (node (node (lf 12013707411) (lf 8265096195010743402526) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 8707691955289546227748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1013431976714764496) (lf 3424567)) (node (node (lf 1400995) (lf 8264961095818015064110) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 7674692312553558081592) (lf 1597507) (lf 1597507)) (lf 13282196222757367775272) (lf 3375481)) (node (node (lf 15906218149) (lf 136353267253326) (lf 15906218149) (lf 15906218149)) (lf 130306155323595) (lf 16980549875) (lf 13087752250))) (node (node (node (lf 109960357789828) (lf 1135019264605519896) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443220133) (lf 9002857859474782650376) (lf 16443220133) (lf 16443220133)) (lf 8120901705) (lf 3162371)) (node (node (lf 10671546515) (lf 12214255656) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 9445525690541763067942) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3375433)) (node (node (lf 819750800901554310) (lf 136351119769646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8707746011679214305340) (lf 1630279) (lf 1630279)) (lf 15906726091) (lf 3473791)) (node (node (lf 34637770711055) (lf 1004406080123928584) (lf 34637770711055) (lf 34637770711055)) (lf 131405666967695) (lf 1117028513516142774) (lf 1117015865977405536)))) (node (node (node (node (lf 1204363) (lf 100059182333976) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1153024867290472508) (lf 105015105872015) (lf 105015105872015)) (lf 114912791199944) (lf 1024123)) (node (node (lf 5301985295) (lf 11544018974) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 8781451897892126474254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056403) (lf 3424537)) (node (node (lf 12550627475) (lf 900819992575541302) (lf 12550627475) (lf 12550627475)) (node (lf 4228309023) (lf 6936804527508742930474) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 3408225)) (node (node (lf 57727112224777) (lf 9150593969139103825978) (lf 57727112224777) (lf 57727112224777)) (lf 114912455614601) (lf 1135037413930598604) (lf 13087522846))) (node (node (node (lf 1351813) (lf 138550008840216) (lf 1351813) (lf 1351813)) (node (lf 105564995961004) (lf 6789149491433807593480) (lf 105564995961004) (lf 105564995961004)) (lf 134704470204565) (lf 141304224768237)) (node (node (lf 401423) (lf 8264979101420431556638) (lf 401423) (lf 401423)) (node (lf 136902151184567) (lf 8560136008302017871892) (lf 136902151184567) (lf 136902151184567)) (lf 1810645) (lf 3162411)) (node (node (lf 532511) (lf 13691617356) (lf 532511) (lf 532511)) (node (lf 35738222010417) (lf 7674692308155511570480) (lf 35738222010417) (lf 35738222010417)) (lf 16577798375) (lf 3342701)) (node (node (lf 8633913990596238000266) (lf 138551887888456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8560262142083443753096) (lf 7852679219) (lf 1597612))) (node (node (node (lf 13355835527) (lf 1116994970222805016) (lf 13355835527) (lf 13355835527)) (node (lf 12416606357) (lf 7231952413996934955016) (lf 12416606357) (lf 12416606357)) (lf 2023647) (lf 8658067521)) (node (node (lf 10182981044251920580612) (lf 123155906297886) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 8560136017098110894116) (lf 68723839311931) (lf 68723839311931)) (lf 876647) (lf 3309881)) (node (node (lf 10773348921001831055364) (lf 105564793733166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 9445579743632896262200) (lf 1663171) (lf 1663171)) (lf 136355080093924) (lf 3506553)) (node (node (lf 26941189349391) (lf 9150593983432754987092) (lf 26941189349391) (lf 26941189349391)) (lf 15906513101) (lf 16712114405) (lf 13423370312))) (node (node (node (lf 1138699) (lf 14227767320) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901268) (lf 8560172030501967134728) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 14564368585) (lf 3285391)) (node (node (lf 12282159239) (lf 1116998268757737512) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472877) (lf 8560118003799113007142) (lf 139101174472877) (lf 139101174472877)) (lf 1990819) (lf 3391821)) (node (node (lf 8486322024707295297670) (lf 102266795671606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 8707800054874742849596) (lf 15503794375) (lf 15503794375)) (lf 16040943787) (lf 107212987154456)) (node (node (lf 97318524510375) (lf 1004393987374891044) (lf 97318524510375) (lf 97318524510375)) (lf 8781650092566125297806) (lf 70926621024313) (lf 16912769148))))))
set_option maxRecDepth 524288 in
private def p19039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192a122c35b06e9037e1068a8703aa29bc54186390a1a164a004c53d0ac1001e29e855e8007001c52981d514de0cfc1068a87007e09140e481d7149e0cec541814f0c72000c516826514b20b2402485cd05c5000e0038a5303aa29bc19f803f048a075c1068a87150618e40b1850d0392293c2b68003086610d453e835b06ea0f2c2c8873d0cfe1b941724003800e294c0ea8a6f067e00fc12281d7041a2a1c54186390a1a0724527856d029e0cec13a858b0e6e1cec33c867d0d7e1a4c3a881b10ba6000c00482b701bd09d61068a8703aa29bc54186390a1a15b40038a530b1608ec1b98738848b001c529815302ca147c54081a311d907561068a87000e294c0a989f904ea09ac5168a61007e07540b28bc70a3e29f45408435034617f447582b911dd083610681c904890e1602e817a86e71d94365427782ee05e400b84ef03810836294815317a20cec527814f000e294c13b8a6f041a012435f82710cf22984370833f05c1083652782c904190cee527800714a62ef40ef833b00ba28a219dca4f000e294c0a981db177a07840bd854715090b1e342873e85771d8c35942858cfa1ada131c4e30d0a1caa127c35d00be0fe42a28384835f15b40d7424d8aea15dc25442078d661d8c3644049835e15b40eb8a8280531d943604007839e001c0248a7b040e054c0148bd08093001c15d82c704c500a61278a2d0a522a1c0e78007178e147c1dc83730052298454085fd0a0613941df8a4f057629f4019835902a605e40bd804900ba28a4040824d050a29ec14d8a5901a616fc00585cf067619da126c283049e28b42948a87039e001c5e3851f07720dcc0148a61150217f428182bb04c629ec14d824c877f054c0ff83bf02ca13942738bca8577073c0a9814f02a2293c52c81ff077e059427284e702f2095415d43bf801a003c0bd84ef03790b1e0e7815305860a1452781ff057606e4273800f02c90a1616382cb05090aee0ff81ba850b0efc52c4263849e28b40e78bc714fa111c54384350a2600a45308153007e059428f852515022a0c2fe8285057629bc131824d94b216fc12685cf0d9e0cee3b1874c857728b421a851314c20cec31c85d30e9e19ec36e8b9905750a162928a8309ca111c5438007039e00a4530815305060a140be817914b201740ed81ff04c628a45278a6f01020cec31c869705c50936069824c848b14a41224697835a17365e786e08ad3054c0b24007800e2a1c223c529039e09160a98bd0841b099c52c40079486073c0a98007041a2f4c540420d839e2f3452c802914c20a2453d826314de05342998191088e18c431c863515062a2429283490b4215a42b98579150a293c0f7820d1452020405b86b50cf61b040d8420d841a0912223c1cf005229842fe8507032214cc223855289c30d6c023852b06e10dce219843514fa0d6c023852b06e5111e0e7802914c217f4283824f145a1cbc33d87390e9e174c2e68433086a138453e835b008e14ac1ba83cb07c216445414007800e290a1dfc26314dd0ae62408446800f093c51681cf005229845e38a7d0a2600cc21a8bd7150217f42998191000e090635986790e5a154a003ca61032214cc0a6816d077e076c0038a2d14c2090419c82b917321b7c06f86818d021a5a5ebc1cf17ab054c5e9c51f17a300fc0b24bcf8ec61afa5e6c14d049e28b40e7802914c2034c2df828704a21b3c33c86ed0e9a2f1c53e83590a2600cc21a85cf06d217e42fe83870aca2a02127c1cf02a6010c1278a830a4a0592127c043039e00a4530815304ea099413c8a6f14b22a1c31c81510b7e14340b284e509ce147c54085fd0b9a1d3433c86b30d9e2f345218bcf049e0b0c1648a4f010e06fa5e7c283050a05e41038a7a979b05440c88287077e001c1284bcb82f6005c0de4bc988fe12fc22246918eaa1bc2014c153178e29f45e4800f0052010c516825d04e209ac52c8a8714de054406985bf086a038434886790d9e094c16182c9058a293c53d820103712f265e38a7d02a60594137825d04e209ac27385030a4a28b452c8a8714de2a0c069843502a216fc31c85d10e9a19e4367825305860b241628a4f14f608040dd4bc782a6011c2958164978b1cec355c7550d551ca633e872909c5169e25b847d09ad16962d284e70b4d02de0a7804f03da05ba05ac0b5002e02da4e0c9c11366101c4db481f85660aa415a881e909f0ab415b884e9383103c20489c0977f17ec5df4bc3809a14cc0b74bc19232245c2e5890c977f18cc4f645678ace233237ec7490df92ef65218a5303ba293a2b3c8950aa223922b2c56709ca15925ddc4c7085611f42334bb9831a060451b4bb7898e105c1e283fc976b0444098462d8b0206f2315c62d0c5614025d9c11b004d0efe299817087730efc22983b8887f0d6c21f852706e92ec60898115004d156638f85578ed21c2226ec55909ba155a1e9c3c107a50f261e48400975f13241be83c5082a0ff25d6c37d098e10641fe4bab898e106c25c84d4975318a432445b98afe07022dbc5b909de16da16ac1b9037a045c2c0858309510b4e16a84a705a52e9e2b6858a974b14b42b785ac8abb146c2ae4ba38b2a16642804ba18b2e166c2804b9f823a04ca5cec47b055e180a5cdc11102652e66516810514c10226256841108ea1342042c085011212a25cbc14b02bd) (ReplayFast.packedGroup 6 0x544129416f829a05ba0b6c14d02d906c60a781b0835b053c0d641b3829e06ca1b3c35906cd0da61ac836886d70d641b5443d884e10f20aec14b02b910ee213843a886f109c21b415b8296056a377c7650ddd1aa63b286a88e371d9439c46bd8e921af2341c75d0d051c663ae875a89231da424846ff8ed21bfa2e0c7710b811ba637487468e2f1ba439a46f58dd21bd2346c71b0d191a2e38d868a8d2b1d1434a44e38ec6138a38ac7630e8117063a585c089c71c9c27144918e321242227c715089d1c4e38b844e8d071c4c227400b8d06002a0b8c14d02e12e762f58b9c94c3131c53041638066058a33fc1550cfd19f60a7867c8bfb055c2fe438582aa0e125dac4cb176918b60ab862c879313241e445b982ae16e21b6c35b06d9171e21785c681b310c406c417d82aa05f20bfc15502fd06e60ab81b889b7131c26d44d7898e135a26ac4c709a905ee0aa817a82f305540bc417782aa05da224c42b0891110e215844286df0d6c1b7437186b60dc21fec4c907f907060ab81c08377055c0dd41bf82ae06fa0dec15703790ffe26483fe87f713241fd44018992100212dc15904b504de26581368263132c0984133899604ca378c4830de11a1e0ab86868cf7055433d43bf83860efa5d5c48317552fce25e84d9898e120c26c4bf18cb21cf25cdc4c7090a13622f0c05300e6003c0584139899604e2240c4cb1735111624084bf085603b42f08444826b132c09a4bef9506180a5f6c03700e52fae28d85e717d313c42af4be781e60a425e6c4bf085603b45e6476d89920df423347258742119a378c4c717cd083610686f08e031c94380470d8e1a1db25f3c4b90836135a5f2c6270c4a140237dc75d0df5181e3038be38eae1dbe3b8876f0ca118ae263862a97c3188c18a85ed0ca12f7e2f586068873109c21c4a47898e13620b2c5511271010e13e827f00860592386c7250e1928e65458a39030e291a5eec06900da20c23a9c1570ea51d9e18e876697b7154423b806d06f210241cb4b9f89962e7a3b3c16905210a7e301829f0ecd28a65e486028d27039434940ef81de28a25ecc3c509510a7e3b48758853b0a74232829e97a7125c24c82d697a3109c2e5843a979b179422246e589961b925e5c3f701692f262ab8758977b0be40934b9988562f22544c61f0e992a1e01b80988da71dc43694a85822e29f2541c7510ead1c463b88711089d29f62628305024d29ee3bb87058e921c12530c66f0c5712ec26c41b78c5606da52cc32305d60d3212cc1110dd506de19782d705b209640db4a538a861582527c6250c891cf626384850e7923be17688ee9487132c521445f88be1194521c327173d190e2158642945b0a3c36bc75d0dad1a7e3ae869e8bdf17c42f785009453039c01349f9898a18a417a864491df18a432248eb88561112391c5190b411106215844080fb1c94391407b80f6003403e47558a7a14642b04709898a191a375c4cb065603f409946db8dd61b6a36fc6df0e111cae26384850e551d4e2bc81bc8ea31dc43b7474f8bda0c2c328474d8bda0c7c32841b7836e140239fc5ed06161aca335c4c70cd51cf625e84d88e631da43b3472b897a19c426c470b87321be638487690df11bce3ae870a8dcb0cc407e8b9e8d67187c32f86b30ca21d9c36fc7690ee51a7638487690d3919ae242866a8dbb17542ec85008cd712ec33584d88da31c8c392875e8d67197c31ec61f0c79169e26385a682bf00d40af46898d661d8c34446cf8a96152423346c18afe16ca35fc5070bf6154a21fc1550a9610fa27dc4fb09de015c0bd46b78a32157a350c51b0abd1a5e28c85a28d2700f401346878af2021c0e681be86e70dcc354467f8a8619fa2bac1590ae91a1629086448d03121c233467f80ba05fa33ec56f03ea02040d8467b8412150c1c24679815e016c23346778a7a16ca325c08103da06c2321c4b7088917f604585fc8c731314322461b979e1a9a30ac71b0de517f610181bc8ba70aec3534161829605822e8c25f024d173e1ed83e3095117360e281be87030e04013459386b210d41b4459182b213bc27b817f0032096a2bac017003e05fc278825a8a1b15ac2c5450388fe119a21fc06302f90fe6022843e86eb185422a861a82431d54398411f8242047c013433f89821912171c1e704750b1629285a0857304bc05742518b0212a2106c7550e7507561ad83e106e9058e1ac8513086a0daa001c03f0005037e3b186ce80931a1c3504003800629840ea8a6f041a2a1c0a982b9145a0124541863904a209d412e8a5902a216fc06980df0cf21b3c12982c9149e0cfc0b1895284a30834543800314c209442df82c484a3000c5308251058b097452c42518092083454381d514de2a0c31c850d057228b40018a6102a2034c06f86790d9e094c12882c305920b141418a4f14f60d1c1fc851f0a562a0453e835905c62a1410d833487f3075453782b9145a034c0a880df0cf21b3c12982c9149e054c19fc1c902c90cee2e880e10d021d4a06fc20d150e07545378049150618e428682b9145a1cdc3a685d1086610d453e835b0a560dd41e580de80930ae4516800314c20754537820d150e054c292816503960974527833b14b2053c16485bf01a6094c02486d10eaa1b0a171c56b0a5a162c27187370ec61c9a15cc00304de298213ac643092e)) (q (ReplayFast.packedGroup 6 0x13141af842d022e2b4631484a894ab28bc52a8ad1030a2bd216dc75305b52b5656a878e99bf074413a4ad582761e722e6c0870b992b1623584d08e1b12cc386843a946f28bc5628cdf15aa068451b4cdf958a2b42221c4b708851d3e32f874e99bb14f42bd85008eb711cc3ad4cdb828204ec41c4c3588f630d45dc4753810e1d4c192868693ef27dc5094cd9801a005c04c41d58082148c0ea4cd791be33560a2881899a7279c32e89ec93e3021c3a94253829a094a4f7c9ef13e131e601f8c7899a30a54667c54302f105462df8150999b147c665c0390ad1281e27785a293f719944f449f793ee065c50249ef93de27ec0cb8a0693df06644f74a15876201da500c329069927c650089f1033e2852664c05700e5331e2a1817c998b015c0298228918f024401348c3918e0d8c461461b8cfa186c0b04cc38a86015c0be4cc18a2205824f7c1a513dd32fe2a38178997b25c43308976997719844eb4cb980ba05da65bc27106a932d632e8970996715ac2c64cb187d22e92657c65b12e532b65028a1303022832655c05702f5283e02b81769413150c0bd49ff941232ac4ff8199141d32ae0c68181140d28265008a15030e282248dc91b0cba196c489491b9236198448a4ca9809a325a653c54702f505c602681708bc3132426585e0994b0f7c6294ca38ade06c2650c52d0aa9327e02781fb192d3276355815c993726c432e89ac993314f426485730b61325e29b816e992b19844f44c93811616e2648c40b1211323e38b86ba991b32344498145100d32360a0813b1049322e2a3838480f3121c03c4c89805a2e5a2fec579038e17f23bccbc50b191d9e2b9859e8897196c3b343eb8eee1de4382807d07d6112c2684c87810e0702642c03b0a3a0eac1b8480d82822032562cac50306066c5224ac594c6061457f4a3d8f4e1e0e0a287829463148c2938274945f28c40cc818d034a28ba518ca31033e061c51e4a31958a28c2641c57f18453206476816512a131fe14080d781ae096a63ec52504e931ee0c3818d159d31e6292856898ef30a42af4c75840a15fc0dd4ac583262b12639c4b708fa291a638c53f0bed0e2e2f4838a8e93104443946a586020d4a351c5e90e911a0e25684d0814b02ac0528026888312fc220448d897e18121f6c6a50e0a1a8c04e83790d0612341f64c6f9742191a24bc49709320b62636c65b0c3e180c541864e98d711fc1de4c0d807a30325d9c119026e04d407d8bb298d3020c0594c678aaa319638b86b098c70444261812698c30c9c1a94c5f8c461dba62ec11d026904ce22b84630775046608c80f70265316e60a83668e9704643a54c5981ee290a62bc4c506023156088812698a70fdc21043ef87820fba628c1b505a51da607d8768889f0de42274c4f815a04d23b0c61f0e991c3e27b85a28c0b045c1758126887b17ac61c438d88ae291a1c4c473189d012621383890e0e1c3c2ab871100921d64085838d0c0901160228244871717b442b4389884e10f41c5810b0d360124388876107110e2e1c583930e221d5c3024c4f88de11ec43e439d875a0e7423349df8a8214fc23343998732042a23ac88108ea277a626c8850276237a614c51b1851312e0a7815e8edf1dbc2684c4990a604ec4584c478bd230e221cc36308712fbe36f8a888ca3187c5f786508da3180c36884d0988b311440d8141110d31160a2813b11c118b616b862d05a5310e4448c418276238a3a9c1cd0ea530fe09d88e8987b0c940da82d8987704ec46d477b8db61dea61cc46f0b9612cc6004c37973a30d65418be0945b17b4516877498670b1c2c6476f8ede1c72618c5cb0c0530be0078074985b0ca41a7400b8dea002a615c5dd06e930a628c8274984f138c37642c58af20b12612c623062e1942611c08703793086369869a983f015c5f64c1d86be12a260dc5290bcd0e261c486048e531ca41704c198ae6140214ec29d04fa0efc16945b5841616d260bc161182b1bd43584c138a460dc208dc11b014a04c2608c4bd148d1c06380877897932f243004c0f8bda1a0c3ba47298e521b8a606c04108851dc61be83fa86df01041b740a9895611ac20683630ee1028e05180a9004d302e5d8812685e718a417986489813154447642578bda095a603c52b048930160208244980715cc2d14bcd88fa2f32385c36309621c2c21c4c01945210ea5ffc0ed08852ff602083708e1b1c3431d4bdf97be1dda5fdc0ab17692fe6041809884db09cc136812697ef00ec03a46fd822e0bd431486fc97eb014c03a46fd8c8e191425485210aee168a042c0850131113e22786fd072d1d0623e874097bf1c141f74bc38c3e17a4327474d8e9a2a0c5ce46f9823a04e21ccc0490ef503e61cc86f9086d036607c80d897730abc5ef484f86fa0ff239ccbe50c8903fe07f87388ab3156421b465387e229ec32947718872155c38f84d08ed303dc01347678bd2095e30f865081b3095c06c47658a4e0dc23b1c3c507f51d7624284bd09ad1d6e25586670b9613442ac843a8e9703dc06c47498c4619423a3c51d06e11d1602c846688c31484291861308c20ed23a0c4b709a91ce607c802685ab055c16a47358bda1d9a0afc51702bd09de0ab82768a1b141428645cd82ae1732325c14d0c950ace159884e8e4f062c5dc425383262f0a0d7c14f035d05ae0a6816a82a3) (ReplayFast.packedGroup 6 0x36c14e86e1056e0ab41e9885505bb08f4500429d8276311c43f42558646296412a829c821b17e431880ed04e609e413482f90de6172419c80db096a0f2c26982dd04ce024408682c3094210e4170c2e110fe21545f78bd085c30abc170898c89430c8c52c81c505a510e62f48c3910fe1d844c6410d896a043421c823d07a60adc370443989a60d34183813b087221fa086c10d094208f409d83d289430d340ec832903810f4e42e810f09410f3634d8751089504362f483cd1872043c4cd40f780a601ca031c5c5097a0f4c03182a305f2049c08682bd0b860f32031c0630b8a12f430283d305f2049c08684d10c3e0a040e7892f063203da268c4bd05f2049c0868605069a1b8438085c309a11c0615b82ad09420ca442a44d1879a0ca426840f781ee25222e1c5cb027621fa031c5c5097a0f4c2e482f9024e043403182bd0b851bce27384f70bcd170e15183cd89a6187c2f486030eb20f344c6874d10fd134e237847b10fd018e2e283d305f212f43028063024e0434133823d09a304ec250c61f10fe217442383cd0bd21dcc61242a196c62b5c0cf8a6484cf04ec41d411583b223b2031c5f90c620be41a68307097a049c08a8113094a128408683cb091a0b74302861f17d61b84379815304ce14a401f85e709e213dc27e85c31762018c15b844b09a221fa031c3550dc2187c1a68063027621fc42a84d11a19018e0a984c707960ca407f85b305420e14031805708ce100424184d31382000c59a81a516c11bce678827b09ce13a412d83290536321c51b81d9150d161e0e284e0891b149c60242dd8b0e0b721e9c3cb097e171423e85a70c86110c246840306c2149c5fe8cf70276217418c84b510f20f4c380844a8dc304ec41345c5867201f2206c4bf04e210322e0c1d30b49162629085230891161e27484f70b3d15661e084050b560fac32a41bb8af206ea29ac5c10216064c14844e1810e0262170c61f0bd212d4078847b084e172c5e88c390b8a1c1c2ab86f3056e16242c387510e221d643b5844b0c9e14d4300863d06420b8437186e102421c542aa83790b5913461e687728873112c36f8bd0881b2e6427042dd8a42179a147c2af0bd61c6436b8b9d051e1724125827e844f06d4113429f81fe1db207bc3cd0ee6112a06cc37f0a9902a618b876e8113044c06c407d99ae01f44d6814510cd01f612c807d011222144c789bb08f60abc05480db04b2263c3f887f301da03a44ee84b108721c1c3a880d5064e2f844ce40a984b2263c2f5811118ae27a467a89dd097e2ef2044c0a901121562054c2f90112044409384bf01ed022604480db01520a7a044c473095a315c14f840d0b96022214fc14510d501f612c807d110a263c23d82af09a2277407684bf0222315c5cc812713d2172416e84b5053d134612c898f01e60abc3f887f309a203a406a832d064e25c44ce8be10eea1b5c39a89108d072fe45da44d184b2263c17c8c5713d2172c5ce87570ea227a42fc867308960c1c18e835312e208f44a6407d89a21564268807d0b922e6407b44d18d0603a44cb8473095a1044268871d0ea205143c88d0d064e1e4c06a4d0d97c221724cbc473095a09643e887d30bd20354183832712fe231e311875f88221dba06ac11101aa1202341c07d0b96315c044c145111901f612c808900fa1a0a06ac13501060352341c11105f2049c2acc0ed01ef051443f407d897e21fc03e898c811311cc256808918ae036c21d85570e3e1a0a044c25901ee22344cb807d973a1d7c03e808881ef11cc3418473095a096438f87210ab2155c38c80fb01ee10dc1b084731a1a17ac5ce86010f221e4c2a78133107600dc4634d0d8fa21f4c4928095118d156638e875109020c1c225449180ae01da1e6c7310aae12d423785cb086e0f34248440d881a0d8c2ac84d09a170ffc200837d084918ee11e834e879b0f3431d44e189c21122341c4110d0534260a9827a99af335c683c1411899302e04a830318153416006800f015d340e11c88ec9a030d74216846699ff1adc28c8a06972b139c277856296730d8c2a88b94966f05640aa82a0966b2ce459a83cf166d33f61de83b70a3a091267dc05316a300dc03b4b2d965a2d441648b848923109c25884908e1b19541f7ca7b07dd1716237870c87930a0413d85c504b5029e05383c88d670c2416f86b2871b0ccc5cf4137826a04dc24c838c8d271a4c53e4cf9897e045c17880ed024d1ace2f484b10b961aca67bc4830832135a67ac4b506c628a2475c4bd08fa03b44754cf3827e2022636c4b10871035607d80d5004d30f609f8149102d2ee62f48c6c8e1711b438544618a32118223ac38908e92c5e1748c3c8b8311ec5dc442988521702562c2fb162d1d3e2558ac48a07187c3a7415f8a7a1ada0a5c14b02bd110e23e8442885710ac2814a298b9628a421b429f8bd20a7c31e4cf1850209ec2e285e699df04740984bff86b612fc5ff4ced8cde31ca675c2250b652c5e3368ae98bba09d2565c5510f5512de23e84b717fd28e617b8354945f28bc51c8193033e2b2a564c62f09511c362e5870c9517132457a4a558b661002522c13b0f25129e2538646945f2a2c58b818515d11c9e5178a550e4e2b240cb8a4499d3177418082750582339e0e98354859f0b3c2544ce58ea60d4a671cc8703b13386314864695eb))) (q (q (ReplayFast.packedGroup 6 0x4ec4504bfd8cc625425dec9510cc225325ccc4bd09b526564af866512e126361ee80f0931314745fe49878416329a4c2c107005601c2367c46705321b3a4c0c5330326155464780b692ff1c542d645938066164a02ac05500e525661d2807482a3034c0a8437180820dc45cc8244848314cc12049258076304a459c43500660cee06985bf0675194e10489968ca330540a5448f8ed2119a204c37908120fc2245c5ab0ca50fae20585ab0c9e195424583ea891311cc2f4848f09121dba2f2c5cb0bd2194229ac05317d90c1626285e501da1124182853507c209d242ac66f09b519c63388b9a8fa7121433a47d190aa1f440a189808fa3195c459813b10a9195e42a8657028a263a32bc657130e025c49246578fa61f44088865711ef0be468846578fa61f443f3897f0c461cac4ca85e9097a0cb44ac865709b233dc32c89890782101c32747e782220bac1938d108caf12f40888bbd130a1cac4ca80db0cae2fac4c646578e0223da2dcc3170b56188c32b40038fbe000c3f343bd890e0ef22b7c6611221142628485b8800b14dc2b781ef0009117615d8bcf016e137c325445988ba114c231845913be0e842b04241848205ba694cb91165607bc5894d2780ba08540bb4021803600840594d25846e25da681cd03126924be49789ca845305540ab822884ab16ac4a1412d825a0952340c5610abe17cc3404d23855601a40854d2196be2b940c18b129a3f042c68ec0db18ad25960318964831f066c0c78ac69a372c240c18adc9a33074c1214d17982e0d9a07cc36301f105c601681710ba62e5a68ac1e50b59193e2d5809f17be193a688c4bd1a2120ae25c882a9a270c9c1a84d11824e035607480d49a1f0cb41a64d0d8806136a2e7c629022e173a684c64506ea185c29f8be48b9f173c17a4cf58bbe14641ba41bd837a0c940df4cf3842233c61fb85b698ff0ec403d4c71844a16da636c2150a860e12628c3cf07220d9a627c1d307c233fa1cec39d0ac92ea622b8297188527be4f78ba8988f0ecc3924c43887e05f40308466987b2f140b04c2f8fb21fe433487f6802f005c6174adb8cc2196c621400f802e003c0394abb8a7e31c4274855e95672acc018803515752ace559803315b530c614c8cc2985b0ecc03d4c258c220eb42b245158a2a00c45cb46bb8d761b1c002c16f000a06c260ec32d189d306e0298c6890cb050c679480f987a203c0a08864981b008c00a8098980f00840098098980b121c2428424878f0f1c200401f8472257a00cc019003e02ca5d4c9af0cca279a4f7c6630cc226b2316c3250c5919260ec86491752189c0e041798a4e05e42a189ee8257022c0e0410f821e03d4189812a9803141429983950aa9094e284825317f30d9c5f7c6ef0d69000e036840f00052fae08884bf01da2ef25ecc581037d26de20589b685b70c0408b82da96c7132c0888b6297a30cac15e83509793013c0f1816e9507044409a42918bda0a4217ac4c50c520bd4323462d847a0ba41a645b987260d9a0d6c0810359164616685b884ff050c49a427b84f609fa154c2a90a072a0c28145838cea31ca049c1170126025c3164461890e11822bac46d18d9023e2c1808e85370a6c10982cd0aea16440e0404988f2012237ec4c50df90fb620483ec81f311b407c49b7882626da5e0c2bf18592eb632e888c95cf0aac39a49e5975e084420a432f895e12ac4f241b7865e2b9c0db4b63885a307213dcc1b04f52d860ac8d08878b0f141ff4b3989922f6258ac07b0aca1c9a573c173045902260728088882b0f1420a87708a6b0c142f280ed0a6a09d2540ca8115ce061458a443b979210ea59ac38308cd156625685588dd31ba435d490380c6240a303c5e90c0d2b5e0c58ca8959305640ab82d294b301740be429d88961b7c14e4a5580a6009a51bc46f1861280624a8bac9337145c0b042f1897a0bc24cbc05d015d0bbe1778c50853b12cc14e492f93661544482482b882e135a3b5c6e90d611b4623986d08ecb0d8c23784b1086d1d4611c89108c07072427042f185e2180a031c0630ea11d862f185d70a011356241841909a91d4609f813b10cd1d3659981c5163d0e061ae83808c07045c093444381da12f423e8c0d08850aa62f582a90c051b3e367817c8e8f13ac279855e8bef13cc27e85f71a011c3e27e84f906be2b22385c587047a2fe4117470789e60d7427c835f14a91c06036840f0aa21c2a27ac4ed09ea157a022c4e500891bce2378c008b8b071c2d243d380a602ba031c06307a61bcc2e24047808e301a379c3cb0bf204ec446830114c219bc241836d10fe21ac413856516710db6518836c8c870c0433783548b870ec42b2458998fe09f229ac4bf08922e642c48bfc87a7018c1e985c48a4f05dc0bc80610d9d134e09d882a89a303b4221c47d0c861d9422143d388fa29841e944a1827620fa21cc52717f90f4e09d888c811f023c0e043cd89d21c3a1d1c579037d0da618c831f12f90b8609d883681e30e8c3a3406381e2018a14ec46f17a109561f984a8821b00d428b83690c2a1abc5cb40f181b618c42fc80ed021a0a8c26982550b962f0415e887f131a17ac0788a89063e1dd41e687190dae14d212ac10d01da0a8c06d82bd0871043607680db053a0f4c16180ed0672099c17e84d3021a036c25a825505c10f4e13382fd01da) (ReplayFast.packedGroup 6 0x9653084570d39000e001877f0f39000e23f82c3004a13f43e2825904b60444265876109e613ac00e85f70abe05f409782f90006131462b826d04de04cc1a58015003a01cc3938a3c82671d8427584f30abe0b0c3f4835b002a007413a868700e604cc21186830f122cb2001c7c50ec20be4011801d0ce6000c5418353016608f43df4003885a0b0c08884cb0e1e130c3e282590ec204bc279801d02fa11fc2fb83450ec213ac279855f06b6005400e8073147a108409980030e4d04be3e287610fd204bc33982f906a20c1c20b83eb0fe504be3e282590ec2132c23f85f70586009427e825b06020f941a6812f09110f963e2835b04b21d84265847f0bee13ac279855f003a00540398133084613141808b6302fa13e42d8835f004616ec09780b306a21c2c31f83e48b770b0c3e28259004a13f412d848984b21fa45418307082e12241f5c40b0cc20faa244c5bb0f9d0fae2f4848907d51a0e33087f288ff1f14011801d08ae2ed43418480888311fc22047c782861f723e2c7dd0f7b050c3c947b982921f723d9c47f17fd1ec611180b28eff05143bf47618ec21e6e0a287928caf096432b47618ec21fca2ddc7e909f2008c279801d082e0cb404f85ab0b7602cc0bf8a9f15460a1c54a478988161fca3b0c7610f121cac16187b10f351e263b0872b02761e223b0c7b3027e1d823d9c14902860b0c3c787b1899610b425e81110cd61c3a3b0c1430efd1a7e0798c0f17c11a762408bb5065a31a2341c32d0165129e2b585110b162f1464444998932129a2f2c2eb05a50e1610483848a0f141c1c985928943070c6654417882e0cb4227c971028a211a17dc66d05f6095220bc32d082e120c530897917d6113c195832d060e1f444b7865b08de17941578846882f105c1968960889f0cb425044178ec211b4213832b065a1a7432c87d10bda1cac4bb865b12f212ec42384db01e601ac15784030d06259c20b896b089e17ec68e80488d0701ac68e86828d3b0cac3e8876108da1a741968be10eea1a7c3d889790cd625dc42380f300d60abc68f47b1865a1a745f087750e321d8439589770b962e74423476197d60cb44b7469d864e0cb44ae468388da1a742ba461d88ae3042300c2710c25156652884a9817e289a250c72b12ed0fc6330865d12f50fb61388c7d0ad10416082829c8733196c2f24263829a14dc131427f946a062c563425585820d52087c46b0edd03a61738c60810b0c742ac402187320084337868280430e6408782550cd6193c49a8a6108ae03a42f684bb09b6105c530846908ae11542298451098e0044180811118ae2ed42408307065a00f41ef8c690b6e00840428275003a017430e86270b921d842a6854f04fe18044a8427f80222f8a12ac27f0fa1043e1cc827f10ca24d43378c1108d2114425d84db0cd6051c26383ed107a20244168c810bd6095420b85cf106a20bc04e810e810b12a41ec808484ff20ec0a1839904fe24d433782bd07e2051c33588a100d60044476807b056e29a21ccc39912521284451883f04ff096413f4399907e0e6409d88a2873320fc07987c70f8a00443d9894f0f62051c4aa8477055e050c0358935097a04443f382f91266049c5f080db07311ece0a2883e8f631cac49a8143107d1c0e108820f15051bee2e98c88828f051c341c9350c9f050c41d4147828e1bc449f83f10906298425e8cf709ae100c4a981110e5600444a189510f7a1efc2f4861f0782193c48e832d11ed0fc644f86f10276095600888330e56018c41e414790621cac49d84bd0f621ecc008813b113209643f3891f12562f843ba8719173a2fac17c85c9126e172c49e8a610cde09d422b84db07be1a0a008c011028e12ec12a865909b224e20a3c1470cb6254a12ac1470cc624d432d82550022196425e84db1076291c22b895312860c0420b868307db04ec44f425587da095441d43ed802212f432c8d0c84ab04ec0a382550e061bec5ed88ec84ab0de444f8659002212f45238457028e17e42408bb501360fc412a891d065a0fb212ac3e704a90fb65fe8934828f051c4a8410f87da043a0a3cbf10021010e1d88424802300444a681450085035e0798ae68087197441f4011929a00443328934802322741e687b9028e196417d8283177a17745628cf5067e010c4fc80d704b60a040088568879b051441d433f8c4a0cfc1e6489d924622740a2882c9247227466d8a67028e196419582fb06a1227666d892304b222725e8c2fb17a1299e0a2880894972f140a54509805e1422512ca67149607d45124c8f831e2902577caf1153207b458c4aeb95d62bc41648aee9073088465f4165852a32fa0a3c659028e1cf40b24147991e24d43328839129a323c0a389349a2303ec5da4c8f85820592542ca8518ae0cda0b2c1651779320641680f510111a0e088868317bb00f40934165991e196460884bd09b613646398165124e252c213893b11da20f403780f308d230946408d1106de2f744a04d118806105c4a285ed089d059664781650fa103a662b80e90d05059632c84bd09b6100c608846909b231cc4768c2502ca344420b8949084e24e42f5883b128601a4079844e9a23196425e84d911da0594639836f129224e449f8bdd91da2f741b1807b14fd329e1b18a7e991f0af464786631269323e41e82bd04fd1a7634e810a9143)) (q (ReplayFast.packedGroup 6 0x21965588c531721215646188c4907f0c7412b483b846a244241ac67306a120ce3ba86d70e691c362d58407013e1c32418c565168120be11b88f2905b34944d748278a6e3452237c50519650a9619c82a4873311bc1cc446588b61192410c6511935207e0c98c008e1f00b43874449805e11221f6c041131909ae13583ec825b132409642db8c520b6a19fc33f04e9203e0fa8cb0881316ac20445f5899217d459a47bd86ba0d7c3de480980f629e2400cc870e0d1fe63e8897102d224423f5c3fd00051fa61a08b528fcb2df456e818716111f7e45c83631175135650084d48dbf1b7c2ba47d98a3a1582328c65f13f50a261b188ce82372ccc59d828915e102ae08d80ab004d10ee228865087df16ac20383ef0875102604f84088faf060456e47d586a208f419b4137865a02b409b40858bda02123e9cd0b08411f1624a84a30c8906fe5ca81be8f7b100400147bb80f629a23dcc66d17a11ece25d88548ca312e459c436b8ca20daa3d8c15702b20c9416947a194f22b940cf8b8a8f3f2c7c0f68aa08f3b2ca40f48a968f37150c52c478b86ba0d7c1fd80028f13021c3438bd90c8d0da61b488b1062a22fa3c3c2c118550bb61768ce08f07078c576477d81462eca3b0c5ef0c2d19de2b986768eaf0d241a6461d869223b226bc06b11210d263ab82f78efa0bdc04b8095097a024430e878309b6135c1a487608c3b04445418131069218723c1c4bd0222049c07287a90f56009c06a80ab06922fcc20f477f827622523bec6e111291d5e3ab89108ecb104448247498e9224623b0c4570901122e04f848a8eb3135c3e984da8eaf051441347498cb6245a398c80f0e62051409d88c88e63050c40742a5854e207c15882a510ad0bce26282f28d2704443b48bfb0d25087610e805307ee022c05942a7854e208440f8828854f0a9c47a82af11fd0a9e153881f11f11ca61fb841e8e1f142c0cf8b968e17139450342b993760d8c4ee405b80b60ae223ac487076d0e2623a838908d611c4443470783b20042165cb71169e0b2c595469d94821a7458546f383da07d458746d194a2064c5a0469d833e2b1a341ca8b000519c62888c3d0b19038e08180e28cab26c432d89ae82db07940b645038cc6140a2fbc18d0bed18f61fb8c708c5f0a5410f8cb882db14dc0b645f983c2328a2fbc533179116ee28581870a6615522d4c1e515ad10b629e842c84a70e4c129442d885e10b428c8c188b2700dc02b8a148b230ec45a8456f806e10b4218808314a9158e29b8c9f0dd216b2273c4e509ce16ca289c4131365008e00e8023015d140e32f89ec82e314dc0b842d182960bbc5bb42cf85a20b3a27cc38f06f513a62e5876489131f7411b87c888ff020c1fb805d0f6111962328ba884a700bc129437b806a0dea23dc51311650bae1758d128893143c628436b8a2e0daa162c1cb0589059611081648883144c2c9443b8cb62f0a214c21b0b21103638380028453075c63c41b7845206da147c0f3051d1016237843a87d710b438743e581da10321b5c03506d50b8e19e82e282b7142c0188c6702b50e3626184bf04890dee28b8c5b02950d9602b898686af0cd420b8336860301040ea83e118d6304a111c22319150bbe2888b9685cf1d2444242278a22322209ac56f122d04ce10e8c92825f13a45f4402586021fe2001ca4500061f5c012879f099604d4097878f15ea1fe4099825914861f3c22b85eb055e2ffc3f5822701b60aa632d8c38844f009409781350f3e132c57a81331486115c5ff87eb04b21f3c175832706721fe43c7877d00061fa41ab860518c62f4c3f2824b0cb6172c157847b177216a430f84b3084e17ac51b8a290eae1d641b282270e620dec31e84290e5104ce09780250f3e132c57a87f9026a1e3c23d85f90fb230bc15a81330f9e17ac17382a90fd6140c51b42a989962bd43fc835b097e11242e482a885cf1e3c3e785eb0fb20ad42fc8c2f0ff2036c61c80ed0fd504ce372879e825f1e7c372879f023a0fac09a85f90266115c25e8c1117fe196433a860501b620042f487d1025e1fbc3c982af09661bca099c79f004600741c680b319dd00963cf87b9000604cc01242278bd603cc3884133864e3174372822700460074059801500ea133409a85f90fd213cc27582e7041208f42b187830266108c205856915010b9e00a801d00ea17e427984eb05ce0d340be85630f061c9c12e82ef0ad1089e0a2822707ca04d426584410f1a172c57a8798844f1ecc1f28327044e132c09a87e9002a09641758af5028a1e643c68785095e17ac23f878b080a1d6c36880db054618141a68587092d11fe2658af50f32318c06d840b0eb511062e4835b08810c362d5830d0ca9089e3308135844e04d43cf4227844e12f409f87dd0ffa19c411343eb898e0d7c21684bb15a1089e3cd8ad5026b1ef43fe81350e561f7209ac79b0fb21e6c00187d5064e0474011801d026a02cc1f583270dca1eec279801d047a05f411343eb89f213cc2d843e5800600960a287868007000c3b083eb0ec2000c3e283e5148a1e8400e802487cb000c3b083e507d71fdc0a2879687cb1d8400184bd058613e427e862f16c629143d043018b961faa054c5e908e6188c33080a880072914001413395961f7a097c7ef0b962002001c7c5058610b400e8003098e12f43cf81110e1e) (q (ReplayFast.packedGroup 6 0x2b94016807703a613345108a230532109421085c10e160e1c1be81bb098a2cac0388b8b0a16040c6298573156216cc10589811625040e53c802d070e0df45118a210376170426280711716074c081852114622e4c3228b7b0946342c0418099007a2b0c28a8c150a0d040e2e084c503a6288451185a3049a0444646407183a62884511851918061a5c5c8824d078e048c33d8ac3162634a4081804d19521a24038407780ee00fc0eb81ad169101de53c8b49073629e45a48ae5032e00b426680771716142c2128387172e142c0cb86b10e2e02ec650886481a73284068c72f0d52052a03bcae516920fb45bd8517099a10941c38403032e1614644810d06f61a9c255874f05762f3c38f80bb0dfe2ac41ea8c5307862e442fc85a916562c4c10a89f080170284005803701a201dc0e7800f801e026203bcb8f15ca034c03b8b8b030e307c5894077899a2b9403b8b850a2232145bd8035079e012c1c38d1680ef00dc5108a2300862e2c0ce818700ed034e5c784cd025a00dc2c38b2b0a22010c5c58425070e0e945bd826502962e4435887171941034600580a1099a2d2406880d3020200dc5108a2300862e2c0c681a300ef2c4c5af805700aa01dc1cf83af0d9d034e26680d3025b1d945c240d3969210941c383b108fa22e2068cb49001628845118ae501a206540cc818116be2e2c5898057198630c414b8c4716a103465c78ae50016028406980d102590bde0618ab0825b2d24080c0cb170903861e7837a81a30e1c2888a1f08060e941d88b7b171600d40a5810d0d5a1ac4235874f0d2a0b1c38b871d0e42155426e871909be14bc298858b0e221d6c51b810101a20372069c3a3170a012e208851280571244589400b94f204b401f802b039e2f5c5c580e10326069c2238bc70ad22c4c5af8b9316f613941df825d04de0d64017838516562d3c5618ab1029e020406985070096002a070c1cf11d900ae0968a7901422d2417b81a503422e2c5af851f04de09741388ac3169e2e4c1b8802b01a62dec21a80e100da1a6437a844085ef2d2453c84cd05ee0e6c5a48a79084a0e1c1d3847d971e2e2c2828b49007e020c04c81c9165615b423e8b1308fe2e44650852d03c2108439683e712fd11f60ee85330aaa1c5c35d42f7969229e41cd8b4914f20e9c2668a79084a0e1c1f68b7b005e00fc0418c5317220bdc58987ab08550bde02685a90d721a2c17b442b82a60174398879a82c316a43748826825b29e4050816102590e9e05d8ab0873703245c24161971e13340b08b8505320e6a1d1c4cd08490a665728a791442288c3d0818503362c4c5af8421084a150c612846506fa119c305829915750e6e1cd809511d90e6e53c80b91562020c0a4814501320d2443342f7828a01c20b0cae514f2288c20182f716f601040b087a1030a066c4c4851d074e0e6c5898b5f19fa150c232842b0c16157a0b0c0410a2229e411386b1058e10442c381610b190bde572851114f200b460b8448851314940e88cca84cb314c1b28ab11626061c22e86a7029506ee0e385c50dfa31d40dd80a7074508ce1c7836682c315b4595410994f22b943d081850a32294c58940a18142058408441af84ca2b0a0b0c28902c21efc0d782491a062d220d7c7b10fce22620b0c233051206d40ed82c303a62cac5c781af0d861aac5f9807b14f2073c5728511005a0582144c28904862d2468180e911310a2617b823396922fcc144401f905e0ce4119801e85ef0bdc12341ad94f2026405d8083156102860848c4d09ae253423e853b07ce04a416181db066602b40da86f915622cac07d81ad01020254362868d0142012c0398a788a77091c2348b4889af253412c832701d2317411e8cb90ff22c4a028c53b00a205ba234c751135904b60628b488257003c543410982122884088846918222e6425e84570906049c2408131007a2fd442a872914f202b4096812b0b02031426b47318112009a2c0c259082e32e4694412b8b0204aa234c10908d218ae4d681431109181e602876c89af091c5a4446988d211f62108b85138a101c4e94469822230742348657133a22144b88be10eea1b5c16080d706aa0d244a64469938a0ce403e89e686330ad4408806d100d0ad603484d6851302fc0628ab119f629e209ec903122d042609e81090e6219ac09e81090e620a2409f813b10110a2618c84bb0c5631cc26c847d08d20db45bd87df05120ad4303428991a60a2446d47df8fbe22f2303c3090c46159c3034319897631cc26c836d06312026431806310d111f625d8c7309b20db44594109827a3134335813d189a042409d8bf3182211f41b78b7b0aca2e2c497806311020d8c436410997e6304423e836f16f61ecc44e8b5f10260424404489d98222fcc612889c86530ca415f8350917722ec0318c448fab1f541aa48bb827621c2459cb7b1027204c40a8363102121564e0841f17090c6642a8b7a861f0c3c18c489d8ace2e2a18cc8cb06122302187c30f0632266209ec8b3189a31cc25e8a47090a227409e88cb11ce239446086b311b104f603189af027a222a45cc0bf156122ce626889998e62fcc1b78b7b11320bdc03d88a39692031453c489991322276439813b11a122664a48363028d0bde17b8bf30e5601ec2b281cf0f4109460ec8ce3011e0942448cb5f15ca34840cd836514f1) (ReplayFast.packedGroup 6 0x2b941ed80811562024c5c5853301fe2fbc05b40938ae6146429e845907fa16c2040c1d30422090a03fc051018e2e12038c029009600ac10289f080a301c4014c04b0056002c5c78093171614141e5807f1656053c2b680a115ca073c0148447178e2e4c5bd8359010229e41b28b130a660142040cbc716f6064c0d3850916262d7c376816504de097406f8ac3169e0b2c0a8402981422b940e7807f165615b41e5810114f20d9458985330486073c5e38b7b088e2e4c1b28b1300fe2cac0ed8535041e2ac404080b70d6a00a437781b302c606bc165410181422b940e783cb02022c4c0868b85103e1cbc3778509178e2dea086c07f16560f2c1ee8b7b04a607b46798ab08203082c12140a180fe2cac2b683cb014229e41b28b13030e01fc595856d0a0a163464e873a814314141e587790e1d024e025802b01262c4c29e8b8f17ae2b9403f8b2b0ada02840c28a790a6a2ac432586c3021a00d408040a197ae2b9403f8b2b0a7a0284558845d0d4e089c0a58a79021b2dec1d587d88143084430e824680ff08142bf807e8127012c015800b0416025c121404b809608a4025800b15ca024c5c580a116260f7c1f080ff170a2dec30a838f0e6616ea07fc50b07960f7c1f08b8516f600d411940a19722024c5c5852d15ca142c025802b00160f2c07f8b2b07be0f845c28b7b006a0e3c1b386ed0c2a1c54399880f0aaa2ac405087a081ff0434025409395ca024c0258b910056002c1e58519022a2c4c07f8d2907be0f845c28b7b023e29e422c87630206348429a8ab107d2242208fc517006a0614026839117f2325a08ac67b15620f7c5c280bd183e29e2086c02b03fe27c2081c243049214d41a2822e81ff012c049800b1442288c2bc80ff0e450406355899a81ff173c34340938096074c015405183222d7c137825d00a22b0a025cb91171e00ac00583cb00962e2c23787370e762f3c348809301fe29e401c81031626040425081c30a5214ac4768b9316f606440b18b5f04de2b0a081c039077e0406595867d01ee2ac207fc0931722002c1e5846f0e761a442848b7b0056073c5e340939722002c1e5846f0e761aac39b8bcf057600ac572870f14f2024c595867d15620284589818700090286104805318d2105467d409380160f2c237873b0d562b943878a7902421cdc15d80931626061c2dd8c9f02960e1c5588b7b00a62fda049cae50e1e29e401581ff09f601fe0e28c22809700ac5eb804a80a32d3c0b185bf184d012e5c78b910056002c0258a7915ca14441e58051165601fc558867d0d8e0b1c659407f8a2233ec1c383ab16f632cc01a820d06cd014657285110ad60f2c5108a23038a021c26182d503b6080c0ff8ab1162614dc63f8b8519660fa44bf873680972b942888b910056012c5958051162634a402681850a6e1bec0b74051805a144433d861b1561012e01581c500962c4c0c288ec8097021c01581c5001607fc47681b9199e066c5af82950526024a015c04b045200aa025cae5169201445c5819900962e14015800b079601fa028cae5001600ac0288b4901422c4c0c083cb07c22dec1bd83870ea9028629e85730eaa088c5d785b080ef0f8c1ed8687059e27c401b807701ee08b203bc51902ae27c402b8cc318da01da028c02b0452012c5c2802b1692002c1e58ae500a22e2c0cc807f87c213e45bd405195ca012c5c28b4900a20bda03bc0370d0e047c0db405196922e4401588a300160f2c0288b1303020f8403b8b7b16560dec1c3807e80ef0734476405180961e2c01588a31442288c661854302aa146401b808319f603fc1d08680809701c4015c04b0056228c0058b8f171614145a483cb00ee2c4c0c6853300a22cac0e488ec80ef00e4664404b914600ac0258ccc80a315b40ee8c330d7500ae5a48101171e2d2457285111146002c1e5803707ba2dec01a805117160664177837b0d4e1ac41c382bb058e11bc2c68b910ada2cac10e8ab10bee00aa028cae5006a2e3c5a485110a9e164c589818105de0dec1b586a70d6211b415d82c719662e4408a840300ce287c043821d1562078c0278bc900a205ac29c83970dee1c44146828b16e210a45a7407187be002a025c09700170284005804b03a604ac038404b845201c403b8b85169200dc025809901060bda025c07100ee2e145728b49006e07340488b2b00962e2c0cc8103070e04345bd835b03aa148c1c68195025a2c4a0cac19903ba048a096c15500ae2ec407781268247142c29985bb0e5a1cbc15d86a902de00045cb4103833224945bd838f0219012e0e68b2b006e28845118c8516f6040c5c8804b07420ecc096819502be2d7c3058122825b012c1c38c85021a2dea081c0371442288c081838707420ecc086819503022d7c5898c3102470154233410d88220dea081c03700fe0604015407f98961a9c5e7867d19f62ac203bcae5169200dc2c284cd0806010c5c58199021a138404c8b2b00fe020c03b8ab11722077c60184250b4a28c41c38102821b13340218b8b0332100c2c281cd165601dc5c88c53084a2ac41c383a503be0204081cb7b189604341bd86a709561d3c5e7871f03621bfc2b883d480ef010c5c5850b033201dc1c383a519422dec39786a9189501de0f080431716066420e892507ce2dec5d2876b189501c61148071170a031c53c407194f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2022c51107960f742c68a4b1679007e014800114a2014c01b8b43168a2b3c2888959167a052c358871717ea0e1c1d88ca11681000600580af003e0004020c0cb15b90006005801f005202fc00080411702030c5574041801600a400f80bf0002307c02080cb0a2204245848aa9009e012c0a582ef16e600c4642806680832dfc0618aac800300dc3c58707010e055c064805300022e345c08041161e01145bc8c85171233ec1c383a90246076c1e980b30ed21dc43b684a3011e117c384807f068626c2022c0b701c101065c0821501bd000601b87070f1601040228c85016200045c38b0d024602de1c38bf4816307940658b08800314442b58c8501fe014c043815700960bbc000803100ce02dc10c80cf01620f9c2d687430e2a0a143648c9705c62c12067c0ad01aa270455a8abf070e048a05bc0cf12cd019e5be8b09157a09041fc85fb1705011602280cb16fd011605b8045160e2dcc0f280670432033e5cc80d0808b14440a583cf01c62c22020c78b0e0e31b45cc80ef03ce011406e8517029601043588b7f170e1c5c1c78ca0808b1c1c043802d1732085401b815700a6009c0838045019e2d9a083c707010e00b45cc8157006e31b410a8053004e2ec42f0801106aa041c086852d022a0a6c3a5812507f2094413a807f0ca226c208ac03701aa01d455c838702b504365ac8341099e26b2083cb7d16ce2d5c14d85ff06821d2c4d783f906e903be10a88f281bb08540678b72808314442b5814b0d620b1c38b80410b160f3c06e8b7c817f007c0148a6f017e030c51340bf8052002c00f8a7314ea02fc5208707042a29bc06fcb99019d011610a805d02ae0a6c14a874b02fe03bc02240d1882225c2067c765107623ca063c38f01c102fe28881e50096057200fc00b015e007a05bc0410e6e1cec15d86ab02960bbc583800103ca325a00fc0b7003e02fc557401f801600a405b8a750e0e00dc571801f161e2fd41c383b1074a2e245bc80d10b7502de0058011016e031c05f8a90818f02dc0148a35140628140058707003e2b1c0f280cf0432193456c40b7801600a405b80c7020e0424288804b01bd04260f281e91525037e0a584a901be0e941b78c73084903fe29685371615031e38380c701fe041e05f8aac81ff025404381570a2203fc0ed804b0296037c254805712b103fe28880ff02960bbc01888f303d2289c5538a8f00ae0e941ad80ef06dd03fe2b586b1058e1c5c2c588f303d22aac06ec52d0cb6154a063c3ed018e037407f8aad16ee040664f85d3029503fe0f283ed0a22012c0a580df817e2a9a06ecb071526052c0f486a90d960d0c11d40c787da164c5368a27029607a435486cb05c608ec53583410426334452d40b7801600a43838157019202dc50d8a73018e2c340f280cf043219345b540cf80a60254043815707a602cc3e483f3004e04640678417097a2652063c05314361c1c0438215005a164c0598b8707e6142c06784bd024a10945608387074a00c46508c6505a102de0058707005202542b58511003e031c0ed821900ce0d8406e804b05de000405b8c9680cf144403340c78e0e007c2888095018e12f40928425070e03fc06f8b0b01a6037207fc51107da0ec45598a4105a2038e0f2804a818f1c1c00f8095018e037406fc1e511e503765838a41074a2fd2063c5110ad61c1c0ab80c9010e052c35386b10d520aec16386cb0082162c1e88633018e283452083d3022201fc128401f810e0854016805d003d033e088815704a2049c07482cf09120352064c56f13e901fe074807e80cf019c025814b05de2d9400082e3040e325a025c56b0d621aa416386cb0095019e58380671609031e0f2816d0e7e08ea05ec4c305a902ee05d8b3e815f025c0084029805203141e58acf16862d142b585110ef2089a020c511196500b610a89968053002c01480c5159e2d0c5a28b410a22129c11386330d622d1c38b8ca1070e0e4c21c8b3c803f007c0bb825911f900a60058029005a00440268707035602bc59f8acf16862d141138511094e1abc35886330c2a1a2c1638b47089232cc28d8b3d0082262412283f9070e1d0455b898508221d34307865b13cd02be05785a90d6a1aa40648add044e2dfa016c00b00521c1c0168af1167e31b405dc0bd153100b6014802d0173032405d8aa8815f03245c0402d801600a4383802d01922c22016c78b010e055c2a1821500ba19fc05782591732024c4104029801600a40628b450a6e2d0c2b583ed167a0d645678511005a059c0a6870701720b44253817116661a9c356863305060a1c08d84e30d2a2d1c59785bd04d20b3455b825b020e033c06e40b987da03145678b3d16862d1401682d10a220d642b586ad0d62098c2538695058e16f431880510a36183c2f382730866038c55b40b78d6a0aec38d86c90097162c32f823a8053002c0258028814302e454c4093985202065f2870880ff18c432d88210e7a20b2033c14b06e60b8a028cb43168a2d1c2b586330b15012e3838c6d018a2bc2015c0bb152100a605c80c51531002e0148229009600ac014800b1442288c57280511122019c53c83651626061c5c5851908b21d540af83b30c16119c038c03700a9019e572857300ce06143d08109162614f433d8baf0b690146014804b0056002c03f8a7900a201c459583651626) (ReplayFast.packedGroup 6 0x3c454981eb152d03c60fb81f115d903be07b80b881d32a9458281ed1641038e5668ac703da2a42069c0d3013903865398a750a1a29c206fc0df15be28d40d38ad281bf037c0cd819d14e1037e5ac819f14b503765f680b881a706440c38ad2819f033c0cf8a75144e07f453540cf95c62a440fe8ad881731a7405c8187032628d2063c495094a02665ee8098818b293433e8a26817b293453a81f5144d02e656f8a71030a2c2a043c0b9010e2c3c0f58b2881732c845b681ef160902765858ac7033a2bea043c1f903e62bb2040c56b0b1614342888ade805f00bc5878aed03ea2a4a03acb81164607d40f78aa90cf62c22017c02f0de607bc557402f965207ec54b402d8c4a30a466e402996660d3c0c8822115e100060008255001602f4000c0290016000401689ef018e00b44f78b43017203145a0402d93de1c1c016802e80630614528402f805e0bd4027402f8e0e15fc40040298002002c0178031098a191c2bd82f50e0e200410d835304ea033c2ec84c505ea1c1c3c480950c8e15ec40082170436021c09981570c4a126401480cb0f5623f40408075067a16bc44a8aa5013a2422014ccdd0c1e00a43ee40cf898a191c2bd82f510021c1c10b821b026609d41a989ef019e032c47e8663122d033e29e85b109aa1572065c0cb0302063456f40cb958e0664585402f801602bc017404d97aa15a416085df06e900be005804d0e7a00ba058c6010c310136000800b009a02c41a98225009e023c02240b98a3e001a026c0cb017202c4027835506a62e641378165057a0134178803306ad032e38386c10a7a013c047802b0e910326265848e817f1da45da40b98392320a03ac769027101361fb8bcb04b203a41aa835306ae31a40298271046a2fac1378047009900ce0198a9703ba2a4a02cc22506a500ce0ef8782805b086c1a94005817200b2000c03300b212e40058001000a2e6c0188bab168601d44184059801602fc02c40bd95d2208202cc033000a002c000805904ea14a401f80970ad101665a189ef06aa02f45a08bbf00b100ce00580330e7a02fe574802e80a31f7433287f2805f2084160802e806700145a1800b000200cc5a080c900ea014459986430bfe032c48b4075977e2d1c65b8075017e032e2ff89af0562222a064cb4313de0314063c05106a903165df8cb7168d02fe1388b32806700cc5f9856480670014000851f00162d0c05f826f006609c41b88b3c817f0d544f7405984e22d1a019c26f156e143c019827104ba2d1c02c8b2e800b002c0578004817b025c5ea40b7996a25e2059c9190cba2442058c5030ca900a619e87e8800b0014000803f0c06023c03980f7198a00a4227408f97e601ea03fc6dd0bde1864229854c80eb246447e8669122d00c624c827504f229f2017c35510410016018800100160014017804b14e20634520404b834a062c585402f801600040188005007e00bc02380f1060a11143a0804e805f00bc5208a6d0312296c138826f04ba012c53b8a2b08f6295a017c18b03422c345838afb005e143c138826f04ba2c4455a8af900b310d4319833a80a309c413a404187e232bc4ba4005807e180c02080c5149a29cc53a8a71148200140f785050ada14b435d82c70e2e14343348552809f334c32d8c948083010428f827104de0f9413a8371009b0314515804b14ee29b421a890e808300fc3018041009a0314002404d868208dc52d8b5b15f62d64282804d0cc60902020c355008100165268a751482077411d86cd0d920a145e78004808300fc30188fd0682296c5ae8b5b15f62c7c2b581e50a6e1aec32f8161058e162c2c7850f080e2d540788b56806300c4000800b00820112025ca730c6629da020c03f0c06020c025862f04720d4c01f808304e209d4317805d02a61f744d880270082039412e874b05a60c3a025c3550096013c53881a116b1013e0d281a314b5012e21582390fb900c6000800b0062011606284a8806300c4138862f04ea2464020833d06a623f2020cb6f0c662daa018c35511fa0cf41a0823716a6087c47940298f3a07840ef8aae8003002c383800100522b3c020804b008a2bc463d818316822ccc0188b3f0a6a030454c40319422284c04b8030809700a40258b3f00822d0c5a2856b159e00040228af118f62d046428b3d006a0f3c338404b808200a4000804515e231ec63f8b40808b307c020c02914a2002c0148707159e00040c28af1033e2d0463680a08063021c01b80bd0986015461683d90b220ec402c805308ce08b430582cf037d00a60008029006201145638c7b15be01045488c7f01862b72020c0530b220102022cc1f005100c60008199030214d460f8a93161631fc0618b08805b289c0618a6e805700ac51a81a515bd00ae0cc819714e100a6014802d005628d2016c0290002065c25440298002007c0058707010e08540168d2700ba05ec07e84ef03820cc45cf401f84fe065c0c08a4080030004005802914a2004400f8b3f012e2d0c56780311682321459e83cf120900c65a18b450a2214b40638b3d00621cbc35f8ca1168e0e1c21c403196861444354871b05de014401883f9156d007e014800114a200dc5a18b450ad62b3c022801f1532012c5a0804f00ae2bc40fd856302460f9c033c387083d013e288895900ea2cf41c380d280970fb42c98b3d0202)) (q (ReplayFast.packedGroup 6 0x1fe2d1852113f101de1608cf480c301fc1ba402f800208a4000805b00c233940174061805e016c00081c70af21a5c28c85a10d0e1d4c26088ef022e09b41a8402f800200bc0e6805a809b0134410841101d100be4f7802f0002146402d80af09e6033c1248cad0a3215e42d18d03142201da017c10900c2007c017800100b602cc063c5190af21a1c0e687530c52168c1a784c1018d0426030801f019d03765f28638815f20842bc81570b4602740288ba280c300bc000851900b615e40ab81c70bfa1a5c2d087bd013a14042ad854102120184000805b0133071c1218099040202bc06e410980b600042bc802f038e14642d086970982033c086860f0c8a18a42e6402f805e007c09a402f809e000402d81c70af21a5c26089ef0d0e0f7c1f088ef0d42159409a8541005d02063d585ee80f300e403c404b81022bc4040804b148104060808b0b03462bea080c189031a2d6202dc05b018708a400040878fa6021c24a84a30d0902762ea833e810f168c03ac5770fa5016e0618075000202744798033010e0404041805b026a0424059883b00221eac3d4859d0b2e166c3b285ef023e108430384248213282c0f28a1c813b042403a809c818701d400081d30486042404ec1350582042403a81db013902be48887651922104c4f28900813b0d4420b8c8c80eb027400f8037006232b400080550236030c03a80af1416060450140c38062007c65684f50b860454065856f13fa030c508411b821202741aa41158d6e15941d989de8207102c65d40bb8cc2222a04ec1090002074c04e80bb0b821c8c1ef84ef0d6e045404c40bb8002074c04e85190212048404c81030a6a1ef405d811b099e048c1f1859500f6121c2ad87f10dba3422091c1d30255027605c8103013904860e98cff0aca1adc62783df06fe00bc08ac1030a6a046c0608a931522060c550402f805e04341db834508ae133c2408c4c8213033c062801f02122084000810713dd04260298cc500662652083c031003e00dc2c880cb00ea11a468184110b3a013203ac031003e32b45088af1159e02bc03a410195e22c640f78b4481972cfc3eb8b088063032c5788c7b1681007e018801f15e103be0e9823e81d327bc08a804d081e13144dd855b01c71b7439c40dd96ce19345c040d182022a4a067c8fd0cca244205dc51908b202ea063c60f0c89031600081d3049102ee02183b100c30f5c03040b18a8631da015c02b159e29440cf8b40800b001405d8a5080f301e405840bd899e03fa050c1bd06a501162ac8045014100ce0198aee814f182430680a6815f182c3088055014f1c9403d40818da206340c58a7080eb060c0c08b328063007c0188ace80c31004211404d934e19944e2403f81d223ca016c619090e01ea005c1411031001e44688850cce222a000c00b015e001c01f8001039e002c2238275049201340274009857a037a003c075000e02042a380cf00020d940048421084a04240058cbf02f601840168c05057e17cc3b680b3140627d40cd8a16810301d40008009084213242128109000e05541218091012a03743e987bd093a034460285270be60a7a03ac00100121084212837d0212001c11e820b04121f4c05380c68013000400580070212048403a854706ca033c0408223197e0024049c2bf01be02ca040c0010016001c084812100ea151c067804e80eb038c000800b000e04240908243012202540e280dd183e0004005808100ea02dc06280b280eb002c05b80b3017a01d403482e681031e2c31884c504ea191c2ed85d90126128c12283ff077227040408b7281c71e2c000800b000e042409080d18002090c04880dd183e002c068804e81bb32e412c865281a3002c0008cbd012604d4062c0c5068a037a049c1550a86024a067c4c501b9001e07781090002033c003834901a210941d880d281a303bc0848001019e071404a812301a2113c07b80e881a3071404a83450236034407b811b020e038c0c180c11525034606889668237346c5ab40ef8212000406783490212026400340dd8c8e15ec2d940098a7a16dc2d984e70afa213c00440cf8246090c000409985820432017c0cf14dd001e003802d809e002a003c00105ea131432386270b9a128c24d849f093209d4084800b005e00b465e8421084a0df4005824301de024404a83ad185213d43508747000e14fc08d87d2805b002c11e8cd9005a037409a402d847a30346038421084a0df4262802d014e0262017c00105ea131432386270b9a04240058123197a00bc077c243012a049409a80ef01d104961a2809d069100be2518c29048615940038771010e00bc1a28c1b021a0d22091c0010212002c090c23d0021047e5848b2303de2e0208dc0c90cf104563f886650fb50426005882115d20422086c10d191e2bea086c10d030a063c569410d946a060c52d410993de002a069c2c1013b02740698b5903062b7a070cad3030a2bea067cadd030a2c22062c0cf17122aac0fe8b68810303140708081171a2e1c5708b27155a0e4c0cf81f511e102062878080818b1cdc39d8bcf0d5603140848acd164a067c0a5410982121c3c571867d152104265c4867d155503160628a74810302045d38b2881e304245ba839514d903a607880e882130e3c1c88a70820f1e7c57d41019556061c54840ff96fa2b740cf8a6e81e3) (q (ReplayFast.packedGroup 6 0x197405a881b015a212205ac65d0282202c67c80ad063a0e6440a40b380fa21ca058c0f5063e28b454440af81ae0c743bd8256815b03d44198a88814f035c18e86d70eea112a051ca0f02f10286031809710e1008e011840c813b18a458b40718bba2b14160807105f6074412140998cc22392049c403076901860ac815300c1016612d8058808b0cb4022408d805609e466f408b82b213b40a984ff0bce0182043c0d70fa1020642b83111091006e00d888a80ff12c407c40798056162203bc02b0791010e157804280770ac401d40758cda1e1a038c02b05010186015827c80bb00ac5b0405b80560a3a02cc02b04f5015e04f83ee80a702b400180a280a332e40bb80fb0df1013618e8846800300045a4404b8cb2000200ec8e50cb6239a00dc65b1119003e259800e802f012c447400d801a00745a8400d96a2005c006801b00a602fa025c81d00c621da01dc2b30556260a015c2f9007600aa022c1190ef9010e2f58be6807f01a452e402d805a110a01dc3030c9d00c6018888a807304fc40c40378b5621e2019c13f02862062018c81900c621ca017c8e700c62732016c4b707ba169a015c3031269004e0a18836801f12d44e1400985660a9a002c06900da21b2000c00f000a004c1048247001e00140098009041232ac2a58a0f06ca00040158c1b07f61294375402b841202d4329808d07f500060078005002600241048029009e0004121859d026a0174507802d19560a2433d8421084a0ebc2fa82bd005500b607e8d0500e500ae50c8a03033a285a004c00f00260014000820901de0024061800f000a004c104867b1972024c027400981860014009800f041219ec65c802b001204d2015c00f0026001433d87868027004c29a80048027003c002801300ba28240168001045200ba009c02d104200b44f780310be6003c0b98001045200b40aa80cf005627dc28c8561090e004c14b860f1a020372009c00f006205cc0008229005a033c01585190ac2121c2f981550c2e19040098597002100c60008229001e0014016805d198e00be01580ce805b003c00283550c5e0d4a014ccab0a92015c5048a0f057e00b2002c00f183e00140008d1900890016000802f03a609240078c1f005e08f4007820b000a000401485a507b60f7c1ff8001047a16941ef83e1077208a405980ff136e00ea014c005000208a4014813500620f841ef83b9007d00c60178005000208a4014813501be08f400782bd0e1633640be402f801e307c02240298f0e00160008519001e150c0aa85610d6e121c002820b0f7a00bc12488210b2e00a45d085ef0062038c2178293006500be000800f0a861adc01c8001000a08f401b85a5001e150c35b85190ac200bc1f08475065210fa017c001000a08f401b802e80730ca46614037801e00141058543000208f40aa87bd0d6e02745d18cd90652331a002c001001e150c35b8155006e010c4108039183e001201cc7bd07be021c3e985970071010e2a186b70a32158424381550ae610b464c85b100a217bc410876d08ca00c201bc001001e150c35b8bc11986001400780010a32150c35b8bc1008600dc1ef80750b3d00de2a186b71782010c663801d07be031c66c80370455010e663801d0a861adc28c8561090e05542b9842d193217bc621403f81fe02f401dc0f1137500e636e87c4806f165c2cd81550a86158405880311742038c24385ef052a10bc019c493188500c60aa8543003f1584243801e805317bc36e8028805f0f7c2d2401f8dba1d82009c82100a2038a007c001005e15cc007803b0026007c0188033006e014c03c82c10be233ac1a74037800200bc007803b0026007c019804b007d00c600f80130076003c0178001006600c429a80b30002329400089110f5200dc12789010602104c5be8a6f07262dca01bc573090e11841de8545007100ce02c8676803f004c01d800f0002030c0678821003e014c083402997ca171c5d04013801e00dc009803f0002010c00980370076003c01782c10f0e00a41628033016d010e00980370076003c018803f8f0e02ca01cc0810c261eac36e4013800200bc2b9800f0076326429e85b10eaa0df45d785190b3e011428c804300720ff424a849d0946038c322801300aa029a01bc03b0002033c01b80010452000401785730a7a16c43aa8baf0a32033c01d801f008600e402680ca807700bc0008573007e08442d985b7070633c402d800f048e090c030803b01720d2201dc07b01ee121c01d83b4807f00040178573001e016c062806101a601c40e38125047a00fa038c001001e016c062802f0ae6018406982430e063232030c52503a21e1c2d0405b800200bc2b985190cee14f43aa85b113ca074c601400f800200bc0af8135001e00de1148030801f04d40af81d30486084411480b9006e034406087e507be003a014c10100522d0201cc35d06be1faa017c00100b60734038802f0002016c2bc80390116028201cc753045a27c2017c02f00e2000402d857902ae27bc410805100c2208400080cf0062012c0e5803904d501c602d8001038e15e40578071009e01dc2d040718186000402d81c7048602bc2fe87bd005e15e40ab868700fe16641ef84c1078a23bc03880990bde1b7406c807a80e3080409a80b90fca01c408186f9189902be02d8001038e0922030ccf500c1) (ReplayFast.packedGroup 6 0xc7402840b9812e0ce405c40b5828a203417e80010ce628e41a8823d06920cdc05e82ad016900a601489f30a4d028e32d8976813b038452d4055862a0c5c4ab4043863a0c544ad4015863a0c7c453400780560cdc1a640018582001c04e8c5701b60bf404a8091012e096400a82a300aa2fac139825f04de028c13a81d30d0e1a941838417065a000453087b317e6023c22b8c25083e2ed465c87270f521eac34940018712221441d8001019e010c4cf89910fee1fd40b480bf19722baa067c135019e23ea021c069131e03cc0b4810b1842010a067cb3105922c72051c09d00aa001c04a84c50122315c1a3866f01a212045b180a30f4a1da202ac145099a027412c800718ae09cc17e8095012e005419c8025019e034413a81d30d4a0c1c20b832d016620a402a885681a3001c62b826f01ca09cc17e8095098a02441a3834b0c7e2a0c32481d902ae014a067cc5704e613145b18645068e028c3c080d4819712b425589c2813b0b0400382fd012e02740658ced14c21ecc3378483184a023c1b68567063229fc46688d106c62362065c09d11be025c04e809906723114060c07d11a1027604b8007013a33b453087b30cde120c612808f0dc20bf4003836d014204ec036c87310fe21ac0368551194d027604b8141117601fe09d802480a3223c430888910ee17a4330847300a101560b4809d046a0152028c623095a1d7a003c2c105fa005403f84cb012e04440038051097a049c1f5809504de245c25e8259019501460038917000e030402889ea8183013c03f8095000e195c3fd888b0ffa011405789768103221c173808107161dba028c145111d001e03f8111012e132c17e8015000e030425e812707d602540728919097a028c5cc8a4717e6115c20f8bb50ffe02aa003c07f02220bf41518007018212f409380db17d6014448640c1800e246c04b800706720302003c07f0222025c12c84cb05fa005400384bd024e0fac04a826f0197028c5cc8a4717e6115c20f8481176a04dc1a28cb91629028e137834706962a0c06a80f702aa13d43934007800e025c19c804f00fa05144e24007812e0ce400380b280ff0af403f80a2817704ec472407f8fa201fc00a8cd70176031609d8c730cb223ac2e48c37118102ee40c807f18e61964031809710e502de0a0888481470284472407f80fe239403f80a18276222a03fc0a3014202dc473865911b2237c44a881900d2172c25e84db17e6100c2b388cd00fe025c46840b78146029e09d801a81471f4405180a7016e239c46c85cb186d02de40c80a78276029a00bc097002d029e03180a306260a8c04b80170732270a051c0151182018c09d8015012e2162050c14119a901561a38054813b08d40b4809c80ab015457b409d95e609dc65f8cb916362d2c0fa8a9a80ab09dc65f8cb9163a2d340fa8a9c802b005408b809d00aa02841918347150a0bd413482da81430054174862900aa045c13082d680ab045c00a862905d20bcc4fc8347039a0b62020c23512e1009605d8884802b0ba400a8325036a0b4c24b81170ba1005601282e905460104372811d064e2b2422f8a4308ae116c39587e719f212f4050812709d613cc00a87c904de157c05187af0f5a1e8c1cc831d0fa10106012809700820154269889680ab1dfc403872b1052015441140a185d212f408b8127068a071412f85e48083009404b872b0082029c05088e911ba31cc32c802e8143009425e8041012e0ba408b812701b604ec05040a7804a12f4020809705d2045c09380db01420a8c15e8471027622dc456806901e6035c610810a81431cac00b8877111e19645f98c7310de1c044414041804a010405082bd012e1cac67c89c31876196c03188a5014e22ba050c041004a025c3958cf91102270c40a80558cb6018a020c2bd00820ba401284bd022e049c06d872b0546014409d88b51156007405740518bd20aa2020c025012e1cac00d8030804b0ba402083271592316462e8025012a014a012c2c1008209641938051148602dc5f580c3012a13ac27e87a70f9e1e3c3fb87c9004a179c0b4805500d22922020c0c50582010418380a1097e02dc15180c7027602c2063c8e111c60e6446b40b1910e22241cc887c80830b0415e8040815b221c40b806310e1010605084c3016e031c02080b7019d010605b80a105d22f4c1258497008207141a940418546196440b84c3097e010419080cb016226441cc898a814302dc0508323012e181416080c7015a033e09d88a711c2034c47140c79236031a056c81701b60a8c0208cf91112221c32d80ad019e2642050c2bd014101064b9804112c90286050860505820342051c0a30e4e27fc02a874500e5034606d8097016e0ba41518cf904be0b4c0e283530cb2031c62080d1114e2384069c0a71161034662280cf8bd2018c61c89c2814302dc06782bf1112205c443865b0141033e05b82a3058233e44228889102e214c443887d06360e62065c9c900c627aa063c13d112502de05b80c5864a0ba40da84970bca097c30240b7816e03140a28799018503160a280b7058209641518beb01861f243c68785063a0e643cb40c3812a290c231845b08ae117c17483271592024406440b7857a02da060c07d120902de0a280b7017b050440e40b78582051405b40b98cce02ca05bc2a3101a02d40a08806816b)))) (q (q (ReplayFast.packedGroup 6 0x339a00dc09911bd003e0e8800e802f2f94637400f949e01e2006c00305fe0004007800d0cd619b41a8801700360cac46f401b8002000c17f800d0cda0d5411e866b002e25c4022800f0036205c4588069055605a405a4017801a005c00dc00305fe00043368351064e1ee41aa823d0bba2b14038807500c202342cd859700f213c427e801e802f003c66a400d801e00040018017098a003400d84c70c8629843d9866f09b20d24228845508ae0e7403d800514d22a340ce81cf1475006e04887f711c21fd412c809718ae02c406a8991138e025402383070bda1c3434989d4801b000c262801700020034263864314c21ecc3378ced09b20d24228845508ae0e7404b807b06de01b401f82b70cae0052006c3390019005e00780170162006a00bc01d0006315c00b80290062025404b8259012200ba018c7c9008d00be0a28797099a217c3ca887510ae188c05f84ad010a020443d838901ce0292014c097099a0ce40a280b2803b003c00dc01b028a206a00dc4cd0672025c06040178d06030a007c0030252003c3358d06801f02840318097027621ca006c0970019000e0018259001e1cac00e80170006096400d88e6802f000c007872b04b2005c00ec0a70039005e000800f00060bf416e8259097a1cac00d8819012e00a41a488e5056e22a4468805711aa33dc00b402980060964007872b00020bf416e80950036025c1a6830711ca12f422587730aae00a467b88d1119a13a426888d8805322a4468805711a9006e09d800f00061cac12c80970061005e2b2807b0029003e007800304b2237c0a2800f0006096440c400f827602da006c07d1389001e14e887e80071f44000800f05fa001c0588017111a000c32c8bf305d601141a88307082e01444df4003801e001c04b80b1097a0bf404a80170222049c048872b0006200c402897b139e02fc18e85ed0e1a01044ed40038002003c0038097016212f417e8095002e2234088812701220abc001800d17d60dbc00d806b14be27341b189e2803717ac3f189b50fc2258c05f8029008226e2001c5eb05fa12f408881270162025c67b8003139a006c01489d88037105c3e680d4802f001c058800f00021cac17e80170cb2028c6088045011e006c22b8169055601a45da8cb9147d005e17e800f097a001c088812701b602c404b872b098e005c017804317d6272c03783eb008e0c7412b89bd0dbe2782023c4170f960352021c02f097a02c43958cf70bda010c4bb802913ad010e3958097016225a40578906805f0bf425e8111024e036c04a80b1012e02442f582af18722fac4e187ef005e1fb405f804181ca0292017c96f00ae274200bc00f0e56222c17e800f097a001c088812701b602c4026829d17d621fa003c001001e1cac26382fd000e19645cc8c1117e60114047845108aa115c1ce80410035001e003800f0e56005c61f8007012e00ba014c31d0e19005e003800f0e56005a003c001001e1cac26382fd0052001c32c8b9918222fcc022808f08a2115422b839d00830aac00ac06914c604ec2b34007801e00a439580bb000e003c01480010e560abc09d856500f6159c15a8a62800f003c014872b017600a4157800701b610f409d80ed11b1001e000800f0052025c25e8cf7002a120c00182fd0122001a00ac2af097a181406d843d01da270c03188d8800f1cac0938113012a017403b8c0b0702073c0e48007018a01dc0238014807f0bf40008bf3009e0112014c00f0e56006c00780970e5600c200ac05909e213dc09785b1198a0eea007c7d100b627a402d801505fa000404580a90996025c0588445012a01bc021803f082e24442f6800f01e60aac02080af0e6a05a40348659009618dc31a86d50db21b6c4ee89c50aae1af42138471086e06a438983610572153c1bb8487012600a201fc2fd0002120402a80fb055601cc01f406f80020bac32c806e8053121c0148afd160228fc210839f19ea167c3b380f7078d02d65818a0f14d102b60798d228153016c46f813b0117221402dc14500b600540458097016211144258799175a032c441831d018617b423589a3118e2732045c0bd00b7050400a844519aa051402d406f81620bf419380c300aa02bc3e4405b8162025c30f85ed0cba12bc173806f00b60c5462f846b10fd01be3c980c280b717b4421885b063a043a02ac0010ead0146155806f02d201ec52e8a3f04ee20e465c8a24809f0aac03487ba808b00041a48354802b00545f58c45002a2fac56d80b5189202d400a82fd0002013c02888e300aa0c1c022405588961dd4076805a80a304ec027c0b5015101160008834802b013c0288015132227ac4438c45016225cc0578912802b014400a808b016201144be89931316214c02a810507310116058808b008a0abc0798043015a25d44d086a30eea1b5c39a891481630bf4000823d1a1d02b61578043073225b4057890a8117000433982ea808b0254000808b0f1e030c022804301620ab4412401580a23124000805101520054157813b018e18b41b44015855e005409d80c68153025c0564051871200040458051065e02a40a28095012e215c3cb838b10ea0114061841110920c7462f885e81533114028c0b5028a025c06580950002022c028878510a201140618411108202a44264051812a025c000808b01721e6402280c31096) (ReplayFast.packedGroup 5 0x21cc000886706120b0c08887910046003c00a803d004e211c19a800b01fa04c40418013111617a435986630e1a223400cc01710f1004e01181110f22003c00a82c30002009c19a80fd0262020c01e84bd0056132c433866b0be61214446875905be18f400c80130036017c0188a1d08cd0066218801907ea007a013c023001e00f43c88011003a0394029402580020092005c0270016008c000887f0b06002c011800110ce1e4443f85f30066003c07e8bb501ce03ac0418bbb00be004a013c87f00162f34011400b80160964012c14910cd000e04a8002804700043154021880e1c34226848a800b0014052401f800a032200ec005017d006e00280aa802f00143494015800a0352009c005004d00460488002801f12f40158c54801b025c00140058f261f1c000c00100070f34008894d0042051c001800d0b9612cc00280db0bd230242024005929a00ac25e81270222099c44f4003929a193c49a872b107a253432789350e5622840028003084e253432789350e561f0c3e0800f028e12f4015801102221bac3f38127107a249c49880db007a1a7c5f0837706f21dcc07289450aae02942ba8bb712810016002894c801f25343278935028e1cac23b8479107900360018005828e0e1c01640038026000c4a387b70f6a004449a872b028e252c170889b0fce096449688371242302461a4003828a20da000c001001a196467480028003000c00d800f001a196417f8001060a190c5cc8c1117e608c40228351012e100c22b836f000a005412c8417176a00a404d80cd0d1e1b4c043401580060bfc006865900360004321801f0bc6175c5f9856500f6304422b845508a6025425d8091047a2e6400e80150046022459b8027002e05d40328bcb0a99006e006865900060bfc0008305005e096462b801b008a0d443e880db02d20c1c0128389015a03cc155869b0da60a42017c00f1889006e001800d0cb20bfc0008cbd082e18ea00ac00d0cb2000c17f80010fa9003e006865900060bfc318800106720c140078b9918222fcc321804506a2025c22b836f0aca01ec11e8029056e005412c8417176a074c0e78cb919e20a84517809d05ca1f443738169058e143457f4015856e159400a400f8006003432c8305098a00bc00e82ff0c62000419c804b00360b9412c80970dc60d540228095001e074c0e7848d0d56009415b8069006a01cc07b8d10806b28cc52f8a65006a3302007c00f04e900be006865900060bfc0008129005e0c145f98045012e0dbc2b2807b00520adc00a4031806e211a017c07f001900a603d856500da222a00fc1d304e9007600686590006131417682ff0002)) (q (ReplayFast.packedGroup 4 0x6c33584850eba00bc12b87730eee155c382803b006a20ac00f8409006100ee2f6802b001e036c01b8013060e1c34018803d0aea1114013401b8056196401b801b001a00d43868017006100ce203803a803f106c00f402b800e00cc09d802a807b106400f403b878216ac2dc809f17bd00e619980128013120c00f40018002002201bc0010fb500d600089a6806300044d4402f800226c2016c00112bd00ae00088ca805300044d74027800226aa012c0011331007e00f8143000d007e00089a48037000433a4019828a008a00bc0110006005a00ac023028a001a009c015001d002600482a5054e00ec434400b80a60072003c00110ce00e400088670f220444005885d004a008c372800f0fa200542f68333108e001c446866b0c52222c33180130de221ac00c8879081229ec1864019887620aa009c00110ce002c42e802500461b943e88007111a19ac44586630f22003c00a8333108e0c2c2f6803d10e61c340088018800f00940008867001621743c88023001e005419988470dca1f4418585ed01b612f4318865f107e1d643b9855719f221fc00388730e1a15d443c841910d5001e0128023001e036c00088670016217437287d106161e4400a83330cbe211c41f8cf9000e222c24287770e0a20ac3788879081221aa005c025001a) (q (ReplayFast.packedGroup 2 0xdc01780150026003c183800300220074072800b000a00b4018801b0cb230445cc80670011006e00080250c420082000c02b0dca1f4401b802b003617b400a80131822003c39e8c73060e001c00480db0052000401380f300920a742e489f9005d006e01b802b0cb2001c0a28023002600e4183802d0bda) (ReplayFast.packedGroup 1 0x38143000e0064015800d000a000c01a8001004a00dc007866b0022005c0728029001600c42f480330059001600680350056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19039 : (runProg 6 (evenMask 217) (s19039,get4 s19039 0) p19039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h56 h63 h70 h76 h78 h84 h90 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4716 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1176,Z6304,Z1176,Z1176⟩,Z2048,Z3073⟩,⟨⟨(R u1 Z206 1),(R Z5044 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1359 90),Z6869,(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u107 Z2271 107),Z3326⟩,⟨⟨Z568,(R (R (R Z5386 u56 56) u84 84) u120 120),Z568,Z568⟩,⟨(R u78 Z1561 78),Z7527,(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2521 113),Z3677⟩,⟨⟨Z990,(R (R Z5668 u56 56) u120 120),Z990,Z990⟩,⟨(R u107 Z1819 107),Z7784,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2725 113),(R (R Z4058 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4942 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,Z6598,Z1192,Z1192⟩,(R (R Z2099 u72 72) u120 120),(R u45 Z3115 45)⟩,⟨⟨Z326,(R Z5219 u22 22),Z326,Z326⟩,⟨Z1410,Z7128,Z1410,Z1410⟩,(R u109 Z2324 109),Z3439⟩,⟨⟨(R u109 Z664 109),(R Z5448 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1592 63),Z7597,(R u63 Z1592 63),(R u63 Z1592 63)⟩,(R u113 Z2553 113),Z3760⟩,⟨⟨Z1006,Z5745,Z1006,Z1006⟩,Z1873,(R Z2782 u120 120),Z4244⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4967 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6797,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2202,Z3201⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5264 u56 56) u120 120),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1452 90),Z7261,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u109 Z2363 109),Z3519⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5485 u22 22),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1643,Z7655,Z1643,Z1643⟩,(R u113 Z2604 113),Z3818⟩,⟨⟨Z1094,(R (R Z5819 u56 56) u120 120),Z1094,Z1094⟩,(R u45 Z1892 45),Z2916,(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5010 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1337 90),Z6842,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u107 Z2238 107),(R u63 Z3270 63)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5304,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z7457,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u49 Z2499 49),Z3598⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5555 u56 56) u120 120),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1731,Z7754,Z1731,Z1731⟩,(R (R Z2677 u84 84) u120 120),Z3864⟩,⟨⟨Z1152,(R (R Z5857 u56 56) u120 120),Z1152,Z1152⟩,(R u70 Z1988 70),(R u90 Z2988 90),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4922 u22 22) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1180,Z6356,Z1180,Z1180⟩,(R u8 Z2056 8),Z3080⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5049 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1365,Z6873,Z1365,Z1365⟩,(R u45 Z2299 45),Z3351⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u63 Z1576 63),Z7533,(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u49 Z2525 49),Z3708⟩,⟨⟨Z994,(R (R Z5689 u56 56) u120 120),Z994,Z994⟩,⟨Z1840,Z7788,Z1840,Z1840⟩,Z2751,(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4949 u76 76) u84 84),Z35,Z35⟩,⟨Z1197,Z6742,Z1197,Z1197⟩,(R u45 (R u43 Z2114 43) 45),(R u109 Z3141 109)⟩,⟨⟨Z343,(R (R Z5231 u56 56) u120 120),Z343,Z343⟩,⟨Z1420,Z7139,Z1420,Z1420⟩,(R u109 Z2328 109),Z3489⟩,⟨⟨Z724,(R Z5452 u22 22),Z724,Z724⟩,⟨Z1603,Z7602,Z1603,Z1603⟩,(R u113 Z2557 113),Z3769⟩,⟨⟨Z1014,(R (R Z5770 u56 56) u120 120),Z1014,Z1014⟩,Z1878,(R u63 Z2801 63),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4976 u76 76),Z88,Z88⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6804,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,Z2206,Z3209⟩,⟨⟨(R u8 Z372 8),Z5272,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1471,Z7406,Z1471,Z1471⟩,(R u109 (R u107 Z2419 107) 109),Z3545⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (R Z5495 u22 22) u56 56) u120 120),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1660,Z7659,Z1660,Z1660⟩,(R u113 Z2616 113),Z3830⟩,⟨⟨(R u70 Z1127 70),Z5830,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u109 Z1931 109),Z2946,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5018 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1343 90),Z6847,(R u90 Z1343 90),(R u90 Z1343 90)⟩,Z2242,Z3277⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5310,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1547,Z7480,Z1547,Z1547⟩,(R u113 Z2508 113),Z3613⟩,⟨⟨Z941,Z5563,Z941,Z941⟩,⟨Z1755,Z7771,Z1755,Z1755⟩,Z2681,Z3875⟩,⟨⟨Z1158,(R (R Z5864 u56 56) u120 120),Z1158,Z1158⟩,Z2006,(R u63 (R u43 Z3005 43) 63),(R (R Z4660 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4928 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,Z6458,Z1184,Z1184⟩,(R u8 Z2064 8),Z3098⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5199 u84 84),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1385,Z7073,Z1385,Z1385⟩,(R (R u45 Z2312 45) u47 47),Z3412⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1583,Z7537,Z1583,Z1583⟩,(R u49 Z2529 49),Z3716⟩,⟨⟨Z998,Z5699,Z998,Z998⟩,⟨Z1850,Z7795,Z1850,Z1850⟩,(R Z2759 u22 22),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4957 u22 22) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,Z6781,Z1201,Z1201⟩,(R u109 (R u107 Z2141 107) 109),Z3158⟩,⟨⟨(R Z348 u72 72),Z5253,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1430,Z7144,Z1430,Z1430⟩,(R u45 Z2334 45),Z3496⟩,⟨⟨(R Z772 u80 80),(R Z5461 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1610,Z7642,Z1610,Z1610⟩,(R u49 Z2578 49),Z3795⟩,⟨⟨(R Z1065 u22 22),(R (R Z5784 u56 56) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,Z1882,(R (R Z2834 u120 120) u127 127),(R Z4334 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4994 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1278 u26 26),Z6820,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2226 107),(R u63 (R Z3234 u47 47) 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z5288 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1507,Z7429,Z1507,Z1507⟩,(R Z2456 u47 47),Z3557⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5503 u22 22) u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1674 u80 80),Z7722,(R Z1674 u80 80),(R Z1674 u80 80)⟩,Z2648,Z3845⟩,⟨⟨Z1134,(R (R Z5839 u56 56) u120 120),Z1134,Z1134⟩,Z1960,(R Z2971 u26 26),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z5031 u76 76),Z165,Z165⟩,⟨(R u90 Z1348 90),Z6851,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u43 Z2246 43),Z3309⟩,⟨⟨(R u43 Z519 43),(R Z5331 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z7503,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R u113 Z2512 113),Z3635⟩,⟨⟨Z960,(R (R Z5577 u56 56) u120 120),Z960,Z960⟩,⟨Z1780,Z7775,Z1780,Z1780⟩,(R u49 Z2700 49),Z3881⟩,⟨⟨Z1162,Z5984,Z1162,Z1162⟩,(R Z2021 u47 47),(R u107 Z3033 107),(R (R Z4694 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4933 u56 56) u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1188,Z6582,Z1188,Z1188⟩,Z2080,Z3103⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z5213 u22 22),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1395,Z7109,Z1395,Z1395⟩,(R u109 Z2317 109),Z3420⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1588 63),Z7569,(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u113 Z2549 113),Z3735⟩,⟨⟨Z1002,(R (R Z5713 u56 56) u120 120),Z1002,Z1002⟩,Z1863,Z2777,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4961 u22 22) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1218 8),Z6790,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2177,Z3176⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5259,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1435 u26 26),Z7257,(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u109 Z2357 109),Z3505⟩,⟨⟨Z776,(R (R (R Z5477 u22 22) u56 56) u120 120),Z776,Z776⟩,⟨Z1625,Z7648,Z1625,Z1625⟩,(R u49 Z2590 49),Z3811⟩,⟨⟨Z1089,Z5800,Z1089,Z1089⟩,Z1886,(R (R Z2838 u120 120) u127 127),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5004 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1293,Z6833,Z1293,Z1293⟩,(R u107 Z2232 107),Z3264⟩,⟨⟨Z455,(R (R Z5299 u56 56) u120 120),Z455,Z455⟩,⟨Z1516,Z7453,Z1516,Z1516⟩,(R Z2484 u80 80),Z3577⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7736,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2654 u56 56),Z3859⟩,⟨⟨Z1143,(R (R Z5848 u56 56) u120 120),Z1143,Z1143⟩,(R u70 Z1973 70),Z2983,Z4572⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5038 u56 56) u76 76) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1353 90),Z6855,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2251 43),Z3318⟩,⟨⟨(R u107 Z554 107),(R Z5360 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z7513,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2516 113),Z3653⟩,⟨⟨(R Z984 u84 84),(R (R Z5582 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u43 Z1789 43),Z7779,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2714 113),Z3885⟩,⟨⟨Z1166,Z6006,Z1166,Z1166⟩,Z2041,Z3052,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1177,Z6314,Z1177,Z1177⟩,Z2049,Z3075⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5045 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1360,Z6870,Z1360,Z1360⟩,(R u107 Z2273 107),Z3327⟩,⟨⟨(R u16 Z576 16),(R Z5392 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z7530,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2522,Z3683⟩,⟨⟨Z991,Z5669,Z991,Z991⟩,⟨(R u107 Z1827 107),Z7785,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2726 113),(R (R Z4060 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4944 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z6600,Z1193,Z1193⟩,(R (R Z2100 u72 72) u120 120),(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z340,(R Z5220 u22 22),Z340,Z340⟩,⟨Z1413,Z7134,Z1413,Z1413⟩,(R u109 Z2325 109),Z3463⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5449 u22 22),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1599,Z7599,Z1599,Z1599⟩,(R u113 Z2554 113),Z3762⟩,⟨⟨Z1007,(R (R Z5748 u56 56) u120 120),Z1007,Z1007⟩,Z1875,(R Z2783 u120 120),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4968 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6800,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,Z2203,Z3206⟩,⟨⟨(R u8 Z363 8),Z5268,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1466,Z7264,Z1466,Z1466⟩,(R u109 (R u78 Z2364 78) 109),Z3521⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R (R Z5490 u22 22) u56 56) u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1645 16),Z7656,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u113 Z2605 113),Z3821⟩,⟨⟨Z1122,(R (R Z5824 u56 56) u120 120),Z1122,Z1122⟩,(R u45 Z1899 45),(R u113 Z2921 113),(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5013 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1338 90),Z6843,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u107 Z2239 107),(R u63 Z3271 63)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5305,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1541 u22 22) u26 26),Z7458,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u49 Z2505 49),Z3601⟩,⟨⟨(R u90 Z927 90),Z5557,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1742,Z7759,Z1742,Z1742⟩,(R Z2678 u84 84),Z3866⟩,⟨⟨Z1154,(R (R Z5858 u56 56) u120 120),Z1154,Z1154⟩,(R u70 Z1989 70),(R u90 Z2990 90),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4923 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z6366,Z1181,Z1181⟩,(R u8 Z2058 8),Z3087⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5051 u56 56) u76 76) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,Z6875,Z1374,Z1374⟩,(R u45 Z2300 45),Z3357⟩,⟨⟨Z589,(R Z5403 u84 84),Z589,Z589⟩,⟨(R u63 Z1579 63),Z7534,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u49 Z2526 49),Z3710⟩,⟨⟨Z995,Z5693,Z995,Z995⟩,⟨Z1841,Z7790,Z1841,Z1841⟩,(R (R Z2756 u22 22) u56 56),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4950 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,Z6755,Z1198,Z1198⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3150 109)⟩,⟨⟨Z344,Z5232,Z344,Z344⟩,⟨Z1421,Z7140,Z1421,Z1421⟩,(R u45 Z2330 45),Z3491⟩,⟨⟨(R Z750 u47 47),(R Z5455 u22 22),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1604,Z7604,Z1604,Z1604⟩,(R u113 Z2558 113),Z3774⟩,⟨⟨Z1042,(R (R Z5775 u56 56) u120 120),Z1042,Z1042⟩,Z1879,(R u63 Z2807 63),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4977 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z6808,Z1254,Z1254⟩,(R u43 Z2212 43),Z3210⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z5273 u56 56) u120 120),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1477,Z7408,Z1477,Z1477⟩,(R u109 (R u107 Z2421 107) 109),Z3546⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5496 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,Z7664,Z1669,Z1669⟩,(R u113 Z2617 113),Z3833⟩,⟨⟨Z1128,(R (R Z5832 u56 56) u120 120),Z1128,Z1128⟩,Z1943,Z2958,Z4410⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z5025 u56 56) u76 76) u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1344 90),Z6848,(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u43 Z2243 43),Z3302⟩,⟨⟨(R u78 Z503 78),(R (R Z5321 u22 22) u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1548 78),Z7489,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2509 113),Z3620⟩,⟨⟨Z957,(R (R Z5568 u56 56) u120 120),Z957,Z957⟩,⟨Z1756,Z7772,Z1756,Z1756⟩,(R u49 Z2682 49),Z3876⟩,⟨⟨Z1159,Z5866,Z1159,Z1159⟩,(R Z2017 u47 47),(R u43 Z3009 43),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4929 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1185,Z6460,Z1185,Z1185⟩,(R u8 Z2067 8),Z3099⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z5203 u84 84),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1388,Z7086,Z1388,Z1388⟩,(R u109 Z2313 109),Z3415⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5409 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1584,Z7538,Z1584,Z1584⟩,(R u49 Z2530 49),Z3719⟩,⟨⟨Z999,Z5700,Z999,Z999⟩,⟨Z1853,Z7796,Z1853,Z1853⟩,(R (R Z2760 u22 22) u56 56),(R (R (R Z4108 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4958 u22 22) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,Z6783,Z1206,Z1206⟩,Z2155,Z3169⟩,⟨⟨(R Z349 u72 72),(R (R Z5254 u56 56) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1431,Z7193,Z1431,Z1431⟩,(R u45 Z2335 45),Z3498⟩,⟨⟨(R Z773 u80 80),(R Z5462 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1612,Z7643,Z1612,Z1612⟩,(R u49 Z2579 49),Z3799⟩,⟨⟨Z1068,(R (R Z5792 u56 56) u120 120),Z1068,Z1068⟩,Z1883,(R (R Z2835 u120 120) u127 127),(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4997 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1279 u26 26),Z6823,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2228 107),(R u63 (R Z3235 u47 47) 63)⟩,⟨⟨(R u1 Z414 1),Z5289,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,Z7444,Z1513,Z1513⟩,Z2478,Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5504 u22 22) u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1675 u80 80),Z7733,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R Z2650 u56 56),Z3848⟩,⟨⟨(R u70 Z1137 70),(R (R Z5843 u56 56) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R Z1965 u6 6),(R Z2972 u26 26),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z5032 u56 56) u76 76) u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1349 90),Z6852,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u43 Z2248 43),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1552 90),Z7504,(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u113 Z2513 113),Z3639⟩,⟨⟨Z980,Z5578,Z980,Z980⟩,⟨Z1781,Z7776,Z1781,Z1781⟩,(R u113 Z2708 113),Z3882⟩,⟨⟨Z1163,Z5990,Z1163,Z1163⟩,Z2026,(R u107 Z3035 107),(R (R Z4696 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4934 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1189,Z6588,Z1189,Z1189⟩,Z2086,Z3104⟩,⟨⟨Z300,(R Z5216 u22 22),Z300,Z300⟩,⟨Z1397,Z7110,Z1397,Z1397⟩,(R u109 Z2320 109),Z3432⟩,⟨⟨(R u109 Z659 109),(R Z5415 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,Z7570,Z1589,Z1589⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨Z1003,(R (R Z5739 u56 56) u120 120),Z1003,Z1003⟩,Z1866,Z2778,Z4216⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4962 u22 22) u56 56) u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1223 u22 22) u56 56),Z6792,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,Z2178,Z3179⟩,⟨⟨(R u8 Z359 8),Z5260,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1436 u26 26),Z7258,(R Z1436 u26 26),(R Z1436 u26 26)⟩,(R u109 Z2358 109),Z3506⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5478 u22 22),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1626,Z7652,Z1626,Z1626⟩,(R u49 Z2591 49),Z3813⟩,⟨⟨Z1090,(R (R Z5807 u56 56) u120 120),Z1090,Z1090⟩,Z1887,(R Z2839 u127 127),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5006 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1306,Z6839,Z1306,Z1306⟩,(R u107 Z2234 107),(R u63 Z3265 63)⟩,⟨⟨Z459,Z5300,Z459,Z459⟩,⟨Z1517,Z7454,Z1517,Z1517⟩,(R Z2485 u80 80),Z3579⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5537,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7737,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2662,Z3860⟩,⟨⟨Z1148,Z5850,Z1148,Z1148⟩,(R u70 Z1979 70),Z2984,(R (R Z4574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5039 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1354 90),Z6857,(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u43 Z2252 43),Z3320⟩,⟨⟨(R u107 Z556 107),(R Z5368 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1558 90),Z7522,(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2517 113),Z3654⟩,⟨⟨(R Z985 u84 84),Z5584,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u43 Z1801 43),Z7781,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2718 113),Z3886⟩,⟨⟨Z1167,Z6012,Z1167,Z1167⟩,Z2043,Z3063,(R (R Z4710 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1178,Z6316,Z1178,Z1178⟩,Z2051,Z3076⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1361,Z6871,Z1361,Z1361⟩,(R u107 Z2274 107),Z3328⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5393 u56 56) u84 84) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z7531,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u49 Z2523 49),Z3684⟩,⟨⟨Z992,(R (R Z5676 u56 56) u120 120),Z992,Z992⟩,⟨Z1833,Z7786,Z1833,Z1833⟩,Z2734,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4947 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z6738,Z1194,Z1194⟩,(R (R Z2101 u72 72) u120 120),(R u109 Z3137 109)⟩,⟨⟨Z341,Z5229,Z341,Z341⟩,⟨Z1418,Z7137,Z1418,Z1418⟩,(R u109 Z2326 109),Z3464⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5450 u22 22) u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1600,Z7600,Z1600,Z1600⟩,(R u113 Z2555 113),Z3763⟩,⟨⟨Z1008,(R (R Z5757 u56 56) u120 120),Z1008,Z1008⟩,Z1876,(R Z2784 u120 120),(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4974 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6801,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2204,Z3207⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5269,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1467,Z7399,Z1467,Z1467⟩,(R u109 (R u78 Z2365 78) 109),Z3524⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5491 u22 22),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1656,Z7657,Z1656,Z1656⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨(R u70 Z1124 70),(R (R Z5828 u56 56) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u109 Z1918 109),(R u113 Z2928 113),(R Z4362 u22 22)⟩⟩,⟨⟨⟨Z139,(R Z5016 u76 76),Z139,Z139⟩,⟨(R u90 Z1341 90),Z6844,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2240 107),(R u63 Z3274 63)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5307 u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z7460,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2506 113),Z3602⟩,⟨⟨(R Z932 u84 84),Z5561,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1748,Z7769,Z1748,Z1748⟩,(R (R Z2679 u84 84) u120 120),Z3868⟩,⟨⟨Z1155,Z5860,Z1155,Z1155⟩,Z1990,(R u90 Z2991 90),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4925 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,Z6368,Z1182,Z1182⟩,Z2060,Z3092⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5052 u56 56) u76 76) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1377,Z6877,Z1377,Z1377⟩,(R u45 Z2306 45),Z3388⟩,⟨⟨Z618,(R (R (R Z5404 u56 56) u84 84) u120 120),Z618,Z618⟩,⟨(R u63 Z1581 63),Z7535,(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R u49 Z2527 49),Z3713⟩,⟨⟨Z996,(R (R Z5694 u56 56) u120 120),Z996,Z996⟩,⟨Z1847,Z7791,Z1847,Z1847⟩,(R (R Z2757 u22 22) u56 56),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4954 u22 22) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,Z6758,Z1199,Z1199⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3151 109)⟩,⟨⟨Z346,Z5233,Z346,Z346⟩,⟨Z1422,Z7141,Z1422,Z1422⟩,(R u45 Z2331 45),Z3493⟩,⟨⟨Z764,(R Z5458 u22 22),Z764,Z764⟩,⟨Z1606,Z7622,Z1606,Z1606⟩,(R u49 Z2576 49),Z3793⟩,⟨⟨(R Z1063 u22 22),(R (R Z5779 u56 56) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,Z1880,(R Z2810 u56 56),(R Z4304 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4991 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1275 u26 26),Z6809,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u43 Z2222 43),(R u63 Z3220 63)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R Z5281 u56 56) u120 120),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1503,Z7414,Z1503,Z1503⟩,Z2435,Z3547⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5499 u22 22) u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1672 u80 80),Z7686,(R Z1672 u80 80),(R Z1672 u80 80)⟩,Z2626,Z3842⟩,⟨⟨(R u70 Z1131 70),(R (R Z5833 u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z1949,(R Z2968 u26 26),Z4414⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5026 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1346 90),Z6849,(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u43 Z2244 43),Z3303⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R (R Z5323 u22 22) u56 56) u84 84) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1549,Z7492,Z1549,Z1549⟩,(R u113 Z2510 113),Z3632⟩,⟨⟨Z958,Z5572,Z958,Z958⟩,⟨Z1778,Z7773,Z1778,Z1778⟩,(R u49 Z2688 49),Z3878⟩,⟨⟨Z1160,(R (R Z5869 u56 56) u120 120),Z1160,Z1160⟩,(R Z2018 u47 47),(R u63 (R u43 Z3018 43) 63),(R (R Z4678 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4931 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z6476,Z1186,Z1186⟩,Z2076,Z3100⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1391,Z7092,Z1391,Z1391⟩,(R u109 Z2315 109),Z3417⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5410 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1585 63),Z7552,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u49 Z2531 49),Z3721⟩,⟨⟨Z1000,(R (R Z5702 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1856,Z7826,Z1856,Z1856⟩,Z2768,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4959 u22 22) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1207 8),Z6784,(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2175,Z3171⟩,⟨⟨(R Z350 u72 72),Z5255,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1432,Z7206,Z1432,Z1432⟩,(R u45 Z2337 45),Z3500⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5469 u22 22) u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1620 u127 127),Z7645,(R Z1620 u127 127),(R Z1620 u127 127)⟩,(R u49 Z2587 49),Z3800⟩,⟨⟨Z1070,Z5794,Z1070,Z1070⟩,Z1884,(R Z2836 u120 120),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4998 u56 56) u76 76) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1281 90),Z6824,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u107 Z2229 107),(R u63 (R Z3236 u47 47) 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5294 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1514,Z7448,Z1514,Z1514⟩,Z2482,Z3574⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5506 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1677 u80 80),Z7734,(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R Z2651 u56 56),Z3854⟩,⟨⟨(R u70 Z1138 70),Z5844,(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R Z1967 u6 6),Z2973,Z4536⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5033 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1350 90),Z6853,(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u43 Z2249 43),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u43 Z531 43),(R Z5353 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1555 78),Z7507,(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u113 Z2514 113),Z3641⟩,⟨⟨Z982,Z5579,Z982,Z982⟩,⟨Z1782,Z7777,Z1782,Z1782⟩,(R u113 Z2712 113),Z3883⟩,⟨⟨Z1164,Z5994,Z1164,Z1164⟩,Z2029,(R u107 Z3045 107),Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4935 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1190,Z6590,Z1190,Z1190⟩,(R Z2097 u72 72),Z3105⟩,⟨⟨(R u8 Z309 8),(R Z5217 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1407,Z7117,Z1407,Z1407⟩,(R u109 Z2322 109),Z3433⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5427 u22 22) u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 Z1590 63),Z7577,(R u63 Z1590 63),(R u63 Z1590 63)⟩,(R u113 Z2551 113),Z3758⟩,⟨⟨Z1004,(R (R Z5743 u56 56) u120 120),Z1004,Z1004⟩,Z1869,Z2780,Z4236⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4963 u22 22) u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1229,Z6794,Z1229,Z1229⟩,Z2179,Z3181⟩,⟨⟨(R u8 Z360 8),Z5262,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1440 90),Z7259,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 (R u78 Z2359 78) 109),Z3512⟩,⟨⟨(R u16 Z783 16),(R Z5479 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1634,Z7653,Z1634,Z1634⟩,(R u113 Z2602 113),Z3814⟩,⟨⟨Z1091,(R (R Z5811 u56 56) u120 120),Z1091,Z1091⟩,Z1888,Z2893,(R (R (R Z4354 u22 22) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5008 u56 56) u76 76) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1335 90),Z6840,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2235 107),(R u63 Z3267 63)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5301,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1519,Z7455,Z1519,Z1519⟩,(R u49 Z2490 49),Z3582⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5538 u56 56) u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7738,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2675 u120 120),Z3861⟩,⟨⟨Z1149,(R (R Z5853 u56 56) u120 120),Z1149,Z1149⟩,(R u70 Z1982 70),(R u90 Z2985 90),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5042 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1355 90),Z6863,(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u107 Z2269 107),Z3322⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1559 78),Z7525,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2518 113),Z3656⟩,⟨⟨(R Z986 u84 84),Z5658,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1815 107),Z7782,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2719 113),Z3954⟩,⟨⟨Z1168,Z6134,Z1168,Z1168⟩,Z2044,Z3067,(R (R Z4712 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4921 u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1179,Z6332,Z1179,Z1179⟩,(R u8 Z2053 8),Z3077⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5048 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1362,Z6872,Z1362,Z1362⟩,(R u107 Z2276 107),Z3339⟩,⟨⟨Z579,(R Z5394 u84 84),Z579,Z579⟩,⟨Z1572,Z7532,Z1572,Z1572⟩,(R u49 Z2524 49),Z3707⟩,⟨⟨Z993,(R (R Z5683 u56 56) u120 120),Z993,Z993⟩,⟨Z1837,Z7787,Z1837,Z1837⟩,Z2742,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4948 u56 56) u76 76) u84 84) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1196,Z6739,Z1196,Z1196⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3139 109)⟩,⟨⟨Z342,Z5230,Z342,Z342⟩,⟨Z1419,Z7138,Z1419,Z1419⟩,(R u109 Z2327 109),Z3488⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5451 u22 22),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1601,Z7601,Z1601,Z1601⟩,(R u113 Z2556 113),Z3765⟩,⟨⟨Z1009,(R (R Z5764 u56 56) u120 120),Z1009,Z1009⟩,Z1877,(R Z2786 u120 120),(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4975 u56 56) u76 76) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6803,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,Z2205,Z3208⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5271,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1468,Z7402,Z1468,Z1468⟩,(R u109 (R u107 Z2409 107) 109),Z3525⟩,⟨⟨(R u16 Z796 16),(R Z5494 u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1658,Z7658,Z1658,Z1658⟩,(R u113 Z2614 113),Z3825⟩,⟨⟨Z1125,Z5829,Z1125,Z1125⟩,(R u109 Z1930 109),Z2942,(R Z4364 u22 22)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5017 u56 56) u76 76) u120 120),Z141,Z141⟩,⟨(R u90 Z1342 90),Z6845,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2241 107),Z3276⟩,⟨⟨(R u78 Z492 78),(R (R Z5308 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1546 90),Z7474,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R u113 Z2507 113),Z3604⟩,⟨⟨Z936,(R (R Z5562 u56 56) u120 120),Z936,Z936⟩,⟨Z1754,Z7770,Z1754,Z1754⟩,(R (R Z2680 u84 84) u120 120),Z3874⟩,⟨⟨Z1157,(R (R Z5863 u56 56) u120 120),Z1157,Z1157⟩,Z1996,Z2993,(R (R Z4636 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4927 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,Z6384,Z1183,Z1183⟩,(R u8 Z2062 8),Z3093⟩,⟨⟨(R u65 Z239 65),(R Z5054 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,Z7044,Z1383,Z1383⟩,(R u45 Z2309 45),Z3392⟩,⟨⟨(R u45 Z634 45),(R Z5406 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1582 63),Z7536,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u49 Z2528 49),Z3715⟩,⟨⟨Z997,(R (R Z5698 u56 56) u120 120),Z997,Z997⟩,⟨Z1849,Z7793,Z1849,Z1849⟩,(R (R Z2758 u22 22) u56 56),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4955 u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z6779,Z1200,Z1200⟩,(R u109 (R u107 Z2140 107) 109),(R Z3153 u127 127)⟩,⟨⟨(R Z347 u72 72),Z5252,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1423,Z7142,Z1423,Z1423⟩,(R u45 Z2332 45),Z3495⟩,⟨⟨Z767,(R (R (R Z5460 u22 22) u56 56) u120 120),Z767,Z767⟩,⟨Z1609,Z7634,Z1609,Z1609⟩,(R u49 Z2577 49),Z3794⟩,⟨⟨(R Z1064 u22 22),(R (R Z5783 u56 56) u120 120),(R Z1064 u22 22),(R Z1064 u22 22)⟩,Z1881,Z2832,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4992 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1276 u26 26),Z6812,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R (R u43 Z2225 43) u47 47),(R u63 (R Z3232 u47 47) 63)⟩,⟨⟨Z406,Z5282,Z406,Z406⟩,⟨Z1506,Z7425,Z1506,Z1506⟩,(R u16 Z2455 16),Z3553⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5501 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1673,Z7704,Z1673,Z1673⟩,Z2628,Z3843⟩,⟨⟨(R u70 Z1133 70),Z5835,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z1955,(R Z2970 u26 26),Z4496⟩⟩,⟨⟨⟨Z161,(R Z5027 u76 76),Z161,Z161⟩,⟨(R u90 Z1347 90),Z6850,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u43 Z2245 43),Z3306⟩,⟨⟨(R u90 Z505 90),(R (R Z5324 u22 22) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1550 90),Z7501,(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨Z959,(R (R Z5573 u56 56) u120 120),Z959,Z959⟩,⟨Z1779,Z7774,Z1779,Z1779⟩,(R u49 Z2694 49),Z3880⟩,⟨⟨Z1161,Z5972,Z1161,Z1161⟩,(R Z2020 u47 47),(R u107 Z3028 107),(R (R Z4680 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4932 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z6534,Z1187,Z1187⟩,Z2077,Z3101⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z5206 u84 84),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1394,Z7098,Z1394,Z1394⟩,(R u109 Z2316 109),Z3418⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5412 u56 56) u84 84) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 Z1587 63),Z7558,(R u63 Z1587 63),(R u63 Z1587 63)⟩,(R u49 Z2532 49),Z3724⟩,⟨⟨Z1001,(R (R Z5703 u56 56) u120 120),Z1001,Z1001⟩,Z1862,Z2769,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4960 u22 22) u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1209 8),Z6788,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2176,Z3173⟩,⟨⟨(R Z351 u72 72),Z5256,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1433,Z7229,Z1433,Z1433⟩,(R u109 Z2356 109),Z3501⟩,⟨⟨(R Z775 u80 80),(R Z5475 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1624 u127 127),Z7646,(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u49 Z2588 49),Z3810⟩,⟨⟨Z1083,(R (R Z5798 u56 56) u120 120),Z1083,Z1083⟩,Z1885,(R (R Z2837 u120 120) u127 127),(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4999 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1283 90),Z6830,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u107 Z2230 107),(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R u65 Z440 65),Z5298,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,Z7449,Z1515,Z1515⟩,(R Z2483 u80 80),Z3575⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,Z7735,Z1678,Z1678⟩,(R Z2653 u56 56),Z3858⟩,⟨⟨(R u70 Z1140 70),(R (R Z5847 u56 56) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z1972,(R u90 Z2979 90),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5034 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1351 90),Z6854,(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u43 Z2250 43),Z3317⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1556 90),Z7511,(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2515 113),Z3652⟩,⟨⟨(R Z983 u84 84),(R (R Z5581 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1784,Z7778,Z1784,Z1784⟩,(R u113 Z2713 113),Z3884⟩,⟨⟨Z1165,Z5996,Z1165,Z1165⟩,Z2032,(R Z3047 u127 127),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4940 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z6597,Z1191,Z1191⟩,(R (R Z2098 u72 72) u120 120),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u8 Z310 8),(R (R (R Z5218 u22 22) u56 56) u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1408,Z7125,Z1408,Z1408⟩,(R u109 Z2323 109),Z3434⟩,⟨⟨(R u109 Z663 109),(R Z5445 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1591 63),Z7588,(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2552 113),Z3759⟩,⟨⟨Z1005,Z5744,Z1005,Z1005⟩,Z1870,(R Z2781 u120 120),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4964 u22 22) u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6796,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2201,Z3186⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5263,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1446,Z7260,Z1446,Z1446⟩,(R u109 (R u78 Z2362 78) 109),Z3517⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R (R Z5484 u22 22) u56 56) u120 120),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1636,Z7654,Z1636,Z1636⟩,(R u113 Z2603 113),Z3817⟩,⟨⟨Z1093,(R (R Z5812 u56 56) u120 120),Z1093,Z1093⟩,Z1889,(R u49 Z2902 49),(R (R (R Z4356 u22 22) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5009 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1336 90),Z6841,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u107 Z2236 107),(R u63 Z3268 63)⟩,⟨⟨(R Z483 u26 26),(R (R Z5303 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,Z7456,Z1523,Z1523⟩,(R u49 Z2495 49),Z3586⟩,⟨⟨(R Z906 u22 22),(R (R Z5547 u56 56) u120 120),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7740,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2676 u84 84) u120 120),Z3863⟩,⟨⟨Z1151,Z5854,Z1151,Z1151⟩,(R u70 Z1985 70),(R u90 Z2987 90),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5043 u56 56) u76 76) u120 120),Z194,Z194⟩,⟨(R u90 Z1356 90),Z6864,(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u107 Z2270 107),Z3324⟩,⟨⟨(R u107 Z558 107),(R Z5379 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1560,Z7526,Z1560,Z1560⟩,(R u113 Z2519 113),Z3672⟩,⟨⟨Z988,(R (R Z5659 u56 56) u120 120),Z988,Z988⟩,⟨(R u107 Z1818 107),Z7783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2720 113),(R Z4056 u76 76)⟩,⟨⟨Z1175,Z6296,Z1175,Z1175⟩,Z2046,Z3070,(R (R Z4714 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19039 ok19039)
