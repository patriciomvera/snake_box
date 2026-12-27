import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s25529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987531294) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 8265096191712208519192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15101206673) (lf 1117009263874179130) (lf 15101206673) (lf 15101206673)) (node (lf 136905574121688) (lf 104464342564920) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 79791760605869320014209028) (lf 13086851136) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12819243175) (lf 123151745384476) (lf 12819243175) (lf 12819243175)) (node (lf 761939) (lf 1004417075240370184) (lf 761939) (lf 761939)) (lf 3473695)) (node (node (lf 10035389073414974177288) (lf 711647910256951312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953558569) (lf 9371954882630858309662) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693637) (lf 87970057486344) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 31337759301653) (lf 756688302966538264) (lf 31337759301653) (lf 31337759301653)) (node (lf 40136939708425) (lf 1117002666804314156) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 738678309348737038) (lf 17114718415) (lf 17114718415)) (lf 900827137522073616))) (node (node (node (lf 1597579) (lf 900827139132686376) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 92361929850908) (lf 31339370061863) (lf 31339370061863)) (node (lf 9003002018649834406036) (lf 954876376337989696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 7010528450110397169700) (lf 8523735103) (lf 8523735103))) (node (node (lf 7379454317793297612932) (lf 116561319460940) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731369638) (lf 9371702681051725103134) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2056395) (lf 122605076414478) (lf 2056395) (lf 2056395)) (lf 3244331)) (node (node (lf 97317584773257) (lf 79169132527632) (lf 97317584773257) (lf 97317584773257)) (node (lf 35738356244535) (lf 92363272175656) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 2080612379) (lf 756688303235072024) (lf 2080612379) (lf 2080612379)) (node (lf 8560226109437932765320) (lf 1144050653250650156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 129757943038128) (lf 1062937482922655764) (lf 129757943038128) (lf 129757943038128)) (lf 878301993096364056))) (node (node (node (lf 10000343173) (lf 123158389325868) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 136347495268380) (lf 92919941079177) (lf 92919941079177)) (node (lf 2023641) (lf 9150539933640156676168) (lf 2023641) (lf 2023641)) (node (lf 3285391) (lf 1062942977796014122) (lf 3285391) (lf 3285391))) (node (node (lf 24740957921293) (lf 1117015865977405536) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 778271) (lf 1004396186398179364) (lf 778271) (lf 778271)) (lf 3277113)) (node (node (lf 15944596496403) (lf 79169132642320) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592313) (lf 8265096200508301541416) (lf 4362592313) (lf 4362592313)) (node (lf 16712016101) (lf 936836692819181580) (lf 16712016101) (lf 16712016101)) (lf 3309933)) (node (node (lf 10551960982613777399830) (lf 1116976278525018136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827885064449117683724) (lf 8265042165009354391606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712114389) (lf 1062939682751217700) (lf 16712114389) (lf 16712114389)) (lf 1116999920173121560))) (node (node (node (lf 13356032135) (lf 1144014371850010678) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 139646432919580) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510288969) (lf 9371900865823608832078) (lf 6510288969) (lf 6510288969)) (lf 3293461)) (node (node (lf 87420906365067) (lf 9371630615761105649680) (lf 87420906365067) (lf 87420906365067)) (node (lf 134152365310100) (lf 1116979577060065310) (lf 134152365310100) (lf 134152365310100)) (node (lf 876647) (lf 720652915320127496) (lf 876647) (lf 876647)) (lf 3342661)) (node (node (lf 954846693886673028) (lf 9150485859658302554128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115941660810297348) (lf 5100748844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 7010555458514021908492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 123156108083344) (lf 83567984508952) (lf 123156108083344) (lf 123156108083344)) (node (lf 53331750412361) (lf 109955995140154) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 936842191719497770) (lf 17114783927) (lf 17114783927)) (lf 116559171977244)))) (node (node (node (node (lf 155655) (lf 1008913529518686238) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 9371954879332323426328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 679955) (lf 1144050653250650170) (lf 679955) (lf 679955)) (node (lf 2089211) (lf 134151156957240) (lf 2089211) (lf 2089211))) (node (node (lf 110511187370119) (lf 123156241842240) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583345) (lf 1117005965339246620) (lf 16040583345) (lf 16040583345)) (node (lf 680011) (lf 122606285062156) (lf 680011) (lf 680011)) (lf 3195173)) (node (node (lf 79724190736521) (lf 7822131135164449013776) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136281) (lf 900812289283031080) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 7674584199774221926408) (lf 6778560549) (lf 6778560549)) (lf 3539285)) (node (node (lf 10330573011789929414664) (lf 900803493189877784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 123151745384492) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960209) (lf 87970460139534) (lf 16040960209) (lf 16040960209)) (lf 954870333050617872))) (node (node (node (lf 1089541) (lf 1144006675268616232) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 900812289282998300) (lf 57727112241161) (lf 57727112241161)) (node (lf 729159) (lf 1008922871206674496) (lf 729159) (lf 729159)) (node (lf 1148555359906676926) (lf 8707655926492527198244) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2885787659) (lf 954876383787122766) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 86866519228446) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 122606553661476) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 6493974569610265067656) (lf 954842291477250064) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 69823350956087) (lf 927833887450071080) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257831) (lf 720657313635139596) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 3959676955) (lf 7822176175558769311768) (lf 3959676955) (lf 3959676955)) (node (lf 1663051) (lf 1008906378532044854) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 792714902036152340) (lf 2007157) (lf 2007157)) (lf 83567380529176))) (node (node (node (lf 11074117765) (lf 139651063988268) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 900819985864507420) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728663) (lf 9372062992111659581512) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 1044931877552980016) (lf 3350935) (lf 3350935))) (node (node (lf 79174300680324) (lf 1144037463741677664) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 900806791725006878) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (lf 3522875)) (node (node (lf 46731190542357) (lf 1116971880478621712) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 9371954888128416448552) (lf 1597507) (lf 1597507)) (node (lf 16712016041) (lf 6272631652368769122316) (lf 16712016041) (lf 16712016041)) (lf 3285391)) (node (node (lf 105014166282395) (lf 7379517368183718068248) (lf 105014166282395) (lf 105014166282395)) (node (lf 100949364644900102929465414) (lf 1008906378532192310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 792724804620124198) (lf 2023543) (lf 2023543)) (lf 10939105308))) (node (node (node (lf 40133852209159) (lf 109964249595962) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416811) (lf 116553870213148) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973286937) (lf 9371954912317672259668) (lf 5973286937) (lf 5973286937)) (lf 3424537)) (node (node (lf 13892722831) (lf 819734300642738192) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508531) (lf 9371846796239801221150) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 3691192343) (lf 1008885487811264528) (lf 3691192343) (lf 3691192343)) (node (lf 954873085387358340) (lf 139646432919596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941739) (lf 882782497342423052) (lf 1941739) (lf 1941739)) (lf 13086752803)) (node (node (lf 417827) (lf 1116976278525181976) (lf 417827) (lf 417827)) (node (lf 44535388905489) (lf 123151745286202) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147509) (lf 801737501433020464) (lf 8121147509) (lf 8121147509)) (lf 136347495194652)))) (node (node (node (node (lf 1138821) (lf 1116999920575774750) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 86865713807388) (lf 11342766215) (lf 11342766215)) (node (lf 1744981) (lf 1008916274136809536) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 1062957274937262148) (lf 17114816747) (lf 17114816747))) (node (node (lf 110511187370117) (lf 109964249628744) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040419495) (lf 1144030862041055260) (lf 16040419495) (lf 16040419495)) (node (lf 1007643) (lf 122604942196748) (lf 1007643) (lf 1007643)) (lf 3162407)) (node (node (lf 114908697059465) (lf 756683905188560912) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 1008898681950535720) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443613413) (lf 7674638242969750470664) (lf 16443613413) (lf 16443613413)) (lf 3473751)) (node (node (lf 88520954912905) (lf 1008889885857382424) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135754527523827993837576) (lf 1008919572671741996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709713) (lf 747685509006147604) (lf 15906709713) (lf 15906709713)) (lf 1116971880478695440))) (node (node (node (lf 4630585349) (lf 13086752812) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1144006672784883740) (lf 31338833158153) (lf 31338833158153)) (node (lf 679959) (lf 1144037459110920256) (lf 679959) (lf 679959)) (node (lf 8523620417) (lf 1062939679261130788) (lf 8523620417) (lf 8523620417))) (node (node (lf 11476770955) (lf 1144027568137027662) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 1116979577059901470) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820701) (lf 10738098232) (lf 6241820701) (lf 6241820701)) (lf 3227955)) (node (node (lf 7674638256168252850312) (lf 819734300911386640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 69823216705567) (lf 1144006672785080360) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500509225) (lf 738678309214519308) (lf 66527500509225) (lf 66527500509225)) (lf 3309923)) (node (node (lf 1279038238836817932) (lf 819738698689380376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893197963) (lf 100060658925622) (lf 13893197963) (lf 13893197963)) (node (lf 1675403390463279188) (lf 765702107344224292) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 107212584878104))) (node (node (node (lf 13221798021) (lf 900827140072210486) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 1008906378532012060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630359) (lf 1008922871206674508) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 8707718983484380266544) (lf 3326217) (lf 3326217))) (node (node (lf 9463480452) (lf 684626311150501904) (lf 9463480452) (lf 9463480452)) (node (lf 1466517) (lf 1008893184392511518) (lf 1466517) (lf 1466517)) (node (lf 123709622460577) (lf 122606955462698) (lf 123709622460577) (lf 123709622460577)) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 927820693310537744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 100060658843692) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939)) (lf 3277173)) (node (node (lf 8191210140077751713934) (lf 9150404799263056248856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8781650092566125297862) (lf 8265069186607118663734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800631) (lf 936839992696242214) (lf 8523800631) (lf 8523800631)) (lf 13086703644))) (node (node (node (lf 40133852274697) (lf 123156241842234) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 109956263641116) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711885013) (lf 122606285029384) (lf 16711885013) (lf 16711885013)) (lf 3391773)) (node (node (lf 7600770206283894702214) (lf 79169937702928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104703966975552176150) (lf 1144001175227039774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892547) (lf 7674485120582419595272) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 10268893319) (lf 9150512881256066826256) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 116553870213164) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 1071933684510556172) (lf 69826438291535) (lf 69826438291535)) (lf 107212047613968)) (node (node (lf 1466531) (lf 9150485864056349065240) (lf 1466531) (lf 1466531)) (node (lf 14027448521) (lf 1117002666804314170) (lf 14027448521) (lf 14027448521)) (node (lf 8121131065) (lf 1044931881311469616) (lf 8121131065) (lf 8121131065)) (lf 139648916504604)))) (node (node (node (node (lf 1335431) (lf 107213658357800) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 954849988058529820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762974726248130400632852) (lf 116553870311488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 1099005863165591656) (lf 2007261) (lf 2007261))) (node (node (lf 110512261243017) (lf 1117002671837872200) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819161231) (lf 756691601769955358) (lf 12819161231) (lf 12819161231)) (node (lf 2056413) (lf 122606285078542) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 114908697043081) (lf 8264898028930557345808) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751532957909018) (lf 7379517376979811090472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547813) (lf 1044909887320424456) (lf 16443547813) (lf 16443547813)) (lf 3440987)) (node (node (lf 972861642219094152) (lf 711652308303462424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 114912455598217) (lf 1117009263874179116) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723298000) (lf 87970862792724) (lf 130857723298000) (lf 130857723298000)) (lf 878288798956634136))) (node (node (node (lf 2483200005) (lf 113262784528428) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 109955994976284) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038938879508502) (lf 1144024264971223112) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3187075) (lf 1062940778772758566) (lf 3187075) (lf 3187075))) (node (node (lf 13624500363) (lf 1117009268907638868) (lf 13624500363) (lf 13624500363)) (node (lf 11879653521) (lf 7379517371482252951582) (lf 11879653521) (lf 11879653521)) (node (lf 1810645) (lf 122609506451536) (lf 1810645) (lf 1810645)) (lf 3359031)) (node (node (lf 3422724115) (lf 7822239221555506102288) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 954855485617045544) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282196222757367775272) (lf 801728703997820940) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309929)) (node (node (lf 10478164980977407000588) (lf 83567984345112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388872717) (lf 1144014369366474806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 855774099891798052) (lf 16712114405) (lf 16712114405)) (lf 1008913529116033048))) (node (node (node (lf 4765048839) (lf 954870335600754742) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 109955995090972) (lf 1400875) (lf 1400875)) (node (lf 6510288981) (lf 1144037459110920268) (lf 6510288981) (lf 6510288981)) (node (lf 3457297) (lf 1044939574134423608) (lf 3457297) (lf 3457297))) (node (node (lf 17043571204103) (lf 684626313297985552) (lf 17043571204103) (lf 17043571204103)) (node (lf 1351829) (lf 86866519392286) (lf 1351829) (lf 1351829)) (node (lf 1013431976714698912) (lf 122608297689144) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178821)) (node (node (lf 10268876933) (lf 1143993478645547024) (lf 10268876933) (lf 10268876933)) (node (lf 55530505183301) (lf 1116992771199516716) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181262891) (lf 765688906225369100) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 123705863905425) (lf 1008889885857628184) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712209) (lf 9150539923744552026166) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 801734202898137130) (lf 16712130743) (lf 16712130743)) (lf 10939367452))) (node (node (node (lf 79791760533807327459983364) (lf 139648916504634) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879669927) (lf 1117002666804314140) (lf 11879669927) (lf 11879669927)) (node (lf 15101272217) (lf 74773166489608) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 44531361898509) (lf 1116971880478375952) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876069) (lf 747685508200841224) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 12282159239) (lf 9371900831738748370960) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 109956263641132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958123) (lf 7674728317161321299980) (lf 1958123) (lf 1958123)) (lf 878301992559493136)) (node (node (lf 10773348921001831055364) (lf 1116976278525280280) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448465) (lf 139646433067066) (lf 14027448465) (lf 14027448465)) (node (lf 136905708437736) (lf 882803394237464626) (lf 136905708437736) (lf 136905708437736)) (lf 89620801339422))))) (node (node (node (node (node (lf 155653) (lf 927848736225869854) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 9150539907251877609496) (lf 1368103) (lf 1368103)) (node (lf 1008921229322158224) (lf 1144030862041055290) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 107762877497400) (lf 2056315) (lf 2056315))) (node (node (lf 84122371432583) (lf 113260637044800) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879637135) (lf 136347495530524) (lf 11879637135) (lf 11879637135)) (node (lf 761931) (lf 1004380791624548364) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 10035389090457605750796) (lf 7379409277394614468624) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953558553) (lf 9372062969021915398174) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 936836692550746120) (lf 7315693605) (lf 7315693605)) (lf 3391829)) (node (node (lf 31337759301641) (lf 83565836730392) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259986953) (lf 1144024264971190316) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089199) (lf 747685508603494414) (lf 2089199) (lf 2089199)) (lf 107212048007184))) (node (node (node (lf 1335443) (lf 1008898686447255592) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 819747494782369820) (lf 26940786663433) (lf 26940786663433)) (node (lf 9002984002601856041108) (lf 1008919572671742016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 115457101795695841518534718) (lf 8707628904894762926116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7379454317793767399558) (lf 123158389325900) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071953479747289230) (lf 86865311268894) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1663131) (lf 1004407180038225934) (lf 1663131) (lf 1663131)) (lf 3260715)) (node (node (lf 114909770817673) (lf 900799095143497744) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738356244511) (lf 1008898681950650408) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449927719) (lf 8707800026287440527368) (lf 7449927719) (lf 7449927719)) (lf 3440993)) (node (node (lf 1946378259) (lf 6715371531134182948888) (lf 1946378259) (lf 1946378259)) (node (lf 8560262138234951729288) (lf 100059853570102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986913395) (lf 1098966279941685268) (lf 7986913395) (lf 7986913395)) (lf 107212584730648))) (node (node (node (lf 11074084997) (lf 136350381572140) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 139646432804892) (lf 128104447402149) (lf 128104447402149)) (node (lf 1777815) (lf 9371900862525073948744) (lf 1777815) (lf 1777815)) (node (lf 3293443) (lf 8707718980185845383210) (lf 3293443) (lf 3293443))) (node (node (lf 42333143965709) (lf 1144037459110920227) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289668611578869858322) (lf 9150404802561591132190) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1843423) (lf 1004399484933111844) (lf 1843423) (lf 1843423)) (lf 3326265)) (node (node (lf 46730922074131) (lf 79169937948688) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592305) (lf 9150539916047970631720) (lf 4362592305) (lf 4362592305)) (node (lf 15638241481) (lf 1044923083876270092) (lf 15638241481) (lf 15638241481)) (lf 3162479)) (node (node (lf 10551960982613777399822) (lf 1143997876691894296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947084) (lf 9371846809433940754486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547861) (lf 1071946882005975076) (lf 16443547861) (lf 16443547861)) (lf 1144021517937393688))) (node (node (node (lf 7305658333200028598407) (lf 1144021519950659638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128654337392778) (lf 109955995140124) (lf 128654337392778) (lf 128654337392778)) (node (lf 8120967257) (lf 9150593980134220103758) (lf 8120967257) (lf 8120967257)) (lf 3326229)) (node (node (lf 87420906365063) (lf 711647907975233552) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 1144001175226941470) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 6493884492663606050824) (lf 942183) (lf 942183)) (lf 3342663)) (node (node (lf 1237015) (lf 9371846788543219826704) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 113254932627500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 7231916387398939181068) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 303139) (lf 927825091357048856) (lf 303139) (lf 303139)) (node (lf 44535523123217) (lf 5100798010) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577781943) (lf 1044928582776586282) (lf 16577781943) (lf 16577781943)) (lf 116561319460892)))) (node (node (node (node (lf 548875) (lf 1116979577059827742) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9372062965723380514840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1745107) (lf 109956263641152) (lf 1745107) (lf 1745107)) (node (lf 2056435) (lf 882809991307231294) (lf 2056435) (lf 2056435))) (node (node (lf 84122371432581) (lf 123158389325888) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040468623) (lf 1144027563506122780) (lf 16040468623) (lf 16040468623)) (node (lf 679963) (lf 1004392886252634124) (lf 679963) (lf 679963)) (lf 3227941)) (node (node (lf 88520417992845) (lf 8264852992934283558928) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737953443865) (lf 92364077367336) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 10330573028832560988180) (lf 83567984214040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729796874249) (lf 136347495530540) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960177) (lf 1098966279539032078) (lf 16040960177) (lf 16040960177)) (lf 1008895936393117712))) (node (node (node (lf 872488965) (lf 4295327779) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 92364077334556) (lf 31339370061861) (lf 31339370061861)) (node (lf 974937) (lf 1117009263874179136) (lf 974937) (lf 974937)) (node (lf 9408965512754617893054) (lf 855774093315080228) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2885804043) (lf 1008919579315667022) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 927828389891768350) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321741) (lf 122606687879206) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 7674566190327676371080) (lf 1008885487811002384) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 69823350956063) (lf 954855485616947240) (lf 69823350956063) (lf 69823350956063)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 10671579283) (lf 8264898033328603856920) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 1116992771199549494) (lf 5302231115) (lf 5302231115)) (node (lf 66528306159701) (lf 7674638249566820237332) (lf 66528306159701) (lf 66528306159701)) (lf 107212584779800))) (node (node (node (lf 13221601413) (lf 107214597996598) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 100060658843676) (lf 97318121808009) (lf 97318121808009)) (node (lf 2023647) (lf 954876376337989708) (lf 2023647) (lf 2023647)) (node (lf 3547567) (lf 1062946276330897456) (lf 3547567) (lf 3547567))) (node (node (lf 79174300680324) (lf 1144050657881211000) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388627) (lf 86866519343134) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 1004399485067329574) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 46730922074117) (lf 1143993478645497872) (lf 46730922074117) (lf 46730922074117)) (node (lf 565315) (lf 9372062974519473537064) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 6493992581253686394892) (lf 15638012073) (lf 15638012073)) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 819738700165857304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100948774286038799349235726) (lf 1116992771199696950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523817079) (lf 801732003874881574) (lf 8523817079) (lf 8523817079)) (lf 13086588956))) (node (node (node (lf 13745036271621) (lf 13086851130) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 123151745286172) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 9372062998708729348180) (lf 8120901657) (lf 8120901657)) (lf 3473689)) (node (node (lf 10671480971) (lf 79168729743376) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930791) (lf 954849988058906654) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 3691241495) (lf 1116971880478769168) (lf 3691241495) (lf 3691241495)) (node (lf 1026930679425286276) (lf 109955995140140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 936825693676175372) (lf 1941733) (lf 1941733)) (lf 136352529055779)) (node (node (lf 1351843) (lf 1143997876692058136) (lf 1351843) (lf 1351843)) (node (lf 53331750395921) (lf 136347495432250) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528440393785) (lf 96767761121328) (lf 66528440393785) (lf 66528440393785)) (lf 136350381572124)))) (node (node (node (node (lf 1335429) (lf 1144003926154002462) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 900806791724777500) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135043605) (lf 1117002666804314176) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 1098986071956291652) (lf 2056437) (lf 2056437))) (node (node (lf 92919001391241) (lf 927851487487967304) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819193999) (lf 1117015860944044060) (lf 12819193999) (lf 12819193999)) (node (lf 104576584825608356753915930) (lf 1004407179904008204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559)) (node (node (lf 97317584773263) (lf 6715371526736136437776) (lf 97317584773263) (lf 97317584773263)) (node (lf 11511308769138242404392) (lf 1116985074618040360) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15906676933) (lf 7674647250169005228040) (lf 15906676933) (lf 15906676933)) (lf 3539287)) (node (node (lf 720660063086346376) (lf 1116976278524887064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99135754527527676485877768) (lf 1117005965339246636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709681) (lf 765699907515662356) (lf 15906709681) (lf 15906709681)) (lf 1116999919636250640))) (node (node (node (lf 1409392645) (lf 10939367468) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 100059182366748) (lf 57728185999397) (lf 57728185999397)) (node (lf 778263) (lf 1144050653250650176) (lf 778263) (lf 778263)) (node (lf 8120967233) (lf 1098968476816965668) (lf 8120967233) (lf 8120967233))) (node (node (lf 13624254603) (lf 1008922875703066708) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132547092496) (lf 1144001175226777630) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6241755165) (lf 14966587448) (lf 6241755165) (lf 6241755165)) (lf 3277107)) (node (node (lf 7674638256168252833928) (lf 7379517363785671557136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823216672799) (lf 7822320299542938452008) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282196222757368004648) (lf 747685508469276684) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342691)) (node (node (lf 10478164980977407000588) (lf 83566776385560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388921925) (lf 927841584031465526) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675405039932047444) (lf 792723705108496420) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 927848735823216664))) (node (node (node (lf 1006706695) (lf 107214598144054) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1116992771199516700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 2023575) (lf 1117009263874179148) (lf 2023575) (lf 2023575)) (node (lf 3375377) (lf 9003056039848619868208) (lf 3375377) (lf 3375377))) (node (node (lf 9664831620) (lf 6715299469142098378768) (lf 9664831620) (lf 9664831620)) (node (lf 2007219) (lf 1116979577060016158) (lf 2007219) (lf 2007219)) (node (lf 1013431976714764496) (lf 122607358115888) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473729)) (node (node (lf 10268876947) (lf 954842291477413904) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 927841584031383596) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763)) (lf 3309941)) (node (node (lf 88521357598865) (lf 9371765728147973521432) (lf 88521357598865) (lf 88521357598865)) (node (lf 8191291231262545068174) (lf 9150512902146787754038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130803) (lf 1044926383753330726) (lf 16712130803) (lf 16712130803)) (lf 10939269148))) (node (node (node (lf 40134926016521) (lf 123158389325882) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 927851479636181020) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564368537) (lf 1004392885984198664) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 1187857) (lf 927820693310242832) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 8265069173412979130398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 720657313366704136) (lf 1990851) (lf 1990851)) (lf 3457357)) (node (node (lf 12282175639) (lf 9371873810140984098832) (lf 12282175639) (lf 12282175639)) (node (lf 5302198343) (lf 123151745286188) (lf 5302198343) (lf 5302198343)) (node (lf 1648386740300103782) (lf 1098955282677432332) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 878288798419763216)) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 114912858284177) (lf 1144024264971190330) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306077753) (lf 1062946279820984368) (lf 66528306077753) (lf 66528306077753)) (lf 139651063988252)))) (node (node (node (node (lf 1597575) (lf 878301994170105896) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1008893184392282140) (lf 1384489) (lf 1384489)) (node (lf 134704470204565) (lf 123151745384512) (lf 134704470204565) (lf 134704470204565)) (node (lf 1941725) (lf 1099009161700474990) (lf 1941725) (lf 1941725))) (node (node (lf 6198790635083801870468) (lf 1144024269602144328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583335) (lf 756691602709479454) (lf 16040583335) (lf 16040583335)) (node (lf 1810587) (lf 1004392886386851854) (lf 1810587) (lf 1810587)) (lf 3424553)) (node (node (lf 97317584773261) (lf 9371702673355143708688) (lf 97317584773261) (lf 97317584773261)) (node (lf 11585104751532957843482) (lf 819747496258879528) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369543845) (lf 7674701293364533772296) (lf 15369543845) (lf 15369543845)) (lf 3539291)) (node (node (lf 972865490711134344) (lf 8264852997332330070040) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 128106595131529) (lf 1144030862041055276) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723297968) (lf 882793497827508244) (lf 130857723297968) (lf 130857723297968)) (lf 756694357796782104))) (node (node (node (lf 4630683653) (lf 116559171977260) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 5100634140) (lf 57728185999369) (lf 57728185999369)) (node (lf 1777875) (lf 9150512912042392404040) (lf 1777875) (lf 1777875)) (node (lf 3195139) (lf 792726996664057898) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1144030864524427348) (lf 1155085) (lf 1155085)) (node (lf 1450153) (lf 819741998700740638) (lf 1450153) (lf 1450153)) (node (lf 794719) (lf 127558315409512) (lf 794719) (lf 794719)) (lf 3424567)) (node (node (lf 3422773267) (lf 8264961079325340647440) (lf 3422773267) (lf 3422773267)) (node (lf 17114325151) (lf 1008898681950797864) (lf 17114325151) (lf 17114325151)) (node (lf 13282196222757233557544) (lf 87970325921804) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3342697)) (node (node (lf 1279072873654419468) (lf 927825091356885016) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 59928551661581) (lf 900819986133090358) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114389) (lf 882795697656070180) (lf 16712114389) (lf 16712114389)) (lf 1116976278524944408))) (node (node (node (lf 9597689991) (lf 1008906383028650038) (lf 9597689991) (lf 9597689991)) (node (lf 10994520700901422022666) (lf 5100748828) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5973385289) (lf 1144050653250650188) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 1062957271447273528) (lf 3522833) (lf 3522833))) (node (node (lf 43431850270727) (lf 7600743184681767469072) (lf 43431850270727) (lf 43431850270727)) (node (lf 2007205) (lf 927828389891932190) (lf 2007205) (lf 2007205)) (node (lf 1013431976446263456) (lf 127558314950712) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195205)) (node (node (lf 117108257235077) (lf 900799095412162576) (lf 117108257235077) (lf 117108257235077)) (node (lf 42336097181701) (lf 1144014369366392876) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726059) (lf 7010528436916257636364) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 88521290481808) (lf 1116976278525132824) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535523156041) (lf 9371900852629469298742) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783987) (lf 93469226237994) (lf 17114783987) (lf 17114783987)) (lf 13086851100))) (node (node (node (lf 79791760605864921497911300) (lf 139651063988282) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243179) (lf 1144024264971190300) (lf 12819243179) (lf 12819243179)) (node (lf 16711885001) (lf 122604673761288) (lf 16711885001) (lf 16711885001)) (lf 3359007)) (node (node (lf 26939175854089) (lf 1143993478645252112) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161174) (lf 9150539910550412492830) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315726437) (lf 765699906710355976) (lf 7315726437) (lf 7315726437)) (lf 3440975)) (node (node (lf 6715326495144419672198) (lf 9150593946049359642640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13893181639) (lf 927851479636181036) (lf 13893181639) (lf 13893181639)) (node (lf 17114718439) (lf 8560226075896518934540) (lf 17114718439) (lf 17114718439)) (lf 107212047859728)) (node (node (lf 10773348923200854310916) (lf 1143997876692156440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206729) (lf 1117005965339246650) (lf 15101206729) (lf 15101206729)) (node (lf 136905708437720) (lf 936846589766008882) (lf 136905708437720) (lf 136905708437720)) (lf 107212987383838))))) (node (node (node (node (node (lf 548869) (lf 954870333990141982) (lf 548869) (lf 548869)) (node (lf 10846928731713944436742) (lf 9371900836136794882072) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 696403) (lf 1117015860944044090) (lf 696403) (lf 696403)) (node (lf 8523833451) (lf 114359947362360) (lf 8523833451) (lf 8523833451))) (node (node (lf 92918464454791) (lf 113262784528448) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040468647) (lf 139646433067036) (lf 16040468647) (lf 16040468647)) (node (lf 1007709) (lf 87970326142988) (lf 1007709) (lf 1007709)) (lf 3522847)) (node (node (lf 10035389090457605750792) (lf 711647911062257680) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524816023607) (lf 819747494782402600) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 1044923083607834632) (lf 7852564549) (lf 7852564549)) (lf 3424597)) (node (node (lf 31337759285257) (lf 83566776254488) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 113254932774956) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958095) (lf 765699907113009166) (lf 1958095) (lf 1958095)) (lf 927848735286345744))) (node (node (node (lf 1597587) (lf 1008913530189774888) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 92362869375004) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002017000365523092) (lf 1117005965339246656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678942) (lf 792723698129174564) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7379454317793767399556) (lf 136352529055820) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731369614) (lf 86865713922078) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2056347) (lf 122606285127700) (lf 2056347) (lf 2056347)) (lf 3309867)) (node (node (lf 114910844559497) (lf 79169937834000) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823350956091) (lf 1144006672785031208) (lf 69823350956091) (lf 69823350956091)) (node (lf 6912794663) (lf 8781587002582412951560) (lf 6912794663) (lf 6912794663)) (lf 3473761)) (node (node (lf 1946378251) (lf 756688304577249304) (lf 1946378251) (lf 1946378251)) (node (lf 8560262142083443769480) (lf 100060658876470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852679219) (lf 7231862348601457147924) (lf 7852679219) (lf 7852679219)) (lf 83567178965016))) (node (node (node (lf 13221568645) (lf 136352529055788) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 100059450884124) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728711) (lf 9150593976835685220424) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 855780690384846896) (lf 3318163) (lf 3318163))) (node (node (lf 42334217707533) (lf 1144037461594194016) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920815357227327522) (lf 9371765731446508404766) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1827023) (lf 122606552809508) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 46731190509587) (lf 954842291477364752) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543153) (lf 9371900844932887904296) (lf 4362543153) (lf 4362543153)) (node (lf 136904835899561) (lf 1062937482385784844) (lf 136904835899561) (lf 136904835899561)) (lf 3211631)) (node (node (lf 10551960982613777367054) (lf 819738698957897752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344827939109294114897932) (lf 927841584031563830) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007269) (lf 1098968479770247204) (lf 2007269) (lf 2007269)) (lf 89620801110044))) (node (node (node (lf 1122313) (lf 10939269178) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 5100797980) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288921) (lf 9372062995410194464846) (lf 6510288921) (lf 6510288921)) (lf 3375385)) (node (node (lf 10671497359) (lf 756683904920027152) (lf 10671497359) (lf 10671497359)) (node (lf 34638441930803) (lf 8265042151815214858270) (lf 34638441930803) (lf 34638441930803)) (node (lf 942187) (lf 630578718380752904) (lf 942187) (lf 942187)) (lf 3375433)) (node (node (lf 1677910035) (lf 927820693310636048) (lf 1677910035) (lf 1677910035)) (node (lf 125908377215173) (lf 123151745237036) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639370194860933196) (lf 8707655913298387664908) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3506559)) (node (node (lf 319523) (lf 954846689523925016) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 113254932676666) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372063017957968363702) (lf 1062942981286101034) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 123156241842204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116982328389730334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 756691601501437980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 927851479636181056) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 1098982773421408318) (lf 2056427) (lf 2056427))) (node (node (lf 92918464454789) (lf 136352529055808) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819194023) (lf 1008922871206674460) (lf 12819194023) (lf 12819194023)) (node (lf 1007691) (lf 1004396184787566604) (lf 1007691) (lf 1007691)) (lf 3260709)) (node (node (lf 97316511015053) (lf 9150296708473952649232) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023593) (lf 927833887449907240) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477)) (lf 3408215)) (node (node (lf 10330573028832560988168) (lf 927825091356753944) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485877828) (lf 139646433067052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927441) (lf 1062927584633225230) (lf 16040927441) (lf 16040927441)) (lf 1008913528579162128))) (node (node (node (lf 1409359877) (lf 10939269164) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1008898681950502940) (lf 26940786647049) (lf 26940786647049)) (node (lf 729111) (lf 1144030862041055296) (lf 729111) (lf 729111)) (node (lf 8523817057) (lf 936838887815708708) (lf 8523817057) (lf 8523817057))) (node (node (lf 9597722763) (lf 1117005965339246659) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 954849988058644510) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321693) (lf 122606956314666) (lf 6510321693) (lf 6510321693)) (lf 3162419)) (node (node (lf 7674638247921714299016) (lf 1116971880478507024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638576148511) (lf 1008898681950699560) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 10671579275) (lf 9150341748868272947224) (lf 10671579275) (lf 10671579275)) (node (lf 5167996939) (lf 1144014369366425654) (lf 5167996939) (lf 5167996939)) (node (lf 1675405039932162148) (lf 936830091722686484) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 900827138058944536))) (node (node (node (lf 11074183301) (lf 100066497396790) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 927841584031383580) (lf 128104984289445) (lf 128104984289445)) (node (lf 1826967) (lf 1117005965339246668) (lf 1826967) (lf 1826967)) (node (lf 3178761) (lf 1098975073886732336) (lf 3178761) (lf 3178761))) (node (node (lf 79174300680324) (lf 684626310076760080) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 927828389891883038) (lf 16308953267) (lf 16308953267)) (node (lf 12986944728738600517712) (lf 122606687027238) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425)) (node (node (lf 46731190509573) (lf 900799095143661584) (lf 46731190509573) (lf 46731190509573)) (node (lf 581699) (lf 100059853537324) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 738667308461096972) (lf 136904835670185) (lf 136904835670185)) (lf 3178869)) (node (node (lf 8191210140627843104918) (lf 7600878297068635340824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100949364644900102929465358) (lf 1144014369366573110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147447) (lf 91270202982438) (lf 8121147447) (lf 8121147447)) (lf 100066497314844))) (node (node (node (lf 40133852209157) (lf 113262784528442) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403964965) (lf 136347495432220) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272277) (lf 9372063005305799114848) (lf 15101272277) (lf 15101272277)) (lf 3522841)) (node (node (lf 10671480967) (lf 79169132396560) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 1008893184392658974) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876163) (lf 8781280757807751200776) (lf 1876163) (lf 1876163)) (lf 3539273)) (node (node (lf 10268893331) (lf 1143993478645645328) (lf 10268893331) (lf 10268893331)) (node (lf 8412670170696942895236) (lf 5100797996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 1044912086343680012) (lf 1957999) (lf 1957999)) (lf 878285499884830736)) (node (node (lf 1368227) (lf 7822320290746845429784) (lf 1368227) (lf 1368227)) (node (lf 53331750363153) (lf 139646432968762) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528440295481) (lf 882802294725836848) (lf 66528440295481) (lf 66528440295481)) (lf 136347495456796)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 86866519113756) (lf 12282290311) (lf 12282290311)) (node (lf 102762974726248130400632900) (lf 1144024264971190336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056429) (lf 1044949473497514064) (lf 2056429) (lf 2056429))) (node (node (lf 110511187435657) (lf 954873085252239432) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583339) (lf 1144037459110920220) (lf 16040583339) (lf 16040583339)) (node (lf 1827037) (lf 882782498349154316) (lf 1827037) (lf 1827037)) (lf 3227943)) (node (node (lf 88520417976457) (lf 756683906530738192) (lf 88520417976457) (lf 88520417976457)) (node (lf 11511308765289750265880) (lf 1144006672784916520) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15906676901) (lf 882780298319167496) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 7969714099905612644488) (lf 1143997876691763224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99135754527527676485861384) (lf 1144027563506122796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906513073) (lf 792721505279934484) (lf 15906513073) (lf 15906513073)) (lf 1144021517400522768))) (node (node (node (lf 2483134469) (lf 13086851116) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 3892674588) (lf 31339370061833) (lf 31339370061833)) (node (lf 581655) (lf 954873077803089992) (lf 581655) (lf 581655)) (node (lf 211114286383168) (lf 8707718976887310499876) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 10403045515) (lf 1008922877850550356) (lf 10403045515) (lf 10403045515)) (node (lf 1369129474381414440) (lf 819741997492781086) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101305045) (lf 122608298491966) (lf 15101305045) (lf 15101305045)) (lf 3309875)) (node (node (lf 1204243) (lf 819734302119346192) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 13282128667113555558440) (lf 765699906978791436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178857)) (node (node (lf 1279072873654468628) (lf 83567179038744) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 42336231399437) (lf 954863182198341686) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 801730904363253796) (lf 16712114419) (lf 16712114419)) (lf 954870333587488792))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915957384) (lf 1144014369366392860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9076798002143725928598) (lf 1144030862041055308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3408145) (lf 936846584397103154) (lf 3408145) (lf 3408145))) (node (node (lf 1171471) (lf 684626312090026000) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 1144001175226892318) (lf 12013838485) (lf 12013838485)) (node (lf 8302034753247350751392) (lf 1004407182319927344) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3506497)) (node (node (lf 117108257235091) (lf 1008885487811166224) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 954863182198259756) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 747674507715854348) (lf 7449960523) (lf 7449960523)) (lf 3342709)) (node (node (lf 123705863954585) (lf 83567179153432) (lf 123705863954585) (lf 123705863954585)) (node (lf 8781650092566125297806) (lf 9371873831031705026614) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114800375) (lf 1098969579281874982) (lf 17114800375) (lf 17114800375)) (lf 13086752796))) (node (node (node (lf 40134926082057) (lf 136350381572154) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 954873077803057180) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101272265) (lf 1004399483054063624) (lf 15101272265) (lf 15101272265)) (lf 3473693)) (node (node (lf 9346855575561) (lf 954842291477118992) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 9150512888952648220702) (lf 105015642841255) (lf 105015642841255)) (node (lf 1597603) (lf 7674512142180183867400) (lf 1597603) (lf 1597603)) (lf 3490125)) (node (node (lf 10671546515) (lf 8265096187314162008080) (lf 10671546515) (lf 10671546515)) (node (lf 6912811079) (lf 136347495432236) (lf 6912811079) (lf 6912811079)) (node (lf 17114718443) (lf 7231979437793722482700) (lf 17114718443) (lf 17114718443)) (lf 89619861700624)) (node (node (lf 10773096719422698307588) (lf 954846689524023320) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15101206735) (lf 123151745384506) (lf 15101206735) (lf 15101206735)) (node (lf 8121032761) (lf 1098975076840013872) (lf 8121032761) (lf 8121032761)) (lf 89620801224734)))) (node (node (node (node (lf 1204363) (lf 92369916002344) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1116979577059786780) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406084) (lf 136347495530560) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 6494019616045590200356) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7379382255801213173892) (lf 113262784528460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 756691603112132638) (lf 16040583311) (lf 16040583311)) (node (lf 2056415) (lf 1004396184921784334) (lf 2056415) (lf 2056415)) (lf 3162411)) (node (node (lf 114909770817677) (lf 819734300642869264) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124557991190806554) (lf 8264961092519480180776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167)) (lf 3318163)) (node (node (lf 972865490711117960) (lf 9150296712871999160344) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8560262142083443769540) (lf 1117015860944044076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130857723101360) (lf 936836693356052500) (lf 130857723101360) (lf 130857723101360)) (lf 89620398571544))) (node (node (node (lf 4630814725) (lf 116561319460908) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826477860678565896) (lf 113254932512796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1827033) (lf 9371873840927309676616) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 7010555475006696325162) (lf 3219847) (lf 3219847))) (node (node (lf 24740957888523) (lf 1144030866671910996) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450129) (lf 7600878300367170224158) (lf 1450129) (lf 1450129)) (node (lf 778319) (lf 129757338665068) (lf 778319) (lf 778319)) (lf 3178809)) (node (node (lf 10403094675) (lf 9150404794865009737744) (lf 10403094675) (lf 10403094675)) (node (lf 139650796011678) (lf 1116985074618302504) (lf 139650796011678) (lf 139650796011678)) (node (lf 16712016103) (lf 855771899526365196) (lf 16712016103) (lf 16712016103)) (lf 3178861)) (node (node (lf 1302559) (lf 954846689523761176) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947140) (lf 7600959378354602573878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040053) (lf 936838893184614436) (lf 2040053) (lf 2040053)) (lf 1116982327987077144))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380184383522) (lf 123151745237020) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8120901717) (lf 8265096221399022469198) (lf 8120901717) (lf 8120901717)) (node (lf 3178773) (lf 1071986461069115448) (lf 3178773) (lf 3178773))) (node (node (lf 43432789811215) (lf 7822104113566684741648) (lf 43432789811215) (lf 43432789811215)) (node (lf 2007189) (lf 954849988058808350) (lf 2007189) (lf 2007189)) (node (lf 843877) (lf 1099000917376532542) (lf 843877) (lf 843877)) (lf 3260741)) (node (node (lf 14295441557) (lf 7822320286348798918672) (lf 14295441557) (lf 14295441557)) (node (lf 46734412128261) (lf 4295442476) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943787) (lf 8707628891700623392780) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 123156108132504) (lf 1143997876692008984) (lf 123156108132504) (lf 123156108132504)) (node (lf 53331750412365) (lf 9150593966940080570422) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880247) (lf 855777398426681386) (lf 16577880247) (lf 16577880247)) (lf 113260637044764))) (node (node (node (lf 79791760605869319544422404) (lf 109964249595968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 113254932774940) (lf 11879669903) (lf 11879669903)) (node (lf 14564270233) (lf 1004407179635572744) (lf 14564270233) (lf 14564270233)) (lf 3408159)) (node (node (lf 26939175837705) (lf 711647908914774032) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 9371900839435329765406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 792721504474628104) (lf 7852597349) (lf 7852597349)) (lf 3457359)) (node (node (lf 1253401) (lf 9371954874934276915216) (lf 1253401) (lf 1253401)) (node (lf 15503843527) (lf 954873077803057196) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 9003056020057410568204) (lf 16040911055) (lf 16040911055)) (lf 89619861864464)) (node (node (lf 11342749829) (lf 9150512885654113337368) (lf 11342749829) (lf 11342749829)) (node (lf 123709085524113) (lf 1144027563506122810) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521933528) (lf 1044932980823097394) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 107212987432990))))) (node (node (node (node (node (lf 90119) (lf 1008895937332641822) (lf 90119) (lf 90119)) (node (lf 10847144912192706764834) (lf 9150593950447406153752) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 942163) (lf 1144037459110920250) (lf 942163) (lf 942163)) (node (lf 8523833403) (lf 127554087092280) (lf 8523833403) (lf 8523833403))) (node (node (lf 92919001325703) (lf 116561319460928) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243151) (lf 1008919572671741980) (lf 12819243151) (lf 12819243151)) (node (lf 761883) (lf 116009215295500) (lf 761883) (lf 761883)) (lf 3178789)) (node (node (lf 10035389090457605734408) (lf 7600770206279531741200) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772715033) (lf 92363272060968) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 1098966279136378888) (lf 7852564517) (lf 7852564517)) (lf 3473749)) (node (node (lf 10330428896601853558792) (lf 83567178907672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 116553870311468) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960233) (lf 792721504877281294) (lf 16040960233) (lf 16040960233)) (lf 954852740864573456))) (node (node (node (lf 7158066364012550996100) (lf 1116999921246863400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 92363272028188) (lf 57728185999399) (lf 57728185999399)) (node (lf 729171) (lf 1144027563506122816) (lf 729171) (lf 729171)) (node (lf 1148555360443547838) (lf 7010555471708161441828) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1138699) (lf 139651063988300) (lf 1138699) (lf 1138699)) (node (lf 1071961176731336846) (lf 900806791724892190) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9224371956932425629850) (lf 116009483894820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178801)) (node (node (lf 114910844690577) (lf 927820693310373904) (lf 114910844690577) (lf 114910844690577)) (node (lf 35738356211743) (lf 900812289283194920) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577798375) (lf 9002947931467330224136) (lf 16577798375) (lf 16577798375)) (lf 3490145)) (node (node (lf 3959660571) (lf 7379454317788934766616) (lf 3959660571) (lf 3959660571)) (node (lf 8560262142083443753096) (lf 927841584031416374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620398735384))) (node (node (node (lf 10000375941) (lf 139648916504620) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 100059853537308) (lf 128104984289447) (lf 128104984289447)) (node (lf 2023635) (lf 9371954905720602493000) (lf 2023635) (lf 2023635)) (node (lf 3326211) (lf 936845484885475376) (lf 3326211) (lf 3326211))) (node (node (lf 42334217805837) (lf 1144037459110920259) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158002606098) (lf 86865714036766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2089183) (lf 1004407181514620964) (lf 2089183) (lf 2089183)) (lf 3391803)) (node (node (lf 15944596496389) (lf 1008885487811117072) (lf 15944596496389) (lf 15944596496389)) (node (lf 1441187619047669808) (lf 9150593959243499175976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16712016073) (lf 1098966279404814348) (lf 16712016073) (lf 16712016073)) (lf 3244399)) (node (node (lf 86441664369572064459407374) (lf 819738699360550936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 61028197556239) (lf 954863182198439990) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007253) (lf 765703206855852070) (lf 2007253) (lf 2007253)) (lf 107212987154460))) (node (node (node (lf 13745036271623) (lf 13086752826) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055131661) (lf 113254932676636) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (lf 3408153)) (node (node (lf 113810124972175) (lf 79167790219280) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796967) (lf 9150485867354883948574) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408201)) (node (node (lf 2080579607) (lf 954842291477512208) (lf 2080579607) (lf 2080579607)) (node (lf 1026937276696404162) (lf 136347495383084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1639370194860933164) (lf 855760899175546892) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277185)) (node (node (lf 352291) (lf 1008889885857677336) (lf 352291) (lf 352291)) (node (lf 53331750395977) (lf 116553870213178) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1098971778305130538) (lf 2039929) (lf 2039929)) (lf 123158389325852)))) (node (node (node (node (lf 1106053) (lf 1116979577060089886) (lf 1106053) (lf 1106053)) (node (lf 12282306727) (lf 86864371630108) (lf 12282306727) (lf 12282306727)) (node (lf 1990867) (lf 954873077803057216) (lf 1990867) (lf 1990867)) (node (lf 17114816755) (lf 1044942876427747396) (lf 17114816755) (lf 17114816755))) (node (node (lf 92919001325701) (lf 139651063988288) (lf 92919001325701) (lf 92919001325701)) (node (lf 11476983951) (lf 1117009263874179100) (lf 11476983951) (lf 11476983951)) (node (lf 614427) (lf 1004399483322499084) (lf 614427) (lf 614427)) (lf 3309861)) (node (node (lf 88520417992841) (lf 9371657637358869921808) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524816023577) (lf 954855485616783400) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638241445) (lf 792708304966385672) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 10330573028832560971784) (lf 954846689523630104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135164195684672269221896) (lf 954876376337989676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040730801) (lf 738678309751390228) (lf 16040730801) (lf 16040730801)) (lf 1116971880478433296))) (node (node (node (lf 2483101701) (lf 4496818220) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1116985074618007580) (lf 57727649128485) (lf 57727649128485)) (node (lf 680007) (lf 1117015860944044096) (lf 680007) (lf 680007)) (node (lf 8523817025) (lf 1044925280483213348) (lf 8523817025) (lf 8523817025))) (node (node (lf 10403029131) (lf 1117005970372755534) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 1008893184392396830) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241820749) (lf 122607358967856) (lf 6241820749) (lf 6241820749)) (lf 3195187)) (node (node (lf 7674638256168252850316) (lf 1143993478645383184) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 69823216705591) (lf 1116985074618204200) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139051561) (lf 7674512144379207122956) (lf 57731139051561) (lf 57731139051561)) (lf 3195235)) (node (node (lf 86871821664394) (lf 9371702677753190219800) (lf 86871821664394) (lf 86871821664394)) (node (lf 15772278987) (lf 900819985864589366) (lf 15772278987) (lf 15772278987)) (node (lf 13724918087124272316500) (lf 747687708834709540) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 89620398833688))) (node (node (node (lf 13221666949) (lf 107214598045750) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 954863182198259740) (lf 128104447385737) (lf 128104447385737)) (node (lf 2023623) (lf 1144027563506122828) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 7231979457584931782704) (lf 3293449) (lf 3293449))) (node (node (lf 9664831626) (lf 6198790635077291409424) (lf 9664831626) (lf 9664831626)) (node (lf 1466533) (lf 954849988058759198) (lf 1466533) (lf 1466533)) (node (lf 123709890896033) (lf 1004399485335765034) (lf 123709890896033) (lf 123709890896033)) (lf 3408193)) (node (node (lf 10182981044251920580612) (lf 79169937997840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 900819985864507436) (lf 1614019) (lf 1614019)) (node (lf 9150634525732254580904) (lf 7010501415318493364236) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195253)) (node (node (lf 8191210140627843072142) (lf 8264961083723387158552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100949364644900102929432590) (lf 7822347328837284118582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523800679) (lf 882796797167697958) (lf 8523800679) (lf 8523800679)) (lf 107214597963804))) (node (node (node (lf 22541666230281) (lf 116561319460922) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 139646432968732) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564368585) (lf 630578720192692232) (lf 14564368585) (lf 14564368585)) (lf 3375389)) (node (node (lf 13892837519) (lf 900799095143366672) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 1116979577060163614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 720654014831771656) (lf 1876131) (lf 1876131)) (lf 3375437)) (node (node (lf 10671562903) (lf 7822347307946563190800) (lf 10671562903) (lf 10671562903)) (node (lf 1026937276495052932) (lf 113254932676652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324303) (lf 1062926485121597452) (lf 69826438324303) (lf 69826438324303)) (lf 89619861569552)) (node (node (lf 1400995) (lf 8265042148516679974936) (lf 1400995) (lf 1400995)) (node (lf 123709085573321) (lf 1008916274136809530) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131113) (lf 936845490254381104) (lf 8121131113) (lf 8121131113)) (lf 136352529055772)))) (node (node (node (node (lf 1138823) (lf 92369915838504) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 927828389891653660) (lf 15503646887) (lf 15503646887)) (node (lf 102762089264516544363790356) (lf 113254932774976) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007277) (lf 1098992669026058320) (lf 2007277) (lf 2007277))) (node (node (lf 110512261177481) (lf 1008916280780783688) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040419471) (lf 1144050653250650140) (lf 16040419471) (lf 16040419471)) (node (lf 1810635) (lf 1062926485121818636) (lf 1810635) (lf 1810635)) (lf 3260711)) (node (node (lf 97316510998665) (lf 7822176171160722800656) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638576115755) (lf 819747495453573160) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443547845) (lf 936823494652919816) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 972865490711134356) (lf 711652307900809240) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 128107132035269) (lf 1008922871206674476) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638077617) (lf 801728704534691860) (lf 15638077617) (lf 15638077617)) (lf 107212584484888))) (node (node (node (lf 4630618117) (lf 113260637044780) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 4295327772) (lf 57728186064937) (lf 57728186064937)) (node (lf 974871) (lf 1008916274136842312) (lf 974871) (lf 974871)) (node (lf 3162371) (lf 9003056033251550101540) (lf 3162371) (lf 3162371))) (node (node (lf 11476885643) (lf 1117009266760155220) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132547092496) (lf 819741997895434270) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1843421) (lf 114359947386960) (lf 1843421) (lf 1843421)) (lf 3326259)) (node (node (lf 1543675923) (lf 7600878292670588829712) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 9371846801737359360040) (lf 17114325175) (lf 17114325175)) (node (lf 108807751456828358694338600) (lf 792721504743063564) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625)) (node (node (lf 1279072873654468620) (lf 900803493190008856) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 59928820162629) (lf 1008906378532094006) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007283) (lf 90170691354660) (lf 2007283) (lf 2007283)) (lf 1008895936929988632))) (node (node (node (lf 2617368583) (lf 954863187500105782) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915941000) (lf 4295442460) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1777753) (lf 1117015860944044108) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 882809985133166648) (lf 3440913) (lf 3440913))) (node (node (lf 43431850270731) (lf 684626312492679184) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443138213) (lf 900806791725056030) (lf 16443138213) (lf 16443138213)) (node (lf 1013431976714764448) (lf 1044957720908464176) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567)) (node (node (lf 14295408787) (lf 1116971880478670864) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 1008906378532012076) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 6494019602851450667020) (lf 7449960491) (lf 7449960491)) (lf 3252619)) (node (node (lf 123705863954577) (lf 900803493190123544) (lf 123705863954577) (lf 123705863954577)) (node (lf 8781650092566125265038) (lf 8265096208204882935862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 792727003643379754) (lf 16712130791) (lf 16712130791)) (lf 109964249595932))) (node (node (node (lf 79790579942186610048679940) (lf 136352529055802) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 1008916274136809500) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950553) (lf 74772361183240) (lf 16711950553) (lf 16711950553)) (lf 3490077)) (node (node (lf 26939175854093) (lf 1008885487810871312) (lf 26939175854093) (lf 26939175854093)) (node (lf 855784546461073558) (lf 9371873817837565493278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929278100447367282850) (lf 738678308946083848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 12282224791) (lf 9150539902853831098384) (lf 12282224791) (lf 12282224791)) (node (lf 4899528711) (lf 139646432968748) (lf 4899528711) (lf 4899528711)) (node (lf 16040943823) (lf 8707718963693170966540) (lf 16040943823) (lf 16040943823)) (lf 107212047745040)) (node (node (lf 10773348923201055662114) (lf 1008889885857775640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 123709085573265) (lf 136347495530554) (lf 123709085573265) (lf 123709085573265)) (node (lf 1121531563521933528) (lf 97867272749106) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 107212987269150)))) (node (node (node (node (lf 1335435) (lf 107213658521640) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 1144001175226662940) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117540287063797563540) (lf 139646433067072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 765702100364902436) (lf 2089087) (lf 2089087))) (node (node (lf 7379454313395251101828) (lf 116559171977292) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697633505422) (lf 8264898036627138740254) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728667) (lf 1004399483456716814) (lf 1728667) (lf 1728667)) (lf 3195179)) (node (node (lf 114910844559501) (lf 79168729874448) (lf 114910844559501) (lf 114910844559501)) (node (lf 1564735) (lf 9150404808059149271080) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 8560172030501967134728) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 1269787) (lf 9371657641756916432920) (lf 1269787) (lf 1269787)) (node (lf 7969930299079227113608) (lf 1144037459110920236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857454665904) (lf 1044923084413141012) (lf 130857454665904) (lf 130857454665904)) (lf 107212584615960))) (node (node (node (lf 9463472261) (lf 123156241842220) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 123151745122332) (lf 97318121824421) (lf 97318121824421)) (node (lf 1777863) (lf 8265096218100487585864) (lf 1777863) (lf 1777863)) (node (lf 3252619) (lf 8707655929791062081578) (lf 3252619) (lf 3252619))) (node (node (lf 42333143932939) (lf 1117015863829921888) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879653521) (lf 7822239229252087496734) (lf 11879653521) (lf 11879653521)) (node (lf 1040479) (lf 1004393987374891044) (lf 1040479) (lf 1040479)) (lf 3211577)) (node (node (lf 1220629) (lf 9371765723749927010320) (lf 1220629) (lf 1220629)) (node (lf 35738356228145) (lf 1144006672785178664) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257865) (lf 882793497290637324) (lf 15638257865) (lf 15638257865)) (lf 3260781)) (node (node (lf 10551960965571011592206) (lf 1008889885857513496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344237589254090412032012) (lf 7822320307239519846454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712114405) (lf 1044925284241702948) (lf 16712114405) (lf 16712114405)) (lf 1116976278525206552))) (node (node (node (lf 11208417415) (lf 1116999922186387510) (lf 11208417415) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 136347495383068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5973385241) (lf 9150539936938691559502) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 43432789794823) (lf 9150269686876188377104) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443023509) (lf 1008893184392560670) (lf 16443023509) (lf 16443023509)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (lf 3293509)) (node (node (lf 14295408773) (lf 8265042144118633463824) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 109955995090988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 792710503989641228) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 123156108132496) (lf 900803493190172696) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535523155985) (lf 9371954895824997842998) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114783975) (lf 882798996190953514) (lf 17114783975) (lf 17114783975)) (lf 113262784528412))) (node (node (node (lf 79791760605869320014209030) (lf 10939367488) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040468651) (lf 116553870311452) (lf 16040468651) (lf 16040468651)) (node (lf 16711884953) (lf 950373879711924232) (lf 16711884953) (lf 16711884953)) (lf 3440927)) (node (node (lf 10035244958226898321416) (lf 711647909854298128) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1107989974220062870) (lf 9150593953745941037086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 801728703729385480) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 13745439023113) (lf 9372062961325334003728) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 1008916274136809516) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 720657313769357326) (lf 1958119) (lf 1958119)) (lf 107212047908880)) (node (node (lf 15369314469) (lf 9371873814539030609944) (lf 15369314469) (lf 15369314469)) (node (lf 14027399313) (lf 1008922871206674490) (lf 14027399313) (lf 14027399313)) (node (lf 136905708339416) (lf 1098976176351641650) (lf 136905708339416) (lf 136905708339416)) (lf 900827138461597726))))))
set_option maxRecDepth 524288 in
private def p25529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c60588eb6883714440058d09005200f401c8d1d19ea0d3c20d836e8c73078c28381f68acf15442b345f9843e345a148cd110456345a12ec2c501530b9468b406180c20862005c63d0522343400585571a4a138468b82cf1a2618e41728eb4814f19243aa400b815218f468b82431a420b6c69385f3059e344c005851d1a4a029c75a425b8bf2110430040a78152345c1488d0d03ce096c10d80a71a220cfc33082e504ba0c4c760869c80170b3c0058d128c730a4468681e705b20b6c67a8d2702721694356863e801702a431e82431a420a4468681e704b60b6416d8cf51a4e169427e863f0c721a74396825f0016139a31fc0a90c7a345c1218d210be613f410d87350e9a14dc2d7837f1d7518f61488d0b1a1a079c054821b1a2e18fc1678d1305ce081c349863d0d5e0a4468681e705b233d409c82c70b4a3b1275fc1e70d221a7410486a7800e097a31fc4e301520a446858d0d03ce086c75f82cf05b2344c67a863f0272001c3534ebf9a2e342c1738ebe9d4b349414e8cf08c7f0a446858d0d03ce096c054821b09c2138c12f869f0d4218f431f8d170d261ac41738ea504093abe2ab8d248d4f0b1c75682048c6f18dc00642918152086c0538d111a2e0a4419f8d1b05b20b6c1678cf51a4e344c09c85a503d21a9c68582e7058e1abc31e86931daa081a353cd17014e3444148833f051a346a148c2911a363b5c0f282911a36345c12d80a90436029c688829319e23abc76f42918d4e18e43488d170152086c05382971a16090c148859e8d4f096c054821b014e344435382b49dbf0a5c02b8d1b1daa082231dc63b00193b660f2820704120bb402b8d1b052633c212dc0a71a223b6412d4ed58a460a54692429783ca0bac10382050a46015c692829719e1096e0538d1105b233d412d8029006633a476f8d2304d23b546864ed7851a342a12dc0a71a223b5c12d8ce91dbf012463f8c8101a23b7630d8615015d3b6e3a7875d0e6d3a8e1a5850508260d8a12dc2d919ea096c30b8d2684b716a40538d1104ce34342ad8c7f027e096c1678d131a2e054468e834f06de3a8c75e4ea988de1082356c6390d5a0b1a0a8c1390b4a0d2c28284130c820d8c063815084b7029c68882671a1a07ac12d40a9814e34440f580a91db60804008804919d2099c13a8ea91a193b6e05480a71a223b6628a8ed79a4609d41348ce91a1a012476ac0b101a119b63ad86ac8c97192c33641518b620544322c6450ea53b4e36e8ed18e921d42767c34f06dd3ad614d8d1a81530b6c69380a71a2207ac63f82d919ea345c054804904023a7c2878d1d1a42104c11b85f3161e3ad458940a99a2e0b3c68982d919ea0b6c69381eb19d200cc74f8d1d06961414209864106c602a41dd8d230a2a156c100825b8022098a054cce91d3e347416d8d270a0a0b6467a80330696104c1678d131a2e19041b181390b4a029c6888d0d015218e432e86a70e9a053c0a885af01860c4418782b2815302a416c8cf5059e344c09c82db1a4e16940f48d17014e344434e86ad04b6097c16386610aae0b9c68d8d250536342a320c1390b4a07a436c86dd0c721904356865f0ea20b1c2d78309029d1aa63ae86a89d9b1d6c3484ecb8c7e1a52399c4e70c921cca764c55304b93abe15a86910eb61a9a0bcc17905fd3aa675b8d2284b702a4133825a814f3abc7548eaf1d963b240534ecb83ce3b1a764cec70cc30c5c75f40a785b233d4757823f1d3e347416d8d270826141468b81eb1d92004405382010a1e14546908d2304f217cc686855304c21a7431c86609d933b240248d030236032a764cd171d920b9475f4ec999d20b64757823f1d3e347416d82cf19ea349c209850500760d2c68b8d130272169416186ad0c72197436c874d02a2053c1b185af018e0c441878b069d8f09e46864eaf9d5e3b1616d8d26858704e41614ec38d5a3b063ad86bc9d5f342c7578ebf859e344a75ec34f00a2146c1b54ebb8822104c68e834f00a2146c1b64eb9869e014428d836e9d6f156c1314eb588e2108a330c74d0b65191632286609d671d6c34e4eaf83ca0b6467a8d170272169417382c70d5a18e43a68eaf1d3e347428284131d6317c42d74eaf9a2e0b9c0f285a505b233d409c82c70d5e18f4349821b049a348428f82069d5b1a4c755c75d0d5d3aa61408d1a874f07a411382e7074d3a9e08d8d02874f0e9c752c009058d3a8e2378ea18972108274fc1eb00a2146c100455f8eae1a2a0fdc503007207ea05cc55f0172098a74ec4b508da135274dc1e700ae082274cc6531d2f1d8c33d4e958a261872749c4390cfe1d643874e91861a0c1418789a29d1f015428f82089d1b130c268862509420f42745c74b0dd53a26261847709ad39a673481d11d0f06b401343a78a3e082a1d0c3a7087e0e82742c47d03313a0e23e819a9d031c8429dc75f0e0514e629d84dd0a7139fe2588417036639f63828e7b8eb219ca73cc4ad0366133473bc6710ebe1c8273ac3ab077d39ce30684f69cdf11d426183ef1cde125c2694e7186f60f5a737c37b09860fbc1e94e6d898211ac0b3830f038a0634735c67b0ec619920cec6830e521d920c9c19d0886064a05bc0b704c539a60ba81ab03a1399e26081a11cc5399604c83a29cc70c9c730c16b038102ce25583eb077d02be05780b3094d397e28085091aa5) (q (ReplayFast.packedGroup 6 0x12ec254840514422c2c0a483e706ae105c74080d28147131c19d8690801f028c00780a48567150415945b58baa131c2da85b90c121a2a162c149080a0b1234bc5d50d2b131c348c6090c4d1a2e31286898aea15ec27b463f88fe065a31ec7630e3d185626481d5052117e60d680e103950cfe22f8405067d164e39387290da915ce2ec855788f6151c2ff45518ec61d82295c4c305d51446260832303520702272c39509c31c0c26fc75f0dcd106e3ac8704867f10640c582ed8e061d7c33342eb88ee0a42162c419056b1c143ac867303690ace2ea84c70a7a13dc30885750c490a7626386090baa18942bd85750bf60a6e2da85b909ed0a5e3948682852b1d7c3384291896e135a145c67b0ec61b32144c327060a380213fc1a11cce09e60da82618cf61d8c337425f89863a7212ec4b908e21082123c5d50b8207de23885fa81a7119426640b1861e11ac0c640a98bc2189a030c4fd0bde14ca002c1ed0a560182001c0031a22002c684800504e6348c1328d0d03de09c40588ce8800f011c0684005800634440028d1b0016342468b822b067e18fc20d4003800a346c0698d13001634240f180a91a4e141c2d28007062e343413e827904fe33c46858d2500ae0bb4291820d0d221a4c3ad875d0d0e1abc16380030bf207e2003c0d31a2602a469385a5001634240028d1b03c6091c68680071a160a0c0fb8cf10156098435087570d620972003c2471a1a034c68980a91a4e16940058d09000a346c0f182ed058a1acc3a486970d46097c678828b1a4a155c291800684bf02ac02b8eb504c1091e0698d130152349c2d2800b1a12001468d81e304fa09e413f8cf11a16349417680570a460b14756820c815302a427082891a4a091c12f42898aa2097e30b8d2283ef09e41428eaf1a1902a60028d1b01a6344c0fb80a9000a346c0698d13001634240f1825f1a4a09fc142828b1a1a342c678831700ae02ac13086a10eae1a542fc820484bf138c0028d1b01a6344c0058d0903c6148c68582790506343467883170156098435087570d620b120fbc6171a46091c0fb8d24848f001468d80d31a26002c68481e304fe0a141458d0d1a1633c412f82ed00ae1a84765820c83ef185c69180051a36034c689800b1a12078c123875d0d3e097c686827d04f233c4685805705da07dc106425f83c60c5c1368ec8848f001468d87450cc107ee08680c883ef1a5431087570e8e15ca003c20d000e0982002c00500163424148825f000b002c68481e3000a342c140828d05360a646888d0d1a4a33c413286390d421d5c345841a800b002c68481f71a1a0014691826d03f5001600281fb83ee34340058d090836137c3438cf10eb60a7475f8d24800b07dc68680d31a26002c68481e304ca3444143828919e234942ab85231d361a44349875b0eba1a1c39786171a4e141c2d281f9000a139a0fbc0d31a26002c68481ef04f60a546888d250a463b64348875b0d0e106c13882730a2233a2069c00b1a12078c68b80d31a2208ac12381fb0d0e1d6c34881f71a160a5c68d82b31a1a0a4c76f8cf085670a5c68d81f71a16091c0fd86870eb6345c0058d0901a634441158ebf09be3a9214bc1f71a16091c0fd86870eb61a743488d17001634240698d110456078c1758297040e081468684e10d4d0a3e23d85fa83ef07dc68d824703f61a1c3ad869d001634240f1828d05360a643aa8d0c848f034c31e8d1083ef345c0698d11067e002c684822b03e2078c2728d0d051e33c41598ce90162348c2818273056a091c0fb42b39a2e002c68480d31a2208ac15944e59a2e034c688833f0016342411582650c7e07ea159c27101ee07ec15982478d521a220fdcd17001634240698d110456106a069c1fb1a2e0b4c35e8d270d0e1a342f8875b0e921a743a8800b1a12034c674824704f6343413585070b5a13940058d0903c60a1c760425f9a2e002c684821f0502342a069cea7019f033c00880d284a711fc0cc424784a6164c68d824705a6345c6908d270be6096c1a08b7484a7002c2c98d1b048e094c7638d231a36345c1a08593048e34842fa821b00161af4344875d0d7e0c4c1298c8105a6096c5f58285065e18543148c32848f086c68b800b1a12091c68582eb04be0d0418985f105a6349a2c9c6c103f7345c0058d09046634840fd85931a451b0668d800b1a1231fc64086c11a1a33d4136826b1a4633a4681811b1dba033a67acd1706822c1a360cd171d6e1a443ad86870d7b002c68481e305a60b446938cf50a0e00e40fc44dd88a6066212fc1e30d7a1b043ad87490d221a34103820509ba00040fc41fb8016342468b81e3043e342c1418cf11d8e09e468685530156097c35087570d1607ec1688cf49d8f002c684826d1d8d3b067608cf09dab0b440cc4ebf8aae3afa3aacd2519e218e62ab8ec08837002c68481e30835137e02b81e309be082426e84e103ee1d5476044df83c61a44349875b0eba1a1c34f81f709be3b0220dc1f70c7207d42818d270836348a762c43f08823a32760c0ab04bd3afe2918ebe9d7712d42104eb78016342413c827b1a16346c10f82969d6b1384106436386960eec1b14eb3815e03423aaceb30d0d1b7e38e86de8d5b3b3434346618c4215ca324c34b08260d8231fc6890d520ad231ec1f100163424138826504e633a468685119a46) (ReplayFast.packedGroup 6 0x2ddc5838aa51dda19943b1867b1de12c1e30484ad097602a45a681691d6a19a43ac8723099a2db41f583dd12423ccc5b7463d960e2a945ba80a50c7a3b7c5b94e7180e63c7231ecb5d034e12b4552862d16ee182423184c1105a20c47a389211de62dac7388b6f07ca18f47784e71898e16041bd83f10c4a18a473883d1075e0a1c51085430b3d3d1e3048aa509823cf45b78ef10cf61d8c38f84cd07ba2db2778c609098e3bc45a68ead8bc23ab279ec4c70b02189422780e91a152c1e5838b0916e51abe264837b07e61aba583cb75160e2ddc5ae8f3d1242118c25684bb034e2db406183eb099a3d163908f438ebe19c40db4f418a6201cc1ab83949e7b05bc0e98e830c123ccc5b781d316ea029423184bb02de1324416883116d614c4773837316da0eac79e87630dee0f2c1e480d50ada072c31281ab035a1104689819a9e7f12b425d81a7092610146868b709e7b1b941c6835716e23cee2398d0c8153132419c80a89e730eac5b64f37867618a279ac5c50c393cce264858101ce18942278d0a9e633b743724f2f899203bc7384f2d880a105a583cb7516122c1a795c0c3036d3ca626184d709a63c9e20081da9e4b0c3418589c0867f052419f4f2397063c0c790c073020d3c7e14a86ce9e3b3b2408286e90eb2195a78dc92d17262e2c76bc2b101ba070c74c8ed6852f0ac406e8297068d34864da81a1037a11ac77686670cd61d7c3a586710dd626d42358d21096e3c6c2368b7109623a9a78dc9b50986135c26981db07b20ff41fb8b6b16de01d478cc37307253c5e1ec84c113420fd45b58b6f16da01cc06e83730756030c08083cb1dba194a17cc4b305f13b7e23c84b70986135c26981d912420f6426089a107ea3c545b58b6f16da1b9406e837307561d8c76f4f1593420fd45b58ec916dd3c4e09f825c9e2311fc2fd4f0f8bb23c362de85fa9e1717542fd4f0989722db41ab8b709dd30f642cf85471dd11ad635a8643801a1c743214d0d8b8e3432783c16703153c1605d812c9e0724bc0618b8c9e0324740618b509dff04fc0da4efd89820ccc7304efb8b06189277cc405027e106277bcb6d019e030c1f58d409deb0fac5b64ef189823bc2779c463098214c4039881707da1c7c39187630eb219ec3748393086a070418f849108393bc67308eef863e1242776c16706223ad2775c5c90b9a11540b98b4c9dd32dac773c3e716d91af61bd86bc9dcb0a5432a4ee395622a9426180a508f2135c26981d911fa0ac41ec89a107ea2a9c5558aa900e63b2406186ed020e196e36b865a9dc31d1432b4edf8dee0f2a76ec7630ded063e0378073136d061e0c7842d030d348625b853113422daa584c4b7098607545844491898e3482242c491090a06d276cc7450da13a862058ea0885710b421582f29daf030c1ef81029d9314c4233807306e60f8c1c94ec78c5e2e7a760c6331d7f18c45d04ebb8886114c2fd4eb78bae14f42fb441d8c5a2dda1b2c36508393ad60c5818d027e052403a8b7116d63aa620584b90b8e3aa2750c5bb1d413abe07281e09d03117c7404d0d881612e46864d258a7a16f42fb4b1582922dc412ec5bd04b92c1e3168b728d8339ac0e040a5960e029426186c11a4a2c542f086091d5b0cdc3134ea7829206d273dc4b3018619a473d81b29d4b057c0ab802685f3030c0d942f785ee114c17c4e9d8bc21a52589c473032d108620585c708412c462618b08814b2c1c0528b130c662c42741c0951d05346e2618d229a27022c04180269a2311f40cb4b0f8ebe1b1a585c40506ae105235cc7630d712c2623c84d6960b0dcc54cc7630e1610e2510c5db0bbe13da4d0c4c307f611d426946fd8e961bf2488c07103191b065108b05160e1b045878a99088202945898b070c5e028c58a46c1960a02945898b071442244454c8e670d021d2c37e86331622130c26084b70d81244658280a516262c1c1828d110992344c58881d503ae24444d08a21096e134c1fd8b0b019e2c2400780c300e23392688ca21160a346c54c8d11160e2c3e22b816b014a2c4c1828e670cf61d8c3328633162211e423689a1161e3a060a4818a9ce7130c1484d11960e02945898d25162a131c3198d109a4b02943178b129a3728840528b13160a346c22b8d13162211d423c846d1612268458781690612101425881490316199c3af8703082e0d5c5854d2388021362690c5830c51346e2648d111a2702945898633160d34461488b109a1b05742104d0b87f20f5a67ac5d90bf533c62a08b0d09ed320621a818898ff01c40c44b0d8ad2183430e48198356009a40bc46107da133212ec40b04b91d562058eba8d0b1b5c34240a5960e16f412d80a5162a205c40c8631162212dc26184770a8214f426985fb0b22174c739861c8ea31d6435d47478e461d163ac86688e4f175c382c5d309ed1b0626983d908020fd41fd891116162c3458483ab01ba0dcc1e546bf818611a4038837318de063421c86650ec61c2a35ec58107a118f626686118c7a19ea307c6110c1e13da359c40f0c1e169a357c0e707a51aa620584208d4f05ac28842978daa0a5c0e146a388161072350c7290e4d02962de85d5014a17ea34fc1a70369029622b847f08e211dc23d80a48d3b06d4348c2950ccd09e60d0816704f20702345ce6b031516e60b38510814b2c445878b091342))) (q (ReplayFast.packedGroup 6 0x2abc1928607097e0cf45ab85d11cc605ac33e867f0d061d7c3ac87290d8e1aec3b2831b05e6188c12c8635840615b4150423d832a029414b858d05d60c9430381a716122dfc41f8841011624ac1588073068e1b3436786d10ec61d7c3ac86c50ce21a6c18c82c10b7a34343858b970a5a12c411e869f03e604fc17042eb96d22d9437b84bf098612dc17584d303420cac0ec83f5123e2d8c76b8b608b1b163418086310c6916362468e8d095a12ec2c6863117062acc2308ec1099a1c7c3b1867b1cce18d2760c3e717193a3619283210c6b3c3c5ad458d8c6a12b43188849108e163425d82b1102e164c1a3448d8c622da214bc195014a0a5c21e8441091a1cfe3048efa8e073c7c1a3448d891a11d431e46798dae19e2246c48d1d821cfc381846d1e4a3b8c31789c117023a345cc4ee393862e0c5cd8e8d80ea33ae25881491723061c348869e891b11e431e4297832a029414b8f25091a1d845c88ceb16ca069c3b38e8c99d72e4479284bb0c662d9c0d3876715620c8c771448d814a065414b8f2519d63b9c2468edf16fe2d9455789bf08d201d40b3818d1cd61442773cec10e063b7e25b8f2899d71d9c6754ebf896e348a675c0a5032a0a5c76084c91e4a1c0c25b84d31a46003c0678ceb125a2e2c4e0806f01863392675c0cf0c5e270c5c1892f1e0601d429882b119d6165c6714ead925e0ac449783470da61d2c32c8f22852f0654052829717223afc756876116ca069c746830d17393a363b08b65155e0c8c2608841107e182426385830c4a17842ed85df16ae3b7c731892b1d1a19ea756c609098e12ec3198b671562069c1918ee306023ab45ac4ee39562210c4228609098e12442c183370c4a2d642ed85df1cc63b7c33d892d1d1b1d8c1588e8c9dbf0ffc15e859f0b3a150c763c56909ed3afe0ca82970ece2e42743c5851e5d2e4631e8761896e268231ec63d0eaf3afc5ce463d8c663b1a14bc195014a18f43b084c70eae2dfc5c08b5f096e0a442698b09061a069c0ec83f5154e248c5bd84c106460a5a3abc761098e06540528b91096e0a442698b0903b20fd477184c103421d5c5b3892d17262e2c1918ed68eaf068426083d9061a14c42338e610b9217847388e870eae398c75ac67b0ec63a3636683468eaf2d4c3ab891c9d0f0ac448f8927123a0dcc353816b0cf619fc3b187590dca1aec1c9822305e539c63048eee9cc318243584b918ec2182426380a5032a18f45b28b9d061a119c3b38aaf09820c8c2c186250b9217845ab86a702d619ec33f87630eb21b343878347056224ac6868f3d172e2e442028373087134861ed8b888ecf18243754761832a18f43b08b810c5e2e0a3b0c0a5032a1cfc0d38703098612dc2698b0907b210041fa8ee309820c8c78d862f125e2e54158875781ba39c239fcb670c5e2da2381cec717391bde5b28b09154518f6760848d8c1212343198b80891b18cc24681a70d62178425684bb16b20c843758ab11cc219ec3b1871f102e18f479e892c8dd7131c2c18f368d63131c77d463d88c212b425d8633099a0f845c946358c622e0a2c6c08b125d14be3ab86b0891b18cc5b343b58ce61d140c341958c7a0ed45b98477096e130c26983d9032a26d42f38b5d034e20b441880a5134210041fa8b6b1242003c5b78b6d019e11a403a84bd0966030c1d58c6f0c6a1d9c3a4873f091a124c301860716ee17542da86250b1a17da246c3ab06e612f438b87150ebe1d8c37386f90dde0e4c1e483c30a5e159a1dac1950c7a02944da84ad09762d740d3870316ee131c30485d50c4a15b42c08b6f0dd611c423d8b7116d60f841b980d3076a1c7c24687630dee0f22375c5d5106220b43754703936a069c3038761169a3c3c238847b16e22dac77383b58292101423284ad0976034c73c871f0e421d8c3af87150e06124c20b83b516d91d8630389b508ca12b426584bb065e0c1c2e881691d6a199433487630eb21d84391862301a615b41ec8ee9057a07843604c798baa0a7623f8f0c832b18f423f882d1062029414e819516e6130c25b82eb09a62c240ec8aa51e2e248214ec47f05391bae2da85fa832b18f45ae80a516ee1bac4908195154a31e423f8d211e1e2d32690c4610662181c25684bb034e05ac2e88efd0cf619f433f86830ec61d7c3ac87290e3e1c5c3878765099a3cfc31183d907c20ea4244856d16de10e4262837107a11bae3758c7996d631de2a3870a960f17642ff470b8b7a096a375c4ad0976118440b807307da1c8c3ac86e908fe20b441885bd1d6e17ec12d85d30a5a33c478483948d833bdc490419588fe20b4418808b83a605bc26482bd01ca072c0d581ad1a26065400381288107074c0b784c9057a039409881cb0106022c0d58e868c7b02945ba863d160e2dcc25b84c3136a0c4423589a116d601d43608b770c12348455280a91a462d34490800f0b9a05a463c8c771d6a3404332866b0ec61d2c38586eb08723c54764837109a62dbc22085811d191b060528b750c7a2c1c5b984b7136a11ac5ae81a7097e181c76f8d23154a3bb40b383310d813b7e4da80a513422dac03a83111242003c76f8f1507ea1b945b78b6d019e1d8c25983ab01861c5463784929dbf130c269846d16e212c40a481870cce1d7c33881b301862db2691c4c303ae348a583c9b5062211ac5ae81a70c5a) (q (ReplayFast.packedGroup 6 0x86c740816902ca36b472382b70d56157c29781f5058e38b416a8e549cff083c1534e799cd22dc2109c20f05fd05e610981789cd312d4236842486e30afc39086f10e3e3b74237854b07e60e941d08b6f16da0dc41aa83ab07960efc06a8f049cc733b42558b6c9acf17c420c4d0b8b0233c6304862499030eac1e44b638c123cf25afc4ad19d91d7604b854d0eba0e923adc6a30d5215140934123824607f623881950b761d6c12d854504ba12e40fe47638d461aa40af836a8eb7153412d41fd8d46049e027836a824728dc4da8b7108be12c40a487630eb6048c0938b6d03fa13345b981d707fa2a945b5816713670d5c0c489b185da3cb23adc763146e26d45b881490962117c0ca8b6d0eb6025c5b583571e5a1c1c3848e8b0c9632041c74817841e0bda1c9cb5f07251d8e51b89b516e212c422f806516da1d6c09381fd099a10045b941fd96da26d45b881490962117c0ca87210a763cb420c81fd06ae16a45b5875f88f615341d1875d889e17f23adca37136a0524258845f032a1d6c79687010e1214ec74b86790e4213345b981d7154a06840b38759837e06cc06a80bb0eb11d6e1aa83570e9e2daa3acc2b902591d3e2a683a083fb06540fe82570a9a07fe286836683fb07fc0fe8ece8e970dec1ce4195832a28da3a4c30713611d0e29e8cf088e712f44d9415588e6055213cc4c104f10b1625882c48e7713247344731880a39fa397c4bb1cf11cb622d8b628cc3147433046bd87e21af2394c4c51a151c7625d88168acf13ec2b343638a020d8a161c1e905851b5e1148e8e8c47075450841c38982070a102c1e504090b1e0f482c6859307a4164420983ca0822106c1e50419081e0f2820686bf0d2c1af436186960d821e5c4bd079510662028418882b101420a41c78982071a0dfc4c1037d071626081c4879f12fc31143cd897a0f3a1e4c4bd079107e625e83cc83c7078c0fc41f583c607d2364c6d70d9119de39486768e2b1d7438a463b8eba18ea388c75d0e9d1b6e3ae86da8de71d2c37946598e961962371c7590dc51c3e3af870e8de31d7c37846cb8ec61c42362c7630d890de636583788e371b2c39d46e18d961b82327c71d0c9d197e3a4865e89cf1d6c27346378eb618da38cc75b0e85139e39684e68e2f1cc427347158e5e139a249c71b09251c4e38c84928e231c54249470f8e2e124a21cc71108711c3638984388dc71c3c21c46478e1a10e21bcc6e306f10036323800c9a1b147c105c1e5041534260b581c189820702676c465099b12ec2664b918982398a1b2c4b906c92c1e23f8b068c730fc474344918c121242148c4c70521169e01d8ea289b3079c31c4367869e0d9a1b6c34f06d9103e20785a6816f07bc05b420183d6080210cc1ed0431135e26184d889ab130c26b44d389861352212c4c309a5102e2058424883f102c20f44238816108a1b4c34f06d10dae1a7836a87a713141e944db8986136a131c1ef04c50f5626283d487a313141e843d7898a0f5a315c4c70c55189626386248c53131c314400b801634220e7c4c9039d072e26481ca839b13240e64627898e189a359c5db0d6502e60f780b896c70fa47a04b5f8a5a096a5adc5fb04b63adc2e98cf083a313240e849b3837e123c1e543f386f60fcc1d249b182d2034e23284bb031a1d1c06947658a8e17da04dc03f01350d9620585c306c91cfe30480a88def15a451045278a4e153a37acb0f0cf918062ea80a282ab065c0cd81551a2517e626485f886df11ec418854707f618042ff844f073a0e9428b804506dd1ba62ea85fe8d8f1ca437a46bb8b52096a26fc3731cea0e3c26f86f08d6305cc0cc469b89c20e3233dc69d030d183626081670381123625881490d3d0a5e306860b09ed063e0ca80a5052e063c21e844108fe11c423b847b0cf61cfc24646838eb21ba220bc40502921a7c73e84168cf72dfc5b28b97137e19c603a830b19d51236246830b0c62270a246c48d0c623b8a0c7c297031e19a6304858d8baa1ac2175c3471db2063211ec56b1d8d063e0c78c77052d063e14b8195014a08f42c682eb0cf6063c5c18b9f138601d476f8ebf001e033c7818ce4831f065414b80a5064a1a0c76f84b7032a029414b858d0992134c75f83d91e1e19c4158818f068e1b4436987590e9619a432c810701863c044dc8b7902d211a40c6467191a2248c492891d08d201d4259816919d6063449486671d421d7c09f86710d3d1a0e2c68b7f137e01d46758b971d4204fc0c386670ebe19c434f84b3171119ee0ca8297047a02942c682eb16d226cc5af8b6500ea130c25b84d31dbe3afc1ec800f123e2d8406782b10186338c083858f0cb233b43a586210da60d1a175c2eb09191636180830b1e1e26c2175c4ad0c622e0c4e18ee300ea3a8409f8b90847b0a5c0ca80a50b1a0bac11e83010cf6130c25b84d3161210040678f0f067a2d6c48e8f010e160c9415885971ac119ee7878b56847b02940ca82970b1a0bac11e8b9f098612dc2698b0907b2100455983231d5908f60528195052e163417581a7097e181c192823d0d06130c25b84d308020fd478780cf067a1a6c15883470d9a1d8c33d8d6701863c047318aa88d37249c48e88fd124a398c25983ab0cfa09fc3af813f0e2e3a84249840512511a0e19284bf034e2abc7878b570d06398c1548eb48d07) (ReplayFast.packedGroup 6 0x153637986748a8b096c2a6854506d5157e4da845f08361aec20c452f9ace061a270c6270c4a0c7c2b681c503f212ee37e86808763035408042e980d224844da82e90ec239a45b88b6d146e033c0a480c3076111ce24783be881f0bb40c343f3866a084a1e4c5dd059a103a1d8cb7116da01a449089b516d601c41f4835719d234bc6bc804106d10e4e27b8383875e15dc1e8438189c21052189c67f0df611ca174c06903c10ade510862483eb10d41c7418386f60f4a0c0c169061206320bfc373079504b638a8736822301141b4406980d20f64088812d0eb1051e15f80970a9604cc09883a1009602b4068412d96da044403483d9136a075c5528a3702ce12cc25b876102562dac5ba842508d211b45b881490a5e26ca095c4770849044603483d9032a2dcc15f8b6d07ce0f745b58b6f012e152c1f983a108de0444099804b1d9e144c2d0411180d22dcc5b683e716d60f640ca80970a960e841ee8b6f057e077435780e7076204b402580d081c71bcc383408d895e0232034c0690802038a046c3570d363cb2042c46d1ce501a6034806d879226d2034c08501c626d4034806516e6398c39186830ace28da034c06d136a01a40c0817f1a0101a65b98085136a038c51b8e630e461a0c2b3818500d102164da8b7308ca038c0368195105a20c40958e630e461d140a38065010a0234088818902c6059c55285f91032072a0a3cb730256051c5b881fd16e9051e5ba8a37095a26d42328e630e4214ec0ca84191e5a16a41aa875f1a2d04ae5ba89b5027e2c5451b412380ca0e3a071c0e3096e01b426b80e3828e0ba45b889b516e61194091806d032a36740c18b7506122d3451b8b5f0e3e1c8c74b874501c62a940b3812b00ca0622071c15f105a20c40714183828e01b46ce82e916e226d45b98465032a20b44188a3716be1c8c3a281831a060624042816302ce2a942fc8ea4830726d45b9806d02460ba45b88a3716be1c8c341871f08ca12ec0ca8183097211c42e0875d16d632dc351835503ea2a641c685c90a5a17f20facb6b0b8211c41c1875b1c29051e4da8b7308ca12ec091806d032a06140c08d03012e2dac1898309146e2d7c0a3871f03ea1aac079821b057e0adc6f741f5996e086c2af8ecb03ea36f412782411c2a37442f68d0d06ee2a62189c13f05d22dc412e8b7485d32dcc4da84650e2e0ba409184a9099a1c8429d8d6685d32dcc5ba82e90e2e12a44da846500da065468184cd012e1c843918b6b0a761a0c3a28419031216a421a839285d32dd438b8b73095210144da84650976048c036819500ca060c2668d9d0e3e1c8429d84191e5a0d54282874f16d60e0454c85a306260ba41688dfa8627065410d85ad0626029c361412b83421cbc0df80bb01aa04aa3acc4b709ad1d0623b84da8e2f26d40a48a368bd70eac1e54141891e0f2a091ce0500db01b420089b502462dd40a0806d146e2dcc2568b5f0e421c8c5ae82950d06069c0da856788d604fc0a48b710972171c1de840b08de0d545b5838f06e60fe45b7414180da10040a0442186aa0d5c5b885c70d4505064da8141030a0f2651b8b73095a2d7c3908b5d052a1a7a0a0c06d080205021dec13f084105e625981491d020d5c4d8414180da28dc4da812316ea2dcc2568b5f0e420a54034817f0eb101a65af87230e8a1a0c39086f10e3e3b74256846b105e20ac740818b16e204fc0a381410972171c1ff83f908162dac5b78b6d06aa01a41b98e75075602fc1c683bd0792190c3a0856681c3190c38b406d946e26d40918b7508d601b42f581d7096e2a940d0816701c20c245a681790c1a19fc3a28189027e05245b8846d084103862f58a3700da048c5ba8e7903ae2a944da816708d60634333853b032a12c40a48f2d01c2025c68bcb6b06ae2db22f5ca37136a2dcc2568b5f0e420a542f587598d3e2d722f5c9b502462dd45b985eb06122d3451b8b5f0e461a0c0ee806d08d606544168831027e05245b884b90b8e1aa4205843f08de0d545b5838f072a0dcc2f98b6f1d7a349c07383d305c2021404683b10596009a2f5c9b5146e2d7c39187450d0612b4036812316ea11ac0ca80d3030e10d409f814916e2171c25c840b1a2e0d5404b838f16d501b651b812316ea01b40eb8aa51cf214be4da816703421304032846b032a1014258814901c23a041848b4d0a5e2dac0bc860d0cfa1a1429d8f2d08320e042f5870c82f30c7c0bc8e9d16ed14be25b837188ea10920bcc33116b903860d086650cce3a5c14a875880db28dc4da812316ea0654416883116e607742568b5f0a5e2dc425c80e106122d342e3806d02be038e0bc841c80db26d40c28195057e0194079821b06e236ac2058b6b056e01b4355855f03ea3af46d340e1832a0afc2978b71136a28dc5b981dd00ca048c5ba846b105a20c4723817f16ba069c39780bb025a36b407180e09c8f06542978b71097226d451b8b7316be1c8c3a2871f1dba12b40ee806502462dd4235818b027e0dc42e386a908822dac3168b770c123ccc3128b6f0ada0dcc79c83c89c5b14341b5417982ee0ce42f081790e7603860708ea48b5711bc354452f936a28dc5b98b5f0e461d14390853b0e3e12b425d806502462dd423580f3032a10140a48f2d08320d5401885ab057e14bc0c185eb15320e045b5854b074114be4da8149032a)))) (q (q (ReplayFast.packedGroup 6 0x3322291c0570a452a6e5908a9b06562c927a6c0570411148e29182089e97130c26481dd19513d260cc81dc9e8f1c7c490c45912413d0e3188a9e99b714d466bc71b0d31332602d80f0846708cc66d8cd3045e331211bc47f0bfd08ce11b8cd70466330a11bc22b046e33221ccc3991d793d06450889f004d3cfe23884b90b761a8a1b7c57d06fa0f4209ec3df06dd02d609e80b5004d18462148435099a18440e04f3d808a14341cd836a96c30104050491f923e28d40618b60807b00e401e80351a593c067808a328e57196c3954e8788b23a1a79cc0c3020d3cde79b80c70182250a79bc8eb018a296a74acf430cf9170e25c85c31d2a1a8a799c6671b430a540d8455d8172157405bc0b7094d06ee1368da0837312cc06381b8836306c424381ba9e5f12e42b585c30c393c960fc8f238906133278ec04d08150bc60f281e905e1122634086fd0cfe130406e83730dc612241e54f1b86e61b8a78bc46b03150f5e1eb83d508a2128c0e8441d883a3a0278ac3f10b02167a786caa50a693c261398e208743025c1d04f058dea0c620bac1ab02ea07320a3c3ff028d3c0e06183571a593b060b48ec09dfb01c40c3468b8292117c0d0868a9df7030c0714ef788ba119c4f64ef581ca073a779c5830b353bc67458438867f12c40b4833e830311ac03881809ddf0dcc7494dab9b56071a345c16b0d1634221d0c54b07fe0e82774c4631dd13bb60b3868b0c193bae0b5816913393ba622e846b14013b9e501846518cd3b8e2e585cd127d3b5e0b4818a9d970d5c7964ec78b9617345ef4ec182ce2b0a756c35701c53a961fa84d69d470bdc16a825096db16f423b8b5a8b7f096c22785bf074a2db41ce4ea18be235a274ec167036619fc2f887451d013a3e34e81889d1b14f412d470588f60a3c75b87049d0f18444904e7988f6151c1ce4e638022027272ac4771e1d391e1d58dad8d9619ba399c6e10019019e3998067001904b609685369b5712ec1e64b75892e10925b8c6f70b39026e02e809a96df1a243124b6d808a3b3a5b5c353094d2a9638d800c820b01cc0824a378b022dea490c4a909991b062c083d08d5f12a438e45ed9e1e28ca224ce97036501b606e806d03f10dbe06e8100857f03740df41b383521aba04cc06f0e9101a615f806908f239cc03482bf08f207640ea8921154a28dc0d08b6d0966030c04c8b6b07d20dbc25a8e6907ea2dbc1d5837301ba0f2c37c82950de206cc2f68e7486df0afc03481d912422db404c8b6b07d228dc06184b303aa2a940d0847916e2063c202845b06ae1cc409f84b7136210945ba83f516de0dcc26f80650891026615f806903b2248451b8b6d0186075455281a108f226840c783fb0132152c25a83a1074a2dc41b783550d822dd409f845d0e61369e30484b303420d5c398813f1e8619f4373838d072a10d403281c103320c7c22986269acf068477e4d278342070268bc0dd02fd038e2578e7501c61052686c6cb0ddd32de37f868503852dde3378e971dba135626a81be889301a415f81d5154a076449080dd098211e426181990892058c18945178a2e0d9a15fc2bf1e7601a25b9c71f09992d760b8809e969b15ac1b54b1586f60f420aac5f902a913760d081b4857f2dcc15f84dd027e2dac5b884a908b22db41f383570d751bde2b586f6936b0eac36549b380960da2417c453032d137615f8b6b16e62dc4254845900d22db41f38357099a1c7c39087231dba14ec3418415146e063c4d88b750bde18b41ca8b7700ca18244178625088213724d8c5490e1520c606e81c2905f15b42c08b6f105b0dcc640482b88fe20662a485fe81db0744075c0eb01da009a224c0690d8206640b184491dd61b8a3afc7350a651d6e30884cc8eb318243a7c5d50c491b0621f845103310afe5b98b710952116451b818f0a960afc3ac813f0e9e2dd45b686c107b20ffc2668921019e1c840618d430a7610642f98d3a8d8328dc0a386c08eb301a404c8192857f28dc0c7854b00d202645b98b71095211643ac875b027e2db415f892101860fac2668721052a06ea15fc54b07fe0afc1d08257009e1d7628d8ece8eb701a404c8e848eb311f4228816f074a0ffc0ef474f8a961c2a3a3c3eb09991c96229819a8e2f1bf439246c382de066a35dcf2d0a761c8426644d5886a0f2a174c3dd190107f61aa875e832b0cb40d48d0880db123c0df4069936a01a449082e9146e01b435d84b70ec22dac26a84d700e211b41ec83f516e22db45b784b101860d5c26f40d388ea0fec26d406d96e61b0c03689b5146e01a44908b7316be1c8c34181fd16ea06545b884b9095a119409f83bd08de171c5b5840b00e20d541c78395086a17d406941fd832a07f45b8441d8e8e2d7a0cacb73146e0ba40348717032a2dd451b89b516be1c8c3a286fb169a1074397c6090abf178419b8626832b28dc4da8149095a01a417481950a92157c3918b5f0e2f0f6436046fb82d20c2474046c380d23bd449046bb85d226d4232846b16e614ac5ba44e586ae12bc2728f2c8d5f0cc430646ab8e8a0c4a066c0ad01991a6e39186830729060e1f881828b47152412d442188ea1352174c069124226d417483d90b462dac0388469146e078426784d107ea2db45b780c30966108426f45ed86aa04fc20f45dd886a06322d1c2e900d20fec0f045678786) (q (ReplayFast.packedGroup 6 0x152c2cd444988921c02431c8311c8209cc71d483184ca09b4725475788fa0d3c1a8854b1cc91d2e0618d2c858b178416246d7866220c2360c3d9092a1b041ee83e711251b0644e83e1112117f61a78351012a11f41cf457f87f213e2285c50b0c6618c4465450b911a18b444745079abe35bc1348d5889f30d4c1a886c0892b0d3c1a88e78889b12a47a289208897218c21ec47f1e1d0e6e126828685eb11fc20683510bb20b160b9845485333a1c0e0428d869e3cfa119c88106ae221a116c8a711360d5c45e422b861e3c5a10fc3f10e95087625a841e840b03040618aa883cb117c162412188f20a4208ac57f0af213da089c88f111618b4446410f841e0bf2085cc2d185218b461540f997da2fa43168bea81a3079436b409b822e026a01cc01301a100d601a80f9007205f408782d905ba05740898cd9198e3d7c10f839b01e632d408a810b18fa04846514113806a00e408782d105b22a74089822d197232cc654822b195d044e26484c7067a113422580350072043c16882fd041e0a3414c8a9d02ba0b7416c817d0986029408981df022a03cc1028cc5068a330a102c39b040a31d464f8121805e0482102c265068a3342089c21d195100e607c8035098e132424a843d022608cc16782d305a21aa47b18cb5067a0bd41718ca5195232ac01c839b03c61a1c766820500aa015c6388cc919310e6e27c85090a0e337c0258ece8467044c07c80350896131c261844d099207741198049196a2a7419e82fd041e0a340528201195e32b428a8269197908ce26184c903ba32d426184c903ba112c263844d153a0cf417e820f051a02947a5821d995e0994656411381f200d426384c30992125421e821b02260b6416e82d1008e0774659821f153a0cf410e822d046608545b0839b0d46058400e8006843f3da410f4113843600d426384c3099207740898cb3061a0c2c2858529941618c4503450b889610f42de85fd05c20a1e287823580920802089c0f9059e044a10fccc719aa08c47b28c7c8227131c2648cb5195232cc19e821f05ea32aa07cc0350896130c22684c9063e32fc17f82fb041e0b4454d810f01f20c2c0ee8cb2821f130c22684c9087a3d4c0cb40f9898e03e4195832313b903e626384c9132e0c944cf4035806a044c3ab8113046a043c01a892b01f2130c22684c9087a0b640ee8f5703bd044e11a803509861324143811319050a1e11a84c30992044c11a810f006a3284143834119450a1e294850b193508d663d810f806a08d40878c99196a32cc1438345195d043e26184c9021e2d2c089c11303bd2d2e0878235006a3244651410f846a00d4087875799420d1464f410f898613243ab8cd503be043c5a54757898613243ab810f03bd1d5e3ab8b4b898e132419e829905ea0b3c10e8251014908d601a8f6d046a130c26481df02260d04650452984d609ec64e449d8b4a0b2207cc0f9093a326c66182670526330224ec27104d6327c1498cce81f3320c6478c8b04ca0a4c646403581f214a401a84c9098e12745a5833d0896113410782fd059e32ec12845fb85ba17ea5a5c4c70986132421e833d1e1e2d2c3178631168d2d2e26384c3169218cc5a5452981f2324401a41218242078a24ec03519221272285c4c3089a132421e82d91911127601a849d0436131c26184c9087a077c0ee833d1e1e337410e822d0a520bd465c809505c2142c2a74cdd889a10f416c8c930331127610d849d098611342648495087a08cc16d82d90c3a14540ee820100860662669c1a90c1932ee26184c903be024c0ee4c938a1e324a65cc4c3099206440ee4c93849e010c100424984923d9a648c4c3089a132421e81dd1e9e3b5454e4c8983ba3d3c0cc4a9d8896131c22684c91ea100d601a8c930682324201ac035125708d466a8757868a336211ac3430682334a090c05319121a3a01aca9d09861134264843d01e604843ab803512563d24225844d05a208d2495c7570986132466c8c7d0462014c4958cdd0a0e078c0ee868f02fa322632780769257130c22684c9087a0b747a447578896130c22684c9087a07740cc82d905a2331c11ac2fb197d03e607c82bd125632ba07ccc89125632bc63d823501f232e42cb8cbb0896131c261843d196617fc2fa875698f732244958caf18f632d47b6c341196531ee22584c7089a132419e827b050232b41358ca918e70b3c17e492b868a32ca11ac4c7098624bc318892a845b08b411a8cc3046231d211ac235045631ca116ccd3198a08b463d4f6b8b6e13da7b4ccd90456331a7acca6b14da18b45374f5383be04540cc4ccd95ba0d5c56b4cbf898e13247ac8cbf1eaa332e7a98ae2997f3d6426384c9156e2ee4110c3311745087610e8cd31986087c665421d843a32fc1158ccc843b088410e8cc49ecf14a402e82189ecb3d3c65a4f63898613240ee4f6180a601ea356c19d079d148e35685229ebf2a7465a4f5d88c2303a7adc5a50b593d662648f59156b0cac194832515693d6626384c91eb22eb41918ac49eb3131c2648321064e2b5254ec4c30992077a54dc4c709922a6c26384c91eb22a741988b309eb3131c2648323064a2a827abc10f03310a6622584c7089a132419e829905f93d56199832f158d3d4e1968bec9ea30cf414082fc9e9f130c264812103bd082e02a820a9993131426480ad0212) (ReplayFast.packedGroup 6 0x17e35b80a70b590016002821900be1152291c52303c53dd6694820b1a713d8e00b8011013d3b5e2d282c6816b0b9c05a4e2d865609e25aec3031dad0dc61fe837092230764588464588d224422d8c4ab07d633b2207c40f0c4d0fde76e8e9703423d8a18bc4b307de2a7409f83551c5a06c2073c3f701cd065e0cb8b5d0325082e09c84130b4a053c32285b0833712a425584ad14fd02d6766866d0416138c163405b9c02376c18b8df68083066c0cb805b008202d27b2c1a902d60cb40e34e9d89f6147c1c585348893117c2588e9d08923d526d2c3d9053135462eb85d309ee0a6c7ba4d2b8b021d6201ec03d1b4a34ac01d8d509b4b00cc01b8da49e4b37146c784131b753c8e2e882f2993b39dc67644d59dba3a5c26a44a3897a12ac4da44518972182430e43cd993a27ea073c0e70946075c24b849b07a611440e541c587ca3dec1e6871f038936ae0b781d5039d00ae01584fb07760e241af474188021d026d3c1491dd933d60a48278991706a419181c2956b21343e7c1730bb21f82214c42906620c8c613442997ca0cac5fe41c5838a070c2168f6480db3b7474b806c820b0ac408243cd8d023c9437e842907991b5e55a87ce8947075c251409787fe025a313c45b1915184622d8da682a300dc0a8448987c612220bcc45f02f1137e1ed84de89c30cc40d480dd07ca1b5c3088f2283f311c42dd8cf4837f03740df81f8890f189c18f80dd07ca121c216842909c2123c6d54f7b87ca150a599c54704b5245e48b807116653de60388b3689cf139c2d64f7780de3dda3a4c0750e913dde183818c9eeb150412d45439dba3a5c06e8141838a070c21a81408a7f150c29f84f696d710345b54f73855e040a7b8c173021d3dbe04386b084573cec4a9408981123a12108c1670455018e10880629edb0abc15880a49ed701940cc439d8a960e727b4c0d519851b6e36d873680db0374036843507993c8e3408e970dfa1c7c79183ca890f1894313856d063e3c940e18487091e133438b81f89ecf0f9425584cd0e3e3a5c76e8f628e8f12ac3a34f65890e13327b1c3ab09ab037426a4f5f9dba1c7c6764f258d023a5c37e871f1e493bce15e8ef286fb0df4394437b86f63b9a315c3370c560bfa7abc21500c51ace2b682a2833b06740e346898d661a22392c4410e493d560a484189ea702ec0944f5197ce0cb45da46a98d52102c2378ebc9e9f15b45a54f4b805e140c0f14f4986ae228a79bc305061e273a795c2771be50db628d836c9e2f05ac19381c4825304a409980d507b20f2a55ac32b1569346e25b8d1a9e2b171c1f74ef78522110434a4ee781d216143944ee186e60f6c1c741bf8dfe1a140df4ed5880e10241adc35b01c1025e22784410a96025a765c3e7181d141e2b1850704de09d471d46f58dea0c6a762cf1f036d3a8e06183570e613a6616c82508907120c0db4e87811e05640c944e789ce1d3273cc4b3018e06da153c20f054d32ce65981c29cd70b041704e6583521b5a72bc0c1036d392e657858107ea125c24c83d1089e1892416c3db105938b61d58d2d8a9a0efa161c66d0585345e1878eec8b430ffc2d04b7781ba0eac5bb81b699bf19e437f4cdd8186159c6414cd986e612ea110c333044133461ab8cd099ab196c3844cd188ba12bc20a4ccf86ae395a664cf3b18d112ee06e83ab0975144e2898366998f17147b543d58b0a0fd41ea4cc587ea39a265bc1a90646037465b8754998716141ea44bb838a12ec65f4cc187be39d265fc3df07951d561f483ab1a2d0fbe2368754873f11d41bd83ef073d32f61fa8b9499770fa40834cb98836105265ac20f04a132ce74c8102995f16041fa8ea51d8a1092217c4c1085d2d2e2f08624885f0eac06e83df169606fc217870f0cf91ad635a82c6995b0eac3e64cab86560c9c5ef4ca5857a0a8a04bc097074932061d58edd0d9610bc6404ca399462fa41958c0699470c8c1988c308bcb13c427985e5105d26a6125823491bb26a403988dc84af0da41b38ebd008a143412b431d8b1218920f4c1e703d20c721e2c55b04c50f061e08483078932866508331065a2f7a650cc0706662ea21cbc3971c59327e7708100993b28141ab89f2846b146411a42b78b020ada35ec58501d20f5215bc6bd1e2a12841d78543056d326e362831a99330f9c62143b180ca0ec2648c3f1192132261078ea2956b0c9c1918bac8f9f2ad43e78ad496970eac06e81bf09760f2a058c32302ce334c73580b0854f160c19b82a6905f0d4420684548c570a14140862a8fc71104417406382e2018a3f0c1f103da0bf21d1c09516960e8a3e7c32319111f3620284af0e1d0e063f087e3004d02063e787cd004d01fe1c0838c800301fc00080809923161458a4c8f866e17840b98212991b0c941908a5489a705dc19a81ce89470fdc269843f08860f4c25181ca991712bc7654c8986420c94562491f9e6e247a641c4b31e55139622d84e4811b116c0464c7d86523d5226ecee91dcd0de625684dc869b0d341bc4b61898e2d8204dc245013531ee2358ef698eb11dc78546bd898e1af21b1c03706c51aee22c84a90d750876236821c98e312dc095436588de0d925b0c40d06a211fc2ea8454969713c427685fd0a9d2a7623684b50d452a6e22d84671171265e12582008bfb0ffc2fe43a3869e0d4423e83a29257))) (q (ReplayFast.packedGroup 6 0xc40158de30a1e0a1c1008d35009a0b6c1dd8d931bce08c42d3402b805e36c416c81fb19f600bc6d88e9f1bbe0e2401885011b26054469a802b04630b6c6f384130939054674f8ddf0a0208d46f384130c921b7476881510b65029e0fd8cfb005e36c42b18de51bae313c05382871d3e378c6ef82d9071208e46c98ddb032606144d340a7805e36c416c821b005e36c42b18de5189e012416d8de709fe07ec67d8d93005a08c46ef836d08220b3c6ec8ddb027216940c2814f0cba198c05a80a71b8e16bc1218eb4893b376c3208363859e3762118c02d005e36c416d8de709fe376c1678185041637620fdc02f1b62158c0218c931bc613ec0fd8de5189e0b6c6f38231043609046e38ddb0a3e17cc29987351d9a3d346c2810982120332118c2db1bce37946278c931bc63a7c6ef82cf05b237646c98ddb0b4a00ec2f986b7070a378408cc1191be507ee0178db11926378c27d804312be092c28c851b1bce377c0dd8d35059e0b641b141bb822e06ea017c27304da375c13b8d35005e33ec0f9c117019d06ee7b180c88097184c30c80af019100be0f98e890462158c0258cd7005e09b413b8d3504e6375c2818f4b0d1e1b7c7bd84551bc1012e2b1826d1d9e07ec02581bb030a376a0f1c1390939012e139826d04ee34d476781fb009600bc6eb850303e6078c343868d1da23a246ee82dd1bcd3776336817d05a23764758841102c204d405a8ed71b8e0b941408ddc9d63169475841fb84da09dc69a82731bae140c025802f03f6078a767c2311bb507ee347864f03f601dc07980ce83f7014c6c280ad815a07ea6ddc07d0002014c07980cd1b09335e66b8dba9d1336dc1368dda99af38441368dde837706ec6c94997882216ba1b1cd931bb2376c20980370c820d8a4afc043132d01160228b4c91b3257c4a6863112c5233666b85368c37186c06280c71199186e46c80c11315185e74480c1018a2a0a2d5c2d90d5105462f98dda81fb37cc06780330a2a054416c8051008616ac1338d931bbe33ec07e86171bce104c30d870e9d6b17cc6f14e8992d6031c47c45ab819e37cc2d586171a8d16ae06780330a2a05440288df30b5216aa30dc61b1d11145628a8d3504ca34c228ac27104ce36c20a8cdf30066033c16d82d902a214542d5cd47059e34e416c8d291a7634fc01d84130a0a186c105840b030a17c41a28ce11856324c12d4151859e0b6416d803304ce379c6ec8ddb1b2605446ef85159d7a3aa43ae4033819e37cc6eb861b1a6e09ac6d986170a2a0b646ca8ed3059e37a46f580331d9e16ac75e40339bea36540198ded08163ad2769cdf51d1201446f684130e1e03040628a7e9d6b104c28286410e1e03142d34df39bca033c6274de59bca09d41378dd69bcb37941338df2989f34dc6a282691a691356542814115e23ad44fd863318b212dc23c8911084a25b41ec83f5189e2e34241c0dd0342030415781030ca6195426a829509053ad60a08af1034211ac75a8d1706462fe275aceb51da5050676981411d7e25b20a0cb8d1db227ec5428eb5061e03040d886730e8a050275ac1491d6905060a081869db32c24769c63318b13b0e075873a9d6b2c4462a414180e2050237cced9068d05063b08c3880d71be433e814080cf01ac0334e8980a23c72269c0e509a51a2e19383030d1538762588149064609e26d6c323060a3ad40ca4dab86e60eac7a98e74838f05ac2e88333038d182e30583c896ef05247964b6d8b7a31d258ac4b11ea90fde2e38a9c827b030c1fb865302792c4609f8f14944312cc0618cc092f312fc2588405034e12343038dac82b711e425b84250b763cfc12e815b12ef0e5c12d497583b214aa045c47f0115136e0ec84da855b0ab4790408f811e06624b7c1a101860f7c5bb496787ee19ba4aec0930331254e2b08cc6928b0d1c14585b88bef14342fb43a588f60e92020c16f008124e61f3892082db05b40a9863e92530c2c0a48075081d156e5108e60816f02e42ad80b6921326c40c748f5864e0c8c5d541c78912071a162c4c705891e1e3c38db28f1309bc70e47879bae09ac69b41ed83da07bc1514717896e109236dc405091a19e438646c9896e2c422bbc82d08c212ac36444fd8aee2c5218ac3151d863b5a1b0c02d09fa0e2420983610db614da352c4b70d491c3e06f89528dd3110473041378dee162c67840df826e037c4ba87890f0e18c4319897912ee17546788d0b0b6a15b44b7828f12ce0f744ae8461105a1b2638b84cc826f037c4ba84ad11e9037e09b897916da242425b8caf01bd04de25b8b6d121218bc4bb81371d111a963528c708083075423c80411b551a9630485d5063a16d430e41cd88ee1ba2020c0410399190e0b48309031513665108cf0826f12dc0de81db08f210941fa80df925225ba05fc323075612cc0d084c10d96124c387866f0d0a1b2437c81b70d3e322c288831b105a00cc05f813701be136432186a49253259c1d588f5096606842608945125239e433786791d2e0654288893908621cbc249860712f12db67698b6d12ed3df614a8e789da718bc3b3897896db12dc3c4878716d93abe2de8b5a93db05dc0e68eaf03a1245e2828ed291bb237448b807500de257246ec8dd13d93dee1db838706bd136e23c84da9da7104c3248ed30b651ade20986491da616ba22ac11f019d) (q (ReplayFast.packedGroup 6 0x1d7a00ece9d0e6a3b340684009807600a4015802f00863a246df801d1b1e09a46d980310a020d2c00482d31b6a04e402386d91ef6165c6de4047809636041418daf044a02d2004c26f1a6209a46d9805706aa3c946c7818504de34c41348db300621b74370865f0ca2053c004805b019d007601780431d1200ac01d82d105ba37141348db304de34c402380ad1b02014c00e8db50b4a033c02380310a0203cc08f8dbd070e3dec36e86e11da2194403c807b02fa0c444cb816080b703cc08f8079070e36f202bc0310a02140a025c1e70156014c31b401d806214041a581e7003a04d4064810d023e36046de80ab00a61ccc7bd4043807600a402182d905b6386470380311b3e061402582cf1bf9012e280820a808700ec0188501005609bc13482d9008634ec694818505b60b3c7ba8d4680870b640188501050e0b6c12682cf1bd636546fa8de9030a082a01dc029005609bc134803b008633f4670839b1a09010e6498df103e6350a01dc02f19ee00bc01582691b6609bc0f98d30805314041a5802b04de154c134802f00520dfc1c483850076079c16c8ca7195236cc6988cf700b6011c06480cd1ec6360410d824500ae147c10486930e2a012c6e285a505a236d201dc02907120dfc015826f04d200bc01d8d8f19e636646948d950496010c4d48117001e027c0cb82cf1b461f8c02e817108fe365c2f98d9105fa089c1738b1e807700a41c28389005609bc134802f007636cc04d8d30809b3b3410d82450a3e0b9c103403b80520e241bf802b04de09a416d803b1bea341c6a3824b008606ea01dc2cf007600a41c2838906fe1404015826f009a026c6708d4104960494007817d1ee9026e067805b822e047c681404d80520e141c4802b04de09a42b18d3719fa04646f74029805609a401780291b660b6c16c8df51b2a08e46f54029805200ac2a981e702120d7c024823504020b6416784e9009a0b7c16a80ab01360b5c28f805700b637fc70482e7044e0e9c106405b8a020d2c02d803b03f608c436c85f30c6e04e46fb405b9b2e36642d285f300b5026e08b805d0136086404f81731a21016e28f822702590136084802906be0b3c16c823500b634040268d0680b70424014835f05b208d402d822905ad016e014810906be08d416c82cf050a0a0411d805b1c1a37fc1728e0880b700a4084835f046a0b6416782850a0201340fd805b1bee1b6433681e2850b368c0268d98847700a4084835f046a0b6414182d500a600ac0558285050200c416785010696079c1618dff1c12386c09c823b0a3a3c32161c109059e0b64280804d03f6016c6fb82c30db10d7e015810904de0b6416d8d291a8e08e469d404d8be608c46798d970b4a013216bcdcd1b2208e46ea42d59b1635fc6c482398be608c2084c02b04de00bc69881091b5e0b5414082851b72370c11c83b7093908e6280823906bd0b5601881f319ed08e62a986d90e321982084c02f021233dc114c22904710426017802b04de34c408b8db704de34c401f851f044e0e9c74d80cd1b0100a6280802b04de00bc10d82d5005200c401d8109048a147c16b8d3119ee363c08b8e89019a360474d86990e3614dc2f982dd1b890b5e08482450a3e086c280826f04d2092c16d8d0105ae341c74d85f31199042610d850104de09a46d98cfd05b609040848df51b9237ac2f9851f119a3a6a16ac02b04d200bc1b084e30a3e0b546d98dc904820b6c6f5836319f90b561b0851f09c600bc12282d5047e373416d804d1ba90b56017802b04d209bc1b082d50a3e091402984e3043614046988e890826140e7bd849d88aa36f2209c6e10ca201f40c28d8f05ba01346e242d58a3e104c24e851f05a9104e2718db302120b5c16d8deb06c701346fa4361843600ac1378269005e104c1b18db302120b5c16d8deb1bea17cc1b082d91b290d8e2098363005609bc28182d5847e34cc16a8d828a0700bc2098363093b36041418dae8827086c1d3802b04de00bc74d84130e72193c24e824500a601ec0798503047e143e0678d308a07033c699449d843600ac134802f1b663724019824101e63d8467e44138436140429a43bb847e37342f982db1ba909161228cf9047e33da122c245049636ba1d3c50119b50d8e10d8239005609bc134802f05ae04241258d311b020b7e01f8117019904266d98d371b0e010c08442d799ee33f46708cef05ab012405642398a3e0e242808cdb01a108c601d8916814f1cdc38885ac809b17cc280823b0b5a3b6c29c402b814e377c280802b06fe00bc0268db083f700ec324404d809a0b6401d8d92814f00ac1bf802f1b623a7c10d8ddb014e33ec64982411bc6371c27d851f0a6a1cd416d82cf1d9a19b46f38dd90b4a0e9a053cddb005e36c405382db1bcd029e0178db100a23a7c10d802b06fe158c0538dc7047e090c6f28de3189e17cc29c82d90e72364c327802d030a36ea053c02f1b623a7c10d802b06fe01540538d93005a061403e864d06c6054609c80b4814f00bc16c8db0805700bc6d8802b1d7a377a015c0a7005e36c4015824d1bc608fc6e3851f03f633ec02a8ddb043600c41c481511bce0b7c16b8d931bb2061409c807d016a19320a8c38909f617cc1b085371b261cdc16a87111eb63762026c2d905b6364c6f382310c9100ae0fd8cfb005e36c474f8ddf0a02) (ReplayFast.packedGroup 6 0x266079809900160fa40bd80cf032e068406180690656061409581af03b504ae1fa812b1ad6125c1a28cc301aa32ca0d7c839106e02b40c74197801628f41fa8c70830b14ac005417b87d21d5437f86850cb601a406e8099001611dc1958f17020a070c05281a1146605462ec8818826b00f40058ba1156204d45cc84b51cd2268420083f5170224b45c98b8b0eaa037437f8685148201a40d0832b0385053e2348c7e826b00f45d0800b026a24b4034832b096e1d845c08a41096204b44e08479084a2e2c1ec83f501860d5c5c98cc10a861bba09ac03d1742002c20084db14822704034812d89620524716410989be030c52040fb81ba0f8c1b981670d561912078c16702f100f601e806880a704b478b403d801612dc30f809901e200f43b08caf147228f402988e701f62c2450780dd14761d5437f8685191628d207dc4b7195e28f43b08a3911ce260c03887671306239c0ed8a0f1dee037418f8e6c80a7002c25b8ebf01f500f63b3861f0132053c30f809901e200f409a810900a6002c3b0818f11fa2ab40678aa9040a0d5c15d82571ac5053e02980f1007a04d4084818f029e033c73085e1057605446af891f1b5a3c020a8c00b096e11e421283d9060a17d45aa8b511e0218420a7c00b01ef12dc07b405380a6002a09ac10900161d84491805300161d8455384b7195e2dec5be84b112de2de2084c00b096e03ea01ec00b096e00f407dc91101ef1ba4794405388da042201ec3450686063c00584b7007a23f43b08caf0342248c493846706e603dc0e186810dfa03ec236847901be014c46840fb801610941ec85eb124903de0058761124612dc657892706e623f426082a901aa0a9c730891d088217245c8816b02121c3c34284050e1900f61a282a9031e086c304800b096e130c3978e610b0604d4220804d01aa03dc07d82911e5207b406786f71ae2339430e859b1e7a09240c882db1ad2355401e8d4d1cbe148a09ac00b0e5e0d0c25b8761195e398422085c9084a0f6409a8b8515562d4c09cc4b30186068474a8b90826b04d45538aa315520dcc0d383ab1906337c65f41358342150c0e1866f19062de45a88467025b05ac24440f1801612dc5208caf17261d9c55880f1084a10045c5803b1259042625b84250522171c03b8f3b1e2a057c35181db07fa2d32078c00b088211b423c86951732270418f80428133002c084809918ea1f2c3e485b48033006400f80f103d9042609681091719046622785d3072501fe22d835707b60dcc03f410980162db40058c7107b2063c3b085a302120fd42008b830b520462096cb6d00150496181833e823f0524038862719aa3ce208ccb95125e0d5c22d8efa822f06840f2410d9cd20fbc54e804f072d0426424884700be2e6a068c16f156503260d0837904c2070205ac3eb053102b64158549057635442b485790b3502ae12c8c9a814f175c692409b8d220622005c00b00d218f404d8909147d026e034800b0c6218f404cc9091485017e25c84710b762d6a005c0690b06017c3198759108a33c442186f70c1218a418f8b4b16b2002c3b38b67156206a40b5829914820f640c7802985761672005c05f001602642e380288133002c02f809900d218cc421884508a21bdc73040998016017c014cb990c6601a2005c05f0baa1d642b6809903ee3c4478589bd08f62df46858b870052002c5c740998b7620f441d85b480fb0c0c03d405f8ece017a03dc16900f312343488e8080bf2abc5b2805f0baa1a5c63c85bd063e26fc51f81f71e16334c5cb847b0cfa05245bf853b0c4e2e2202fce6116ca2abc2f08b57065a2e74420883f0dee28fc03b8b9700f2017c0c74079937e0c2402940778b8e114202fca3f0bc22d5c2298441155e3cec5cb84b100d209fc09f87e30332024c0ef405d803600940bd882e80b71be43224057868e0a2c733405586ae137a005c4ab001500a60148a3707ce2e12029c1a108be369a028c1691eed01360108025035e2daa025c07502921392023c3eb0131010e2588cf4807712cc4b740338d222d72018c0851e4e39a2017c467091100b61a38593124100ae1ee8b5e805300a41f08d2080532dfc1ee8b78803b12ac266400b9ebe20b2004c4771dbd0006017802b000209a46d982bd005e00ac000826f0a1d0006004802b04de09a40008ded1a7e380c16d8e130736383c2f982d91b360b3c6fc81390b4a13fc005805f058d002e17282e71c160a046e74001805609a401780511d3e0b6416d821b059e002c6f58df51b2a37a427f85a5027200046f7801d1be2093c1218cfd1b920614016815100aa193432e807d029e0dfc208836c803b04e42d284ff043617cc00e8cfd0482372428f82e70a660b1c7558736803b17cc014400180a23a7c10d83971d7a1d741cc80331be20dfc2088cfd01e617cc2d781850002193c3a9400b8a360b3c74f821b05b60b64137895f049a08fc00e800b08aa338469d8d431a8e34a469c80311a65002e70a8e051bf6385c0058d9d1ba200c617385f3030a04e418a401d9d3e08fc126851b12be0b3c10d82db05b2154c00e8d9f1c3237f46828e071ba6061401684ff02a2015439e864d00ee01f41f48564803b3a7c11f851b12be0b3c10d82db09f6007412283bb1baa372c014c38b0a721694053401d89f6086c28f801d1a02341c67f85f3009a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec12181a703ca12340a484b100f216a43398295082e0c2c3a2872104b606242a4882510420e1c49042438fce18c412187f2854f03c40158285054e1f9c31887f30baa1d64360856d12421c7c76e85bd051e1f6c41687d6854f069c0f280790b520c0c18585a310350a1611d84770452065c0968231050a0a1e44a807d10a10a16143816906060a12143c8590ef207044294285834e00540128021003601e43878f4119061a443224231802a0094010801b01020e043b887db0fae05a4181845f0c8a01c41ab866b1d163b82096c3fb092900ae096802b0462130c25b804d0c12093470e87f2846308c41258e1d0fcd08c62dc8e970e3e08c412286c116bd08c60d48323046100761ee801c805703c4096834f102a182479f84c7100a1f1c026848d096e0a5440488010e4200aa096c17d0c6204b40048808825b05f400486310fce04b41254281897a0d3c4488f3f07561f3444a424f87fe1252126c34f1e7e22f2125c34f1e7e22d2122c34f002a0094010801b1e7e0e02121c015004a008400d808106721a5a120c0751a3108fe181807884770d3c2e08a9c844b11c42ec882e839311c42e0842281e31f7c442823b0f660d3c07888ab0c6612b44578f3f0d8222a467681490e420a5434f886c81e3221411d87b306a610342618225096e1d84449823f115e0c3c31788b10c12129c0cf889d01e210043c28071076a0be2078c4c306a612dc2068609094e08ec3d9871709ae39a422088a90d2a03c40e48802847f1d8444984b704761ecc1a780150042006c23b852b1e7e3ca40eb88a9113a032c3c2809d01860d5c0388ce6847722141a78015004208ec45584c3047e22c412088030656090c0ec87df0f0a18bc457876105ea3cfc449889d019622a40618357067a35d2121c23b0d9222aa120c23f116208ec45584c308f205bc417824110aa1764457862f1109090611f823b1156075423c816f09860b8c29585e4847f08ec4558479047e0754148423f847622ac2618239896e08e211dc885047622bc3188c79116108ee3198884847318240264235869e0fda118c1670d820a62114c5d9044f13240bb882e844b0d3c09f8149043a22a210cc4b9083d08466a68d5904da35ba106c4b9161a1a8c1a784f68417031c060896c840f12b423183dd099a3df43904201823a033a0fdc1fb0bde17c47248e2f04e235b20fdc1fb040217d471982711ae5080671b82711af907ee72985f51c9907de7728f3883e70dcc1ab83ab1dc23cc41e541e78de60efa0f1c3731de23b820e0c1a708d20d5c06181490e6105760ae8b1282f712f41ed8373080a12bc1ab8647153210e437886e50dfa05ea0ddc5b70c1506be58a8b770a0a139a073c5d901cd04f62f0862a81cf11dc40c40a58b820fba04cc3df027902360b780e5039500f604c81c10016023401e87611705023604c803d00d218bc521800b013200f4034808d0c5e2e546628b9b014a0c3c0d7892f01ce2acc70e8b68835f0524038840f171902960468099007a002c25b81f3013200f40058479084a01a43178cbc811b01a40d783e303760dcc04c8467011a01c41c786ed0c9600f4005862f061e290c052818716222e6a0d7c03d03c624bc521808d03760264233800b080239a45cd84b102922ddc384864b00d2084475f8ab282f73b840328daa811b026401e808d03e602640e0803d001624bc068c4b7122102360d781bb0132119c01e800b011a04fc0bd847903c6290c25980c31442137c37780651dba06643aa80d082f7026401e81f2811b026401e817b011a079c0f9c1c11385079e0058085013200f40ea80690c5e2aca046c3e3035e06ec1b9809908ce00f40f18a431736023406185ef01c505ee1f1803d03c6290c0d0817b035d06ee005835507ee06ea0f1c1c1013106ee04c803d03762e6c0e0c62f00d106ee1ab81af813200f403481098c5e1352052c1490962119c0528f190bea17bc0c382ed1ea9029637386ed0a76192c2974099813202945c58099014a002c08481d51382075c49684b713422e0403884691482030c25983e9019e06bc26f8b9307ea3314088cce9022235e20d7c00b0132029425b89a117020d541ab83f71731042604c800b16120264052800b010a2e644e0845f096e348c7528421125a2e4c5c08b8b00e212bc1ab8108832f075c3a040a580163afc5848197014a06bc086c5bb021a096a0d7c00b18e20fd41ec8477035e063c2f641af801611dc09585a30a9216a42ff85d9169e2d4c5a88f0116aa11a47564197801631c41fa83d9096e11dc09589b9032e26dc3cf879d1376260c061805f16b626f42d4835708b6038a052c00b00d23afc095830302d2029449287770eea239c491817900be1c3a052c00b00d20c0c75f8b0918e216f4005812b04b6168c2cb80a5001e3db40378d0e826b05dc2ec83f28133026409a40f58b52038a04cc099001611dc0958aa715521fdc3fa8c71096e2d6c02f83d908020fd42d48aad11fa2aac257835708b60eac1b9841501c61c043838edd1d1632fc07a8ee08133002c23b8099106a20cc0d7418589121b8c24582be813302640058477030a1ddc3ba81af896e3aba0c2c1850015065e4688185880231c204cc00b025602620bdc96705f104ae23b89a107f6151c2ab84b50b7d02660058099147212cc09583f512de2dea095cc710015) (q (ReplayFast.packedGroup 6 0x22441d583df0966320c061896f0cea1ffc37983c30ac62c243d687d70e7e01dc143409f8802136c73487ad112a387475f87fe810300ac00580810056002c078809f01e200ac25e84f309ea13c427686330c5e225c40488c908ce0dcc0d4872f1cc2217422085c902d62e4433f86e3080a22d4050c5c70419027e46088111132142c23081a9114a007438f8e970e5e2e4442f40818102230404cc7670a150206319862f0ece2322015c00b01e20d3c00a84f109da006c4468081103e02843bf8099022621f404f854f0a6201cc7648d1f0dda1a0c3258723037e222c015871c837f0d3c1198085043a075409f87ab0622061a089c0990ece002c2858761111502663fe81a901421dfc005888d01e2026444584631ece220204cc081103e02843bf80f10faa220404c80730ec221f2050c081103e002c446801509e213b400d8113111603443d583110ec221f42a780a10a620902089c00b0a16002c04080f1111a1d9c3fe811310fa0dcc23186091102007438f8e971dba06541748f4f109d044e3b3881f111a0e8c1ff87ab048a0c4444083dd1c090206005888d01e20d3c0df877f02261eac068888b08c60e8443e83e10a1622042558b73110218241a783a110fa0dcc74b8edd05d215b45a58080822706fc3bf800b0226093a12fc40103ae097a089c7671d7e044a140c73f0a15093e0df877f001603c43fe834f074221f4446824f109e0a04445872f0a150a062008e690faa221c224872f111d093e3fe816703520dcc235817d097a0d3c2e68309065a0654776824f0cfe04fc12286e31116101410e8886849f0c242e6816706e611ac25e81950cfe32c4371424589960772121c4c7096e1824584804c837f002c07881bf111e044c3ea81a70c0e090c43e83730faa03cc3b484bd069e0d2400a80211102032c1d583df018612cc122821d027e0be43378edd19021b2c1e585710ade101c2048c9501ae036c1ac835a848b220425983ab097a221c11984051a1a2882121c34f06a2090a0dfc1bf044a222a121c47507f60e72112c4c70c1212dc3b3804c837f002c44680f107ca118c01584cd0e3e3a5c3978081909e06543b387fc805712b43ea400b8056002c4458081037e002c07887590ada18242ea84870c021ff20e4c1a7095a2d7c0608f448103002c44080f1037e08941f2800b005602040e48607097a0d3c1d584ab0f5633b43908f3f110e1f340d387d4844b002c015888a83931f0c46483e50fe6069c5af8721052a071c17c88a6838f0d3c09f8149039222f20dfc0810056002c1a7888b0f561dfc3ea86c1049e3cfc43e8887029208cc35d4081801600ac040870b0faa03c4445877f07ca0054010801b1102032c06185490a8e207c43e809f080601cc67441898eb6349a0aec2dd0fc5020601580f100160204445834f1e7e221c20287d5034e062476e888109460574416418991160f847a38886810317f443e402b801603c4015808112ea1dfa040c08104861ff2040c4c305ea213c25e834f037a06a406e8f650d0a3cfc25b87d5009a221c30184050962124c1d588808057002c078802b0ffa220411d88870f561f540a48025002a058401081970efe032c1ef80c3038234bc694887d099e2682015c00b01e200ac63883d90f560204200877e81030d3c79f8887095e059c1d581a9010206fc0aec6030c0e15b43a7888e8103059c217405d84c60a7a015c8810017002c0ae847700ba00ac78787a0805701740ae84c300560894078834f002a0094010801b05ea3cfc4ba808110b21de4258896f10a50176078800b005608940ae805d098606a41a78015004a008400d81891e7e12dc0268609057e03740968f41114e224422d81c68313130c0d48b910312180c25b804c831325d409683ab035212f433e86810f9a0a0437e82450eaa12cc0c4870e80bb0b8c23b84c3035212f41a7805d1e7e17543da87c3032a181c33e8cad0f6106261a7821d096a04fc488827f0ee1057601582250312002c07887b902ba0a3433488c8851b092c30383ab035212f425787cd0cfa2e44732885d0f1a176458385fd1e2214b444b85a900fd05760c488a28057062400580f1051a00ac12188c90c0e05740e987e70f1a069c45184bd075612cc641866f0d961014125415d8056090c464860702de12f43f381a711460eac259815d0c7e22d409f84050d9619bc0dc803c857f25d43c142a781e612f41d584b31906030c065866f190a1b2a146c7b9032e04b411d87970eda1ec43d687b5034e320c1ab82858cea1bcc510424383aa14aa112c189001603c44048799069e04b44ba88010ffe1dcc3e384b30186069c0db86750de628841ab8f3f100906260c482250c6219a440a4225844a0c8c0d486310d82090c334824c84870a640b1816b16c2112a112c00b03121e640d48323069e1b0479f86310f6a1f0c14c869702d60cdc3d041898c62180412687f30d82069c4908721052a229c73c803c805705bc5b0400b81e200ac14284c90016058c21681690486062442e8229044a11ec45a889709623d2420b4189805603c4142800b02d2090c0b186310312123414a87210d8224820c4c4c9049a175441784710e7e2162005c189048a0624078802b050a092c0d380f100560a1400a80250042006c14686c116be002c3908f7d1e810626078802b050a117c15382e30452) (ReplayFast.packedGroup 6 0xb12150c03905410d0e2d18a0c867f292c5248a4d00fe293a19cc4af04750cde2848522858b0d44162800a807316140058114803f007c01c43158c0e1b2a17ec4bd19590be62de8e8c85c712841b78296858b0fe41e9426984d20b1216ac47f014e0a6c6a88f10858b0b54712426584ca0b8a136c35707810276136809d1b8209c46a2426d9b663cac69b4241848209b2066c4b90815012602480cc84ef0cc4021426d858a09b413b878884db352c1368d5685c70b8c713426990c6387c1348e3085d3181c0d483311e0a06ca173ce7905cb39dc00e42e39ca209b471e427584ea38c216fc1a90dea0652132c2df1c6a099472142df84d23c2216bc35707ce1aea16ac8311c75005600a8e7282e3059c23280de811305c404440f181e2359a0cec3d107a615b406a819d079d0b460a48e7b1d010b1e06082ac858b09047148e3f04d63592161c0c30cee1b1c2398c82857f3b141a342a78e06395a14fc8f515860c84569426f853e0a9c710826f1a9d0a9e13b826d1ab50a7e6bb8e3504d6390a148ca23061a294a133c2671d220a42057c21104de09dc70f4007815e001a148c30b06022742146c47b0baa1d92076c177066a03b2093ca9d024e0fba143ce7d0c4d0a0623486830e8a17741c7426784ce269474889ac84cf099c58b8309165d099e1818e91163d098e26e8ee908b2117c503424f852a3bfa122c4ad0e39090e63381d515f5018e1b881da80830cd4020401186d200441b3402780c6009a120c24104e209d41338e22848309046a982651ab9090613482731a9108e611c8c1e8477116c585423989aa316a119c5150f0d08c61b385170bed021e235864280ff12bc03f40478956011a031c08700c508a622f8b76838b03740e2422788be2c52112c3af09f9088625b8ea4843313e400541c78afe002a0c4c4bd190104b6195822081e3098464140df895a0622065c21705fd027613982751a610046275801104c5026642b88590c6218cc5ed8bd90b6a1d642ea8bc70ada16041478bcf07ba15dc5df4067889e0e92010c4b709ae1c5c23c81da802b1104678400b804206f400a800b10ce019c43984c30c5e08e443d40678016219c31980148043002c43380990016019c4398015004202743e887a309920d4c20684b7046a1824054886f094e212c2588149033e1a7437d409d8c5e21ea04cc02100ce002c439847903aa0a44005887b002a18bc4334067804200542f380988043002c3fd4015802a002c3fd80210016219a010c067044a39540058021109500960d081c280430894033800b01e205ac1938c71025a1004435886919b21dea00dc3330ba21ab46b340158432002c4398233044e019c00580f1002a009423b82290486075411d816101be006c3d18477045203c400a8021025a032c1188601069e229c11681c70e95006e0ea87a3047611dc114824108ee08a406f8015004a08ec0b0834f0042006c42c812d0292032c4298f0310a1006e23b822901be05a418185d1047612f400a8021003604b4065809d048a228435f8894848b05a418185d1097a101422f8e810cca2a641b9886881bf08ec3bc80df0eda1dc43c1830302d204b40bc8780848714ac0334241825a08c2119c22700ce09041a780150042006c09680cb0efe220443e87d50186090c0ea87ab04760274038823319cd090e3bf888101860d3c04282331a7d090610c888a844f019c113852b0449089e0eb82258432002c4394095812a3a1210cc00b00ce219c3348218843b04fc7b542198c6221ea0b1c14916b901ee2008e6880cf002c43b402b895a3a9a005c00b00ce00ac319822502c601ec3b081a710ba1ee418283210eae17f4412878d05620d1c36782951906228a03dc07b0432044c3b088b484330c3c03c81690ec2217203dc47d08ea11bc319822510ba3cdc3dc807b1169058e10e8633044a1d8412085e1098e1ee40b1846f116a387439f880882c711ac18781a7069e20bc1138163101201e41918d17116a04fc10c42418ec218bc46442258ec21f9a10ec40d06a211f4162862f0c661d84464409f83a605bc04f414183a605bc741400b80ce00ac00580f1043a23043f781a7028222e4112879307ca113406188a4844b0d3c2fe83a10f82209c70e830b102201e40b4828110bd08763b08066828311bc089c4f309ea13c427680a0813f0cec77a408183a6134a033c02b001603c4040809f00ce05043f78113098612dc3048243009a02a43cb82350461050610e87ef022718bc3f9406780ce087420084db1cd22a6c1128141022618bc3e141138c5e044c45e4225914e18bc452421d89863afc11c41138966044a0a0c4b315361f0445c811386ae105a033c2250226019c12081410966069c1a78c8312de19d4379862f14422054116821d08da04fc0df86150f8506fe18780710cf5019e00a80210196069c1b984bd069e0d2400d876b114a1e4c46583ab07b612cc0618c8312de181c3378811054e3b743658c8103aa0f2c2038409192e32542b8856f013a1f0406b850100ce31ba089c1a70ac6044c1ec81bf114a1e4c1d584b319b906fe1208563034e06fc01e42418c5e229a089c563034e12dc38b803d09ae11e40ed81bf022622920dfc3ab07b612cc73c80c70acd05063178794822718bc0a0409f810200ac00580f11132027c317889a813f1f5c04f8781034e))) (q (ReplayFast.packedGroup 6 0xcee194832512610b265808e1d180d04ee2d2845f097e12c420281af0b5a18143a683cf0cda1554164813b0e2502b6056803c85db24fc733890e85d70c0470042e9866a27b2172cc071412311c3388b48856b0ad431342b782d63a4a0b1c45f02c505e60b4830302f1099e3048625096e2dbc2c48f3483cf2fec01d8bf680f31cbc03c866904ce04840ea81d903ce2b0c49e8bcb0076392c5e941e78cd2099c03c812103aa11e438b83d909620adc0f38e67027219f45fb829506a200f20f3c4b115a62bbc7258761034e030c6418af515ce19d41d5835703cd0ade03c812103b207543348405121a1304733816b1c961d84730867f12e225842e4845b1e350ace0d08e6704c2395a14fc45b1d45099e3348767007a099c15981a1053e2f2c22c82e701be2f4c5b1893c853f19a403c8767007a099c15981a1053e12c4733827f0cfa3a5c09f82950d9a39e472b8129056d0b8611f8352856f25ac59e823f1cc104a6155812885672bbc56981a708b20b9c06f8af516c62432133c7670cd200f45ee8aff0342399c33e82951cf2315a11fc44108a6257206fc3eb01861132047c159011d01e6080872f0cd2037c3b3899d00f20aa44e883271cce3a5c36683470576099a06fc7670e5e19a4760829f00862b0c11f8ad280f31cbc33480790ece2674503841104c62744775832701be27e43de87c107ba0f9c4fe82b713e101e63b386690822098c03c85e105661a5418f804315a6342c2468af505ca2bba159cc051c3a2bfa03cc7670cd20acc14f804315860c0c03c42b385662f7203cc66902d20b8403c841d1a16160443a887707b22dc2170c66902d201e420e8bfb07ba2fda159c68b15fd07c62588e8105da08a20f5ccb90ce5007e0f781eb031e007c120416182c2273a0c0c25b0a7a1504159860f0791058618089aa804707c4009802303d60584170412986020d1a085c13f0d610176085805d02031d9c07b405d80ba042c0948101140612dc3b08f2918821104221845715f631ac19581671a4e3a5c366818105520aec1a3830b168506066358afb0656300417482c103020cec18582ea86772bec0b38d270cfe1d140c6807505d7043c5a14181980231ac3038afb0656059c693867d161e068418d82590cfe1d445ec833d06063c8c31a801a820301741b7812900ba06040808c02853739e41308e6682032bf408085b8830318bc02e412980ba042c0948181180107de0b4830306520baa0c0cebf0e1e1d840d38181035b0abc01e41818e1e280c6208071005e0fa479c8ee5190504a602e836f021601743178c031d7e1c3c3b08c4300e200f4157802f01470d7c1f481f680bb042c4f28c2b00ba03dc3978bb506761bac0518499094a110422989a11a4607442128c0f0e1e035401783d900e206040618c9e80bb2794616805d17ce2b740d981018cfa0a54017835f00790176094810b007a2f9c19a81770ec2303c4f28ebf0e1e01c4060802f06be0fa433a86590202041c16380d505522cac0e88e7f041e06b42bc805c8253042c6158761181e279475f870f176a2f9c01e81810cce0a541af802e821704a414d810b02531d9c094810b05370a6c31780d318d10a6e633863118d504a62c181290e1e0d6c397829b06da319c57d829f005e0fac0b8436d813218cc45a88b315f22ffc0588e611b5a01bc03886f705522d044958c3e85370a6c500435b82521c3c4f28c2915ba00bc1f58e7102e104a60ee82bd06fe1cbc0948a03116e319c57d829f005e0d6c0b841298e5e026415e81c70b0618cc4598a0115f22ffc73380b11cc22d8c33e868100ca1bdc0178c5d052a1bf42ce84b306da0df41ff80bb187e0dcc094437f93ca30a456e802f0e5e2d8c7a88c2107ba05c21bec1a7036d0de678f81b080c7018c210436f8c5e281204cc09917ad0db61d483ab18ba0da61fc86bc86c706840d38ace86c303a405c82a486bf069c73c435b91720f9c1ee8c41056e317a0cec1a90c0e0cc40ce42f583623b9408341cf89921f3c17a808a82eb05d407581ce86a7077c3f14351834e395a1a4c0d50e750a6e501863313c9026604c8bb4838b18c457e40fb8e86096a069c0fb0c62034a07dcc2b0c5a30b2069cc2d0c6631aa056c0c1036100be60c802f015a3142017c02f01f631540e28c5318320a6c5e385d101a627d40b48303032e1c3c53f8c71097e1d841fa8c35189611a432283730cca199c54c82950916120472b8b86838b03ec62a862f1831034e5848aeb01a6306207dc767005f2bac0178c18815b132c05680fa81a700bc62880d301f718c462a40d3805e02b662886330cd2314a017c0ad005e314c23b81bd1dbd02b60178c531142227c4ba8a7f0e1e034c62a829b178e399c340865918e21d841ec83f5186a312c06e8105015a2ce2069c02f18a6228444f86a4805f18bc62a802f0e5e2f1a017c02f0e1e18cc628834901a227d2017c02f13ea034c1a48c5281a700bc4fa8303064e034c0e28c5081a727d407981bd1c96312c07d8c3503b6034a017c02f18a218cc6298327038b1d64695856d038a312a017c32702d629fc6938c7918a617347258761189600bc61a4349837a05f43178c550c6603dc628429b8c5e395462941318afa0df201fc131007e04ba135c29b16b5084640e88290c62208a057c0af1c8208441358e30868b1a2426c42c586a6) (q (ReplayFast.packedGroup 6 0xc043658b470576315c06783ab18c618e4622825706ae358a041c00317ba30140418aff1cce047e33e829518ae0d7c5ce4083805a000c602860717ba029c50384bf096210145ce81a7117e2304041811b87f2315c6318e4706bd029e03e8124805b01e40018c6d1812069c0538079000630240d38c6d08b22e8411c80c705ce113463283e70059029e4bf80df18b500b61bd8c488007047c001801f88fe029c2de870b1362007a001c11f087a00b4001807908220cf436b816d13621c2c0c785470a820d9c0d281cb055618c45d48bc117920d7c06383570cea382c6ba8e4f0cb2046c0b1893a839718c458e41a58342399c33e8e97052a1b3473c81290c622cea0b6c00300f21b5c19e802d136205b40d281df05d63d0a0d2c9b1031e3d0c18082ab057a3912016c0790006047c23f85bd0e1626c417c8f0f0a8e1b5c016801f98e212dc1fa85910b2e2c34005801f04d500b64d8818f1e1e00b40d081a51cf219bc14a8e970e42399c5ef8939178506965e681a3167d00b64d8818f1e1e2c045748ac515420c041558af107ce00b20d1ce6702f30a2c094416d8c622b0208fc00300f200240ee811f02da05e419581a30c6226c44d585d90aae27bc3db87b9082216f417c81bb04b6063c4fb823d0a820aac1ab83671bda382c708827b0001068e08f8179065605b400481dd067a18c470089b102c105e60b6811f0342002416485bd0b46096c2a389fb13e60f9c22680c7031d05b60048179023e38740a48009059206942ec8557043d047e004816d023e00240bcc631034505b6004899f02da0b242de8ebb045905b656a899f00fa2b1208fc6311335001e0a48340800701e4003800281c3030c09d40ab86ae35a2003c007161212c407086310e16151c14e85d31362063c7b6847f1e1e16f40b6811f01562ea458e8bc100e6028c5e440ab8a8211fc0538301104a084459182d50e8608f414b8039034e181c1a884970ac202ac337416d86520c945d4411f9362063c0608f6d057e0d1c0d386d316462fbc32c816317e9038600389b1031e030438585471eda11fc7878b09096200340bc80e106022c940b68b3681c3001c23f8f0f0e16151c4d8818f018212c45848f6d001a05e407980e1023d05e65d68bc302db069c1f6844c823f12c415f802d034e0fb45f940e18e16150414e85d30b7a11fc053816f063e0c8443d887905aa1d0c11e82970072125c24d8561019e074413e8d5e801b2d245ef8c0706420c040f84007896203844d8818f08fe3c3c58484b1000e0cec318893b001a24644b481a706020b5a070c9b1031e11fc7878007123624fc4a5830105560c840d3820b057d001e14e844702de11fc26481d30bf2039415e816d0c7e1b0c16281cb1a260b6424d84a503de001c119400d85fe251a001c07901c2065c0068e5502f2047c63883f500160f6423b84b70ec212c42de89b1007a3db4001828713ae27244d381a7064a0c04153428789620d5c16186d5050e27144d182f180e6028a143c32902521e6c5ad4179823e31c41fa88e111a6235446d833b034e181c17e89b10d9e00f409488ce823f31c41fa800b08ee12dc3d78eae801b03840cb8e5500f205e4143814918e20f643b089b1007a0034063835d1eda047c17a806f16310a1e143876113620d4c5d28bbb0ce22c6a143c93500fa250a0bcce5502921d84143817905e219cc05642f182920d32143cbf900fa2f320f8c1a7057d058e1f480731e7104ee14381b0800726bc4fd88e1018612c420889f3079a003c22d83e900e6137c4ff83f50005049625f845f080a04940b481630606174419481f10cca199c3a28a990696141435c85510a763c8c178813b05dd0d76499892912250d363a2841b02c6189c5e14179927e05e44b140e180f20d3431880e106ba16f43db87b9037603ec24d82e886bb16f407089f7069a0d744ec41158a8e0a3c1ff85a10b3e174c2b5811486bb0c940d384b10b4626fc0b082d713550d3607089dd1412069c2de89fb069a176414789f307ce113406389c2869b27ec0d384b113a60c84172c5a3138626bc1b682d7818e0d32070c0e10c6203840d28177045b176422f8149096210442de8f0f0b4606ec147843f031e0be43f0825b0a82087c0d3848d082e0a54116872109ee13341ec838305ca0b5c1738c3c85cb2cfc3388c38843f2fe416b8bf2834b00f422f84b1043e069c03e8417179a0d541ab82e7178606945ea421f82922eb41bf8bf881c303840d1c1a30bb2052425885bd0b460a3c0c7821f0ce6106c17280c70c4e2fbc59a81a7064a0c2c1a6c2ab057d0b965fa8c370ce22cea10fc69f0362031c5fa41a58a8e11ec10f41a38b7a168c0c781a317522c74192848d06160aac38141a382c601f4194874507022c8a070cc07034e01f40f28bdf0b521764172400d88be052425f84b1080a04940b4816306061744194817903e21994333864b0e1a0d2c282835d0d72154414a82ef1e460bc40da84850b4a016429281a503460f3c00680e10ade0d321c0c6d102510dfe0b48163060607c420e866707723682172c28f0b460b921b7cb9f05562d221b6c303060226ba09dc52502750d6e675806f1ef10d4e0a481630d2202b2164c2c914110d060d084b1036a19cc3a2845f04f20d04783421582de085217fc87110e6022a10ac33505f60bfc16582151d85) (ReplayFast.packedGroup 6 0x181c19281a7117e00f415e80e518ae0d7c33786c5063609640278bdd03760cd417482a5094a3cbc01c404f864a0c0c0b4801f8ba2181c35c86c50aa20bcc18d801f079d012609b85950431008e02487671ce239842ed85df0882131c30480030012017425c804d1e5e008c0018009009e0172011c7bd0045013e25c84ad009e0ef413c404f901a0282024c009117e2304001805d1cc2008e37b8076803f080c12c86b28013013c011801f0011008e027802308e23c3c0538049095a3cfc1a7825d027e19a413f863102a9029e0248247014e18c440940a79e7e0d3c02f40499e76029c0ee89b10cd20124650833d1c01029e79f834f100e017a011c003009e16f44d8818f014e1764787843d051e008c017845706c612cc73c866f052a3a5c3908113026a13343188c98826b2be450085b917fd044e2de8d2b00160602053c9b1031e029c0178669038a068473c866f1d2e399c04c40a795f22f5c5a083270345015e1938056811b0f6c0bf404980920582027c003014e023463881130b76097479f804f12ed044e584870f005e030c25b89a118e216f44d88f6d019e23740078ce30b2e096a05fc3f501de2dd4661408d814e000c0468631017e044c79d8bff1e761c2c2a48547168230fc5cb8f6d05e200ba089c24b022604d40fc885b00bd04d65ff8a010132069c09a4113817e0ca408981630606097409f89b1007a3db40608379068d044e1948bff1402069c18189b1172e3db415380d9896600ba05fc24b0e1e1e2c02f408d814e000c05f8f3b011a091c79f834f01b10236123808d180d02fe3878601005e31a460184b301860df414a87210e3a31dc62140a7832e029c00180bf022618c40b1cf3b1e7e0d3c3db805e8227000c0538631017e11c408981f91362012412e8f3f009e16ec25c82bd007a3a7c12d8b5b0a8e07bc5a68268817f02fc04c81630c62073c50041638c622ffc0d380bf013204d61928607116622d40be81770bb20cd4174813505f6126c5a082c1059a0c2c18c8b0f05a60b3c3678e2b068e08bc3a18e58817f18c405f88b51166022c50040bf8c6205a418183290ba22ffc0d38607136200f45a081290d9a1ae436285511e460c6c1e7820304b215b40728ca4814f065c0018601049a029c05f8f3b01b3097409f85bb08e212b478780d9034e1a7c339874502aa0c840b182e513f5058e2328b5c82ab16ec25c847110c22d6a06cc5bb097211c443c8b5a817f093401788bb180602fc0458a04817f02fc5ed85d9095a16f4147803d18860d7c1f38c9c817f069c2568321060626c401e82d71689029e6348c071e76023662c84b304ba04fc34f82950d9e19cc3a2866f0d723cfc02785bb08e228247878bdf16ba0c84181842b068e061c11185451691020e0b781d302a901e61f3874880930c0c1858b1c806b074c046402589620ad2001c003014e00d4012808301a212c42028079097e01243b0802107ea02fc0b1860702ca320c33786731d2e1b1401686cb083607a418c8af5115a30ec1d6823b0c4e03c40e185a5029a051406c86b482cb02fc01280a70106034401083f507b2000c5778c4d090600f20b1c0bf004a029c04180d100420fd400181e715a502fe01280a70106034401083f50ec201e4001803512c21e3c3c8894912e225ac4868607017d01e600180a7006a0094041847901a201e46048b0312fe08e4191803b1906319433783f51d2e10940e184971ed1029e0128b09010700940c180030106076c0d280070442237c4fc803b13f9020e04184bf0306009400184b1080a029c46f89db13f2069c3038c830cde1b2c01683a902c627f2053c4b10292117c05381af034e181c192848d082e19bc1a586c503d205920d7c0250ec2000c4a48bf101c22fda041c183004a000c03c8c09141625fc11c81c10105060e0128ebf034a060c00180350802001c3dd87bf13b61d8438b860713e210fc4fc80bf1dce27f205fc4b1080a00b405f866f06bd06960c18003101e202c4ce8ad300fa05964bc83250c0e069c246866f0d8a0c6c2ac81e506321694339841b0aa212c422f84170a0a12fc2d681af0e9a173c33683cf1dae14840b286da8307000c03c8c0914163874581416d88b60f6c0f9416381de0f52092c329064a2eaa08dc0930d85020e3b08c48805b12f44da4025805a18c40124049864a0cac56940358342069c5694025806a01240ef800312f600b457f832b180a2e7430381a1097e12c42028351018219bc33a8e970d8a1b2c37980251cca0c6c1d480d518c609640c18cc3000231141ec826d18ad0126001803515fe30145ce802d0c0e0cac0d084bf000612c4202811b009219bc74b85510d96349c01283a9086e035466183cf078e318a024c00306be315a01ac003006a25ec0168083180a0c942588405024a0cd44bd8c050c0e069c0bb81bb117e230425f8b9d06a2030433786c50aa21b2c18d83190752096416082fb05ee17242f183cf047a15b40b181d1050601220b1c49b094a254c30e40499ac2099402482a4824b0abc5ce40358006020c01a8c05034e06ec45f88c101020af419a8a0705d2079424d849f094a16a430e856b047a02dc10b82a0810700b4318800317ba12c4041897b024a2bfc1598b9c824b00b40018c0517ba020c30381a7000625ec19484bf096210442028b9d06a2030415782a70cde)))) (q (q (ReplayFast.packedGroup 6 0x25f446288c9010631a4258800301020dbc0068089818e135203fc023119223140b7800301820abc03f83351992301c25883510ce619d4341865901220224623808d1692084c40b84410596023c7b78ec281230cd40b7815902a6085408c80eb1d86113c0c88f56811b1cb426a408982de0224742806501220d2407f407f8046000c5ef8305199212c460381a7064202b2020c0030c5e03240118041141226fc4cd81a10e5e273c14d89f68083000c31780c900461d9c5044023800618bc0468009004612dc03f891100ba001c01e84b700fe0dc404680090006008c488805d096211740d081bd1e52110422181031cc2040426a83cd008227cc2f885ef1cf2031c3378673057e3a5c34182a90556349c4d784350722043c03282cf1969040e0018023096e01fc48881a1037a03dc0818e67023719f414a8e7909a9040e07b89d28203040404680090006008c25b807f12220174258845d034213541e681eb1cf104060468009004612dc03f8911000e017203fc0030c5e01fa035c2fd00d5036625880d881eb0fd4010407f80fe03d43978023037a00841ec808d0e1e1d847258e610b9200f40d08101126e0a6c4b241018962000c22e84050342040473c80c7075619bc33a8e970de6399c1df835712650406260893512b6399c0b58eee81eb023403f870f0962000c22e8405004606840de894b0ec23874010896311c20fd423c897312da0dcc0128357027e03d4358806509be082c01e40f5898206f40018ee305da0adc49f407f80fe1cbc03f8023034206f404680030ec200841ec83f509aa320c01d866f0ce631845fe8c3d08523a5c341845d1c3a0d5c14f8d2713fe04fc21a847902461ac203fc023034206f4046807f00420f6401e82af0906015c3b080f71cc20fd423c8453174e2f145e78bbd0146087414f405780060c1402b407f804606f401083d9007a120c03f83f517a901fe1578023011a000c1598dad0962300a011c03900fe100438b84411cc2008a042ccc7047a1872011c085034e0234004807f1a36076402e8ebf096e000c4cf80230292035601284d4810b01fc20087170882398403f8ebf15a901fe042810108f22c2403f88ff034e023438784b10e2e0f643b08e4b1206241c482803d06ae0eac73c80c71a5901fe04280d5034e182425b84c302022c2402684790e2e01fc2f0817303761f84133407f811a040458487611c9600f4157800309220c7c07a84b1054e0c142fa8ab9157a2aec2f8807e81eb0abc001802f157e12cc18282a681ab02140808b0908f202340018acf08ba1fe438b83d90c1212dc261804d0ec2392c7308ac9159a1bdc565820506ae03d430e40ad855e0a9a042c085023e0214046811b096211e4001876116121c5c26a8ad515d20fd4061835715ee0a141be4085811a002402e8085129623840a481a70ec2258c012896c810b00f406082af011a002402e84b100061d8404281a706a219cc33a87450cb21bcc0568149061e0d4c0df8187054e0d6c5e18065063e0aec6448da8815b1d84046800900ba12c400189f309aa0f341f48a21077e040c4ff83a901aa0f52042c08d0012017400189dd02920c3c05686910109047e584890e82372c2457e4085810a277208cc16f066a05d2046cf3b046a12d44d08031011a11b425a842507b23314018825f00060464182830f139a234c4e585c701860c5a08cc0310ece11b473984b5084a00c412f89a10006046c08f85c70d461d8c2868201007a031c08c411f807225b208dc46d096a109473980030b8e3c54351815f072e080401e80c1023335cc2f78d6c8227074c08d40ef896208a2076c3f10449032631980028013179c00440a78af615d42c0800b09ed02862eb8118810b3bf45f9404193ba0c8c4cf40398c5e000a011c06315d1000e00180090046010402e84791ce601040018009004600e40178bd900ba132c12181d902721c3a020c0230072002473483d90ec233140428f3b0b8e3c5454e813f02be2d3401e80ad00ee0abc06082950d9e02840208347060627e418b89fc81432f2c18b8bd2810b008c73484010ec200e4004893d12d625844a484b31e763c5446f813f08d200ce019869e80830c840928c088073000c00480390046017402081bd01a21c3c017802107ea00ec62f40418006002401c802300ba22dc45c804115f500e601184b5134200e419a80850016023625a846d0b8e3c543b1815f02ae13bc2e184a501d90216077858507ea0f5a01cc0390046021479d81da807301ec011c0390012000c256808d00463004387802f034e0fac64180d30cde0a5474b8721099a10b4288876715f5008e79d8022811b008c79d808d0012000c318872f18d502360118f3b057a008c0048003117222dc0178099011a2bec3188e6718d63a5c2c18e6116c61c7c37b8c5f0b3a00741ff84611881023604f80d2809f0eac04640398012008c0018f3b18cd008e00480230a52013c318800900722bfc602811f0b71013e01c80230006002402e8c6d160630240b3832302e2032409f8ea918920f9c62d4039804600242948009004600f401c86311812316c0d38465095a0d7c173829518ca1c8431c8ced07ce312201cc009004631b46028325034e00f401c81e112f60304157804f17ba0cd40678d3c809f002418182bf0966315a01cc009004631b4001805d180a) (q (ReplayFast.packedGroup 6 0x27844c384b30f4e1eac2028357067200b41e085a90bde278c2b1861d07ea033c1718d790a1a35ea004c109096e01840798069019e03140888e691e2a171c02c83d9027e057c54e8355072e07ec1548009020e0c5c3b08cc51819041e3b08a628013002432b8106822301a406280f3019e044c20284af0222052407081b10cde19cc3a2841b044e03bc2f88e8108661d845f08c150c0e069c365802d076630341fa8d6a822301a406280f3019e11ac3b08a6300e20fa41ab805514ce0fd4088410980c229945f181a70ec2302c0388109023739a41ec80f300d2009c78a85c7027e2a740d883550269042608980d9029207942f8867a820f01c465d40618212000c52f8993152e0c943b08a7900062a0c1f480710fda1fa40798a41055e185c08386550cae1964378853b0d061b4c1a3830b00c22a3c78a85c7027e2a741aa800880c311a4257862706ae0ce40a1814b077e0e3c1ca83ad06ea0ddc552806082130424001815682130c3c0848003007a0abc062862f0ec2046c05e83e9020e195c3a28281030e020409f8f151521049e2e1812682cb13040b585cd1d2606520b1c37308ce13040b585cd030a0c4a0acc157130d045e0ac811680db01b4310854282c311a40fb41598be2049202dc30302d20c8402d411b8006046a0abc62f1329026e0b4809a806f396c6c68e5d1c7238c46b78037066d00e601c82731a990556062805482a7117c0fb409b88be052404d81b0814b04fc0a480a51859053e43f80030fb1053656e8003143105164a0800311d504f6480800311c504e656b8003142504de4a6800311dd04d60048672825b048c6658bb8824704b4091412582ce068425881490d3a3a02091cc7d156d047e0a48f331d010466570811913d1046e3178a7a8233075408c4055895e015208cc4790d85044e02e8a6881ff03fc1f383dd1819043e60a862d1825040608087e48207279c1848bb68203000c44440cb819608e4317863118ad005e00b8e628193032400180ac81ff30441ed8c2281d71bdc67840d586ae2532065cc1f183618b460e40c992ae25643168954817b26540388a7a815b3d64054c0a90c6618c454b40a9952618bc54a409991f618bc476409791e229941588a2a812323944c080711451023e22d817a811b306c6148357182102260448c8d14c20ca4522408994ae29bc1978a46810b0da407485850e52125c21f8f2881072854509835714310206542835714f501f603e8a57066229ba03fc8ed01ba299a03ec32b0646298202cc2db0b5501066668ad8801301c423486830e8a002201cc27104e900ce01d8c20804f000c06080c7129d008e01d8c248027004c48a80751299004e038806f164d00364ac806f166100260fa814e800f052407040038192001c39780270342003400180230c5e00f4603811b0b71001e011800d02fa009c0048033000e01742e3801310b60102009c0270066399c193867f0e8a1d4400940278192009c304855f004600e44038027001a05f40048ac115a201f402e85c7008318247308f2f0882177c2ed820c804f03240138039801a05f40118003001218cc317803902ee0cd4174849b033e129405488c5119206ec02b805d03ca16a458680410109015e0dd85c71e5e2c3427b80418bc6032a01cc767006700f4001862f0c660034235830f02fa008c0048ec717be05a4603807d0642017425c85c709aa12cc1af80330cde04fc35c86a91cd60bba009c609001a000c235830f02fa00242e681690df62d74177805d027e0b0425c8f2f0b8e3aa40668b0d069e0dac0098344804f008c01c8b00801b0324001862f001a1cbc03f800d004e0104011897d00ae024c15c820f04aa094401181a102e6000c2a58c471e7631a402c823f027e035202cc20f18e5015e001802316920c340d0805718d212c4651836f00060afc044803c80af008c2088cc8801b009c020802300fe068402c8057001a24ec79d8bd71cc208fc04b8bc9027e00945e0400d80823cec00680231cc2036413f813f05c1015e0208f3b0342008c00180571276217442d8bd708ba0af42c18e6116c61bdc5e48bd11de6167429683d907fe2f041b98357071a2d5c7be86e680af399c33e829500ae00f40d08023055639e459d405980fe068426080410046000c46188c717be3b1c655830502d6399c02b867d0cfe0a543a882f31992101422e84b10dc609fc0db852500b205140a6836f0436082401e8693017a18ea03fc023001a010479d8af9000611745808027121620244038ad1034e0af42c18e6116c61bdc7798aed15e6167429683d907fe2b941ab8373071a1b9c7be8aae804f01fc3978023004e0abc5cf40278046010466484b1000611746038027194601fc0d0800d01e6077c01e8351054e19cc18685f108362d2420c82bb027e37d43f182d31ee101fe013802300fe06b402b808106462ea2040c0411e760684006802301e6077c0018057013211742588e611792030c64182bf0ce617c420d8ef90fc501fe013800d004603cc0ef8003067a0a245ef4027801a008c07981df0082000c5688b01004e2b040b98c8f153e0c341588deb0c1204f2013c1a7001a008c0208003060a0c8479d8af9096202b4557400d800618bc0648041007a1d9c01188c5119201fc4be800d006a06ac07281d302de17e40898e87087e009a006c02300fe) (ReplayFast.packedGroup 6 0x296c1578dad0e5e292a008c2db0481003600688f114ca28540ea898b001f002439f803d14b6292c157805a801b1d845384009801231c420080250006003c0068ae3183e035c4ac400d804a000c0078c1f0012065c4ac80c3161227ac2598e550b7a04340528bed177230b407081a702d2117c3988c15001a3a3a007c00918e214ac009811d096e24443b0800f004a000c72a810d067a048c03480110062031c6ba8041034239e43378e971ace18344e3403180062784021802e80270024012800f0ec2004c0018e55021a1c2c19e812300c2033c03481ff004e35d40208357034204dc0788bae802714ac0ed8003129e2b640ad80d9000639545f18bb100d20d441308d66801f00240128761032e2c240018e55021a01a4013806d001e235c387814501de04da007c197004e2c240cb8e5500da036400184771362003c0098031181e2ed40298b2a8063052409d803080db000c4a789e1005e302c5d880710135003603281fd001900ce019870e8087000c5d88ad90666010a030c003029a1c3c01780611769003e4ef89e111ae0fa44f2845b06ae003c4d2807309be278c1fa8ce913663472029c46902d2174425f800300a219943338295017e320c610848b160900c60018137175e030c04d4025801211dc012819712ea3b7a008c5131d7200441374025801231c401283f5006223ec5378a8b00a62654584806f143d014e004803114de23ec012810d00a500c60048c7107ea002c25b847700621dbc7574031801231c41fa800b096e11dc01887d31d5d00c6018800918e20fd400583d9096e009423b8091012e2c24086806d0fba3aba036c03d018a01b450c832b01ba150c329808480db12bc1ab845b00aa330407180730dde16a40368342812f024463883f5131a04344d8803d131e260430d845b00e60152048cc7107ea1d841ec898914e62c24509832b01ba150c329803d010b03147b9403180121d840128031026e11a463883f511e612fc72a810d136223a438788e50ba205a4202835700ea078a018c00918e20fd43b080250062298c533846900e2043401e815514d100c60048025006201c42348c7107ea395408689b1007a3db406281f7149e0154526403180121d8472a810d1362292453a80311eda054a037c3df01ba04ac037407b8a2e07fc12d406f94f61d5437f86850cb63c5c0828a5501ce28c2031c3e907be29ca029c17d14c22a440958a7b017a014c52a81690606016c32282b10cce28c429d85a30b520ce2029ca91010205f423b85d901ce08c4518800f06163452018c17d00de0242012c009004a31c41ec847714ca23c4542898b02b62c240178a150ec20fd45388a7d08b603740368653020a28ac0a8882b14961724029402580121d8453888f114ca39544d88a5b1496025c02d400980c600c4001800912ae12dc012807b185500960018371182624444f48c1d0292000c75f802503422b82031c4b70062036c488806300f60172031c4b701b60dc44888031000603cc0318c1513d605240018ebf15c6068401240639d7e12c420284b706e22444001803d018e018c4ea89df034e181c1ab8099010a278a079c00313c23afc08b8ad881b700c4001800912b2253c06d870f198a254473483d90b8e00f4063831681b71d8409b8003129e12cc202835701e62c2409e80f5034225440a280db007903ce001894f0ec204dc46b8145007a03be0d3804e81b7181c063809987b600b43778e7480c705240018ebf027604e413b8be0809f0d5c0a480ef1cfa06e2018c04f00c628745418a97001223e453684b71222297c4c981a90c0e16e433e8031010a2a3c17e8a8880c7013c0048ebf11f1013e0318f3b00c6013c01840638012018c25b89110131018e02780db096e018c2008f29087e05640798a6514ae29bc5348a11036606a430384bf0b96059c33e82fd0f9a299c1d4819c81e731ec31784d514c2287c5488a7b0b7213040b384050cfa19fc29d8cd10bd21b8c1b980851515036e0048098809f002475f8098801303cc004804f01b630745368b0915c200ec07a8c2481b7013c0048003152e036c5478b09143a2a0c3b08cc514f22a243aa86ff0d0a399452f40db80062c2450e832b08f21c5c1ec8a8300d7287423c80f30ec203d453c8a8906e603742a184bb02da1c040b580650c4e042c529404f801203cc027806b183e29bc5848ae301af00ec07a8c2680d7002479d800908f21c5c1ec8e731612013c0798069019e01ac06c802701ae1d8406d803b0342320c33786730cea1b14341841b0de603cc07a8c0d18422f9421483570e5a0ce4303831b07822ca42f882590576141a06dcac7029a181c0d3835f080a03d4337802d15b5035e0798be315b20d4407a866f00da305a035ca6514ae29a43118607066206a407a8a6700fe01aa030c1a101e1013e001800901e61d8431784d514f62c2450f8a6101ea32dc545400980c200246198beb0c0e27a460e8a6d034e320c33786730cea19e420d8659009e304c0e0811b0225013e53684bf13d2013c08983fb1cd1013e06184b3080a03bc249802d06aa0ecc6128e6f07620e7a004c061001227ac4c389d50c0e069c4f0876113be0fa44c380c309661e943d480f3190619bc33986751dba106c3798107022633144f18e750312013c06d80d7005a15bc2b883591da9041e3b089df096e))) (q (q (ReplayFast.packedGroup 6 0x3c00a835f05ce19bc74b819500422ad442783f9006d00562a085d70ba6220443f8c1f17621c9c14b8743047a181c00d82df092e15b412c8560801b3cec002806915b22b8c0a680c70c5a113457083e718ee04e2004c1a7000a01a40068b63002a19a4004866f1d2e01ac0128e7119a500964f4820713c5002600681c70c12001400381dd034e12b4034835f036e06d443f89e1017604fc0048ea90b8e01dc06680490dee0c740228132802b2b644cc804d15b50036002800703ba069c034800d019600544f5846505ce00d401f400d80da001425680690b7a009433782951d2e1c84019857303f2003c266800d0096307c49c8c14809706cc025406d800a001c0ee81a700d22b644cc846505ce00d456d40158c5a00544f44033832a04b4019406b832a014e3978bb0809b1194173403399a6271a012c35f00a62782002c069000e001479d802517ce1164019814501822f8c3a380df0e42123c37880b306ae2f8463b804c8067009400280070066027c07c4025800a069c012876700c100c63a380df0061018e79d84ad00d2009c0db82950e420154115877d0efe253c22c844d05ce0f644a88d0b0b0203b42ed86f70a7e166202ac4ad001e0154266874707ce2532030cf3b095a01a40038027036e0a54390806118ee032406580df01a50186256800f099a003402a87471272236202ac94f048a302a01fcc270c5a3092012c005013e00140a081a71e7601a400380250196034c063844d07ce043a012c1d3004900160028007007e01363b380f8807f00144ea8865095a01a42de89b1007e2c845d1830702d22f8c0638079023e2f845f3847b051e0d9475b85d3041900162568069034e01340028061004e06dc14a872119da1d9c02a40618ece01340028465034e12b40348c1f06be0b9c14a8c270e4233b41f3837b182901564ac83eb183d00160268069000e187c3168005002a255c0e483eb019500563168465034e12b40348c1d06be0b9c14a8c250e4233b41f3837b18250016026861f08ca069c2568069000e014c14a872119da001400a85b105ce0f9c4a8863911b100562568ced129e09141f28c0b0c72305a002c9b10b7a01a4003801505ce0394162800501fe220c0214005857a03942648004802b26c42de84c901ca0af4162887f0086302c1f08c17000b3b9c1b485850262005421f844f088a02e415183350009014e0d384ad06be06d47898008809b01343b389ea809b12b4034862d13d216f402588d706a20a5439082451666277a025c7a70f5612b402582950e42010c4ef8461009a1332025c35f13c100fe4d88b210b7a07e42b9825b17c62f9c5f0852d07ce012a01ac2bd098a3b9c1fc836901d2111424b84a1025e00fc7594025806a129424d80e5058a0af42de808b004600940f6404d87ce2782021c2bd0229010602c802a80771f9c001888a80732edc0018a50806f3c4412d8541014100ce4328867011500c62318c2a805f0b6c16c825b1d76324c129402b84660f1404e4023846e057412d401988fe1c942fd8192802b16141b0836880270c8c0bc86a680230c8c155830b1289003e22c8f5c801b3b2c0174009801200ba005c19515bd00260d3802a800f001c006800300d1001e0068011018e00247258003000e18243b08b6d001e304c5f58c2b184a116c02a81a700ca013c08c800b01a2000c01189568017003400187a7001627a2003c0110012392c00680030bce18243b0800f000e044c58480d100260532003c00d001218243b0800f000e004406384b31c96000c00c81bd034203dc23c80d10e2e0f6400a81b70cde19d474b86f3004200ec06a8e7480432f940ca8bb280331d8406384b31c96000c00c8b0901a22b6c5638041027a33042a6835080331d9c4cc4013800600ca003c5e700220034001800902fa18243b080f7001e1cfc75f8113000e2504077894c800f000c0038be1175e069c0b4830905a1002e0048e4b00161a92008c0091c96002c0068003029e305c35286090ec230745f1800f1816119c0d3802f06e6101400885a90b8a16dc0538b4b176207940b289e116122b62008c0091c96002c0a78609096e1874586856b0ab500360048011037a003409080f6801b00440de80090062003400880091c961d840de81db18f200840678015002639842298f3b09a20f6426184b70c12013401e84910b06006418f861d00a616a42e282db05ba145c0cc831f088e010c2cd82410a5a149c12480b905260cfc10d84a7033e342474b86cd060a00e401b4053951e01ac47c403980720d1a021c2bb04f602bc1488301060a28ba00cc5830b2a006407540158e5e0022009c07f14da23b45238a6314ce018c0b14011802612dc26b8401002639cc21d80090c12130c25b80150aba110426b80cf007a002430484b7063a163c008861c8027002400981d70063076407b4013801212dc3048013039a1d642de80258b0e1872009c03d001a002400988e303b6287401080c51e76053422e83d90f8a1f1c30484b71c961d8450b808301c616a430e858901d5004e3b38008801f11b42e38126801b0034295800d00122a0c25b81210842135c5328a5b131629c40078a15016201c420088f0801f003c75f88f0801f003425b842114e20024090898b001e2992006c00d03b2075c07b8008801b00245b6800d14ca23c40048a83007a) (ReplayFast.packedGroup 6 0x1c0028f3b151a2a0453589b1145a31dc1808a7700f602aa005c00b0003000c0038005150228fc00488f7018a29ac15780cf14ba2a541928101007626440f080a91a6e34f42de827b066a000401c8d4500b615ac2b4870514ed002e0038005000629ac21e80a88013001c002800314d6040401d8009000e00140018a9514d6002c006c62f1525002e0018007000a26440058039152a28fc5358101007616f44d88043145a29dc155807502c1002e0018007000a29ac174849b015206ec0038005020200ec2de80fa8013022c0544003800a001c001806917d2003479d8c29096200244aa83510cde3a5c0078c310c12157c3b3800b176d003e0038005000601a40068f3b001225540678c1b185212c45f483510cea1964339841b0cde030420281a7097e181c365802d0752308c6488c11011a0fa419c82c7165a26c415d82571d4230ba004c003000a001c0068f3b185212c42028be9034e01a460d80c706be19bc33a8e970de6003c6118009005a0504301860715be30c40ca855f176d003e5f48b6306d230c41d484bf062900266118c1b011a0022006c003000e0014080803b13ce0034304858d0abe1d9c7308c2f02062b7c37b812500ee30a2006c005000e000c5f481a700d230c425f8607001a003c4aa81e10182306c06784b306be321433786cb005a0ea46488c22801f0034002800700062fa46188607097e279c0d38069020200ec15e837b1846306c259835f075619bc33986cb0e8a101421884271852171c25c8ea900b2010c09f8c2f010e3a3c0c58bb700ca0c4465a8b2c801b000c00280071822003400380050006279c608895500e201a406081e117d2069c60d80cf009e028c6708c290552005c25c8040801b000c00280071862279c5f48069001a2b7c0d9867d052a0d7c60d400d857a001c002800313ce2fa40d38069020200ec0728c1b06be013c3378c29001a2edc1978169003e040c02f8c2e801b000c002800713ce2fa40d38069009e30a425c810100760ba40bb8335094a015a004c0ff1ce9001600280030c660024006800f14be29142de8c7913620a341238985144a296c0cd807914b1003e0028003001200347388609007a18cc0078f3b18f22a3c3f787eb14a61bac7308583143a1bdc0d4801302d60a6451783d90051003e00280030012003473886090c66003c3f787eb14a6264c0b483030dd639842c18a1d0dee06a44a2807705522a3c6d2859c801f19a4004400d8e5e002601e80050c62000c00380a90fe21fcc53085bd136228c4004808914aa04a418080130da21b5450f87450d4200344ca8f3b18ee022c5488a7b0d5e23ea006c46502d201440c688fb00ca01d453d828f0a8e0ffc0334009800a18c40018007015226c4518843d03f215cc4ca8a9114f62a14040830b00ea24e41f382810e4500160028a57001a23b40048f3b14d2003c50881a9002a29bc3978491148e0c7c532816b016900560068007001e077c0028a1100123cec53484a908b223b452b87d30faa01a431684e114da299c2de89b118ee00640178023006e033c2cb8f630055003e00280091e7629a422c800d11da01a43b38a6f0c5a29b44d88c77144e299453180c50e8e0fac39582ac8013001400688ed14ae261c004876714221cbc52381951d2e1c7c2d88a648013001400380ad001a00144c388ed1362289c0048a47008e2992004c005130e0024532400d800a295c0068f3b14d2003c5b18a67002a28440d4872f148e0cb40b5829907ba299200ac00f013e0032007c005001a3cec5348a57000e003c50881a900fa02b421e8c77148e298c532816b07ce0a62007c005001a1f4c3ea8007011602b2006c00514ae261c2328a65001a18245b18a67003a1c7c74b800f142206542af8a46801f1d9c006c005000e02b40028a650956261c3e987d50b7a26c45138009148e01e40218a62801300144d88a270b7a11942b981f914c6096c53483e700ea14b449c83570d35001603484ad000a002456381a1001a051406081b7052a1c8400789d51e762f9c06f8be2801f16c45f1400d800a002456381a100d2003479d8be708b2003c004800d1e762f9c0028ac7034201a40038bed17c6031c73c844d0cde0f9c74b8be11ace11f45d18f0f01f1003e5b18be505ce2f8a006c00913aa1194002800703ba2b1c0d0806917c60b9c01a8be4801300142568069034e00240068f3b001e31e40138063036e19bc14a8e970e4200540ca803100a5005656c80df0299003e0068009034e0182006c005000e00240ef81a7095a01a400784c70c12009c06781b7190e19bc14a8e970e42003403581950cd2005425c8077016e03f4024858b1696213200ac26300ba1d1c46b811712ad003e00481a7000a12b40348007004e06dc33782951d2e1c840068033001e032c06487470b62118c4f4400f8ae607e402a400d95b224042d889988013069c03480091e76003463c8015001e0b9c23184591855003e034801506be19bc74b8005034e002479d800d16c6003c3978020802b01a400281a700123cec0068b63001e31e42568c1d182e118c035867d1d2e1c7c26683e11816093c73084530129003e56c814d15b61164173400d80123cec0d38069000e003406580d3018e116422682e707ce00fc1bd810e801b069c004800d1e76001403485bd053a1c2c21e8c77025a)) (q (ReplayFast.packedGroup 3 0x29740008609001631e4549800914360c8c2af8e610072110422985c902d60c140ca8dad0cfe0aa415782ab0ea223dc51682f3012625741018e98801700040018007000a2a0452e8a3f14d6040401d89910012286c0ee83230022059c516866915260c3c4a282a9055e23dc5b181471cc22a1c53b85c90dee023c03b8a8c80131d9c000c003000e001453580a90006001c00280091e762a340008a5d14d62a541928a81136210f45168c7700720cf41808a7700f6333a004c003000a001c0008a1b152a297451f8a6b1322004451689b1001900060038005000629ac5408a3f001223dc06780c50002002c01c80a90006) (ReplayFast.packedGroup 0 0xe00140018a6b147e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25529 : (runProg 6 (evenMask 217) (s25529,get4 s25529 0) p25529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4224 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z932 u86 86),Z5042,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u120 Z2095 120),(R Z5740 u93 93),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7354 u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z167,(R (R Z4560 u96 96) u102 102),Z167,Z167⟩,⟨(R u87 Z1179 87),(R (R Z5167 u78 78) u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩,⟨⟨(R Z375 u16 16),(R Z4774 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1418,Z5306,Z1418,Z1418⟩,⟨(R u49 Z2528 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨Z568,(R Z4905 u78 78),Z568,Z568⟩,⟨Z1841,(R Z5478 u86 86),Z1841,Z1841⟩,⟨(R u120 Z2821 120),(R Z7053 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4280,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,(R (R Z5073 u78 78) u86 86),Z994,Z994⟩,⟨Z2204,(R Z5768 u96 96),Z2204,Z2204⟩,⟨(R u64 Z3220 64),Z7415,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z191,(R Z4628 u102 102),Z191,Z191⟩,⟨(R u87 Z1196 87),Z5207,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2325 109),(R Z6132 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3521⟩,⟨⟨Z396,(R (R Z4803 u86 86) u96 96),Z396,Z396⟩,⟨Z1573,(R (R Z5363 u93 93) u96 96),Z1573,Z1573⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨(R u45 Z622 45),(R Z4937 u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1886,(R Z5507 u86 86),Z1886,Z1886⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7184 u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4352 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R (R Z5099 u78 78) u86 86),Z1018,Z1018⟩,⟨(R u107 Z2229 107),Z5804,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3324,(R Z7593 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z261,Z4700,Z261,Z261⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6300,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3585⟩,⟨⟨Z460,(R (R Z4849 u93 93) u96 96),Z460,Z460⟩,⟨(R u64 Z1632 64),Z5403,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u120 Z2665 120),(R Z6926 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3816⟩,⟨⟨(R Z747 u16 16),(R Z4963 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨(R u90 Z2988 90),(R Z7303 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1068 u23 23),(R (R Z5147 u78 78) u93 93),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z2247 43),Z5842,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3418⟩,⟨⟨Z328,Z4750,Z328,Z328⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5274 u96 96),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u49 Z2495 49),(R Z6715 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3641⟩,⟨⟨(R Z507 u78 78),Z4873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1755,(R (R (R Z5456 u86 86) u93 93) u102 102),Z1755,Z1755⟩,⟨Z2731,Z6974,Z2731,Z2731⟩,Z3880⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R Z5013 u96 96) u102 102),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z2054,(R (R Z5708 u93 93) u96 96),Z2054,Z2054⟩,⟨(R u107 Z3044 107),(R Z7326 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4236,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u23 23),Z5050,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5751 u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7360 u16 16) u92 92),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z176,(R Z4570 u96 96),Z176,Z176⟩,⟨(R u87 Z1183 87),(R Z5175 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z2306 45),(R Z6040 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩,⟨⟨Z380,Z4778,Z380,Z380⟩,⟨Z1423,(R Z5318 u86 86),Z1423,Z1423⟩,⟨(R u49 Z2532 49),Z6787,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩,⟨⟨(R Z587 u16 16),(R Z4912 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,(R (R Z5483 u86 86) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2869 120),(R (R Z7058 u16 16) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4028⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨Z999,(R Z5079 u78 78),Z999,Z999⟩,⟨(R u43 Z2212 43),(R Z5774 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3261 u128 128),Z7430,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,(R (R Z5214 u86 86) u102 102),Z1201,Z1201⟩,⟨(R u45 Z2330 45),(R Z6236 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3546⟩,⟨⟨Z400,(R Z4807 u86 86),Z400,Z400⟩,⟨Z1579,(R Z5375 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2605 113),(R Z6901 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨(R u45 Z634 45),Z4946,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1890,(R Z5658 u93 93),Z1890,Z1890⟩,⟨Z2946,(R Z7228 u92 92),Z2946,Z2946⟩,(R Z4083 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4368 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5129 u78 78),Z1025,Z1025⟩,⟨(R u107 Z2234 107),Z5815,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,(R Z7647 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4708,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1279 u26 26),(R Z5259 u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3596⟩,⟨⟨Z472,(R Z4856 u93 93),Z472,Z472⟩,⟨Z1678,Z5411,Z1678,Z1678⟩,⟨(R u120 Z2672 120),Z6933,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3823⟩,⟨⟨Z753,Z4993,Z753,Z753⟩,⟨Z2017,(R Z5682 u102 102),Z2017,Z2017⟩,⟨Z2999,(R Z7308 u16 16),Z2999,Z2999⟩,(R (R Z4130 u78 78) u86 86)⟩⟩,⟨⟨⟨Z150,(R Z4520 u93 93),Z150,Z150⟩,⟨Z1099,(R (R Z5151 u78 78) u96 96),Z1099,Z1099⟩,⟨(R u43 Z2251 43),Z5856,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3434⟩,⟨⟨(R u87 Z336 87),(R Z4756 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1364,Z5284,Z1364,Z1364⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3654⟩,⟨⟨(R u43 Z522 43),(R Z4878 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1779 u102 102),(R (R Z5463 u86 86) u93 93),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6994 u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R Z3934 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5018 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2062,(R (R Z5712 u93 93) u96 96),Z2062,Z2062⟩,⟨(R u64 Z3053 64),(R Z7332 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩,(R Z4177 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4244,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),(R (R Z5063 u78 78) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2155,(R Z5756 u96 96),Z2155,Z2155⟩,⟨(R u109 Z3145 109),(R Z7379 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z182,(R Z4592 u102 102),Z182,Z182⟩,⟨(R u87 Z1187 87),(R Z5182 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2311 45),(R Z6064 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩,⟨⟨Z386,(R Z4784 u86 86),Z386,Z386⟩,⟨Z1433,(R Z5322 u86 86),Z1433,Z1433⟩,⟨(R u113 Z2553 113),Z6823,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3721⟩,⟨⟨Z602,(R Z4916 u78 78),Z602,Z602⟩,⟨Z1861,(R Z5489 u86 86),Z1861,Z1861⟩,⟨(R u120 Z2878 120),(R Z7174 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4332 u86 86) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R Z5087 u78 78),Z1003,Z1003⟩,⟨(R u43 Z2218 43),(R Z5782 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3274 64),(R Z7449 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,(R Z5219 u86 86),Z1218,Z1218⟩,⟨(R u45 Z2336 45),(R (R Z6253 u16 16) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3557⟩,⟨⟨Z404,(R Z4838 u93 93),Z404,Z404⟩,⟨Z1588,(R Z5381 u96 96),Z1588,Z1588⟩,⟨Z2648,(R Z6917 u16 16),Z2648,Z2648⟩,Z3773⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4954 u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u109 Z1931 109),(R (R Z5664 u96 96) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7294 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4480,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),(R Z5133 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z2239 107),(R Z5823 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3359,Z7663,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4736 u86 86),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5263 u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2479,(R Z6412 u92 92),Z2479,Z2479⟩,Z3616⟩,⟨⟨(R Z484 u26 26),(R Z4861 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5446 u86 86) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),Z6939,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3847⟩,⟨⟨Z776,Z4999,Z776,Z776⟩,⟨Z2043,Z5688,Z2043,Z2043⟩,⟨(R u43 Z3018 43),(R Z7314 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R (R Z4148 u78 78) u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4534 u93 93),Z159,Z159⟩,⟨Z1107,(R (R Z5157 u78 78) u102 102),Z1107,Z1107⟩,⟨(R u107 Z2271 107),(R Z5968 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3452⟩,⟨⟨Z348,(R (R Z4760 u78 78) u102 102),Z348,Z348⟩,⟨Z1384,(R Z5291 u102 102),Z1384,Z1384⟩,⟨(R u113 Z2513 113),Z6742,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨(R u107 Z547 107),Z4886,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1784,(R (R Z5467 u86 86) u96 96),Z1784,Z1784⟩,⟨Z2804,(R Z6998 u92 92),Z2804,Z2804⟩,(R Z3980 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5026,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u120 Z2081 120),(R Z5722 u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u64 Z3065 64),(R Z7338 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4256 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z5067 u78 78),Z986,Z986⟩,⟨Z2178,(R (R Z5762 u96 96) u102 102),Z2178,Z2178⟩,⟨(R u126 (R u94 Z3203 94) 126),(R Z7390 u16 16),(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨Z187,Z4612,Z187,Z187⟩,⟨(R u87 Z1191 87),(R Z5193 u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2316 109),(R Z6108 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z392,Z4794,Z392,Z392⟩,⟨(R Z1489 u30 30),Z5354,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2557 113),(R Z6843 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩,⟨⟨(R Z615 u92 92),(R Z4927 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1876,(R Z5496 u86 86),Z1876,Z1876⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7178 u16 16) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z5093 u78 78) u86 86),Z1008,Z1008⟩,⟨(R u43 Z2225 43),(R Z5795 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3318,(R Z7527 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z239 65),Z4684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1233 87),Z5249,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6272 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3572⟩,⟨⟨(R u1 Z414 1),Z4843,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1617,(R Z5391 u102 102),Z1617,Z1617⟩,⟨(R Z2653 u56 56),(R Z6921 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3799⟩,⟨⟨(R Z696 u30 30),(R (R Z4958 u86 86) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1956,(R Z5671 u96 96),Z1956,Z1956⟩,⟨(R u126 Z2983 126),(R Z7299 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R (R Z5139 u78 78) u93 93),Z1042,Z1042⟩,⟨(R u43 Z2243 43),(R Z5831 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3395,(R Z7743 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z305,(R Z4743 u102 102),Z305,Z305⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z5269 u96 96) u102 102),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R Z2485 u128 128),(R Z6540 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3632⟩,⟨⟨(R u90 Z499 90),(R Z4867 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1743,(R Z5451 u86 86),Z1743,Z1743⟩,⟨(R u49 Z2700 49),(R Z6961 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3861⟩,⟨⟨Z821,(R Z5007 u93 93),Z821,Z821⟩,⟨Z2049,Z5695,Z2049,Z2049⟩,⟨(R u107 Z3035 107),(R Z7321 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4158 u78 78) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z4550 u93 93),Z163,Z163⟩,⟨(R u87 Z1175 87),(R Z5162 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2275 107),(R Z5991 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3458⟩,⟨⟨Z357,(R Z4765 u78 78),Z357,Z357⟩,⟨(R Z1408 u92 92),Z5298,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2522,(R Z6765 u16 16),Z2522,Z2522⟩,Z3682⟩,⟨⟨(R u107 Z558 107),Z4893,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1807,(R (R Z5473 u86 86) u102 102),Z1807,Z1807⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7016,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z4004⟩,⟨⟨(R Z907 u26 26),(R Z5033 u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u120 Z2085 120),(R (R Z5731 u93 93) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7346 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R Z4210 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z5044,Z936,Z936⟩,⟨(R Z2097 u102 102),(R Z5742 u93 93),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3105,(R (R Z7355 u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z172,(R Z4562 u96 96),Z172,Z172⟩,⟨(R u87 Z1180 87),(R (R Z5169 u78 78) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R Z377 u16 16),Z4775,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1419,Z5311,Z1419,Z1419⟩,⟨(R u49 Z2529 49),(R Z6773 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩,⟨⟨Z573,(R (R Z4906 u78 78) u86 86),Z573,Z573⟩,⟨Z1847,(R Z5480 u86 86),Z1847,Z1847⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7054 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,(R Z5076 u78 78),Z995,Z995⟩,⟨Z2205,(R Z5769 u96 96),Z2205,Z2205⟩,⟨Z3237,Z7419,Z3237,Z3237⟩⟩,⟨⟨Z192,(R Z4632 u102 102),Z192,Z192⟩,⟨(R u87 Z1197 87),(R (R Z5211 u86 86) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2326 109),Z6140,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3522⟩,⟨⟨Z397,(R Z4804 u86 86),Z397,Z397⟩,⟨Z1575,(R Z5368 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2588 49),Z6870,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩,⟨⟨(R u45 Z625 45),Z4940,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1887,(R (R Z5653 u93 93) u96 96),Z1887,Z1887⟩,⟨(R u49 Z2895 49),(R Z7186 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4080 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4358 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R (R Z5101 u78 78) u86 86),Z1019,Z1019⟩,⟨(R u107 Z2230 107),Z5806,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩,⟨⟨Z262,Z4705,Z262,Z262⟩,⟨(R Z1275 u26 26),Z5255,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6304,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3587⟩,⟨⟨Z463,(R (R Z4851 u93 93) u102 102),Z463,Z463⟩,⟨(R u64 Z1634 64),Z5405,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2666 120),(R Z6927 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3818⟩,⟨⟨(R Z748 u16 16),(R Z4965 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1967,Z5679,Z1967,Z1967⟩,⟨(R u126 Z2989 126),(R Z7304 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4120⟩⟩,⟨⟨⟨Z139,Z4512,Z139,Z139⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5148 u78 78) u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u43 Z2248 43),Z5844,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3420⟩,⟨⟨Z331,(R Z4751 u78 78),Z331,Z331⟩,⟨Z1360,(R Z5276 u96 96),Z1360,Z1360⟩,⟨(R u49 Z2496 49),Z6719,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3651⟩,⟨⟨Z512,Z4875,Z512,Z512⟩,⟨Z1756,(R (R Z5457 u86 86) u93 93),Z1756,Z1756⟩,⟨Z2734,Z6975,Z2734,Z2734⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5014 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2056,(R (R (R Z5709 u93 93) u96 96) u102 102),Z2056,Z2056⟩,⟨(R u107 Z3045 107),(R Z7327 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4241,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z960,Z5055,Z960,Z960⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5753 u96 96) u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7370 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z178,(R Z4572 u96 96),Z178,Z178⟩,⟨(R u87 Z1184 87),(R Z5177 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z2308 45),Z6044,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3491⟩,⟨⟨Z381,Z4779,Z381,Z381⟩,⟨Z1430,(R (R Z5319 u86 86) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨(R Z588 u16 16),(R (R Z4913 u78 78) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1856,(R (R Z5485 u86 86) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2870 120),(R Z7066 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4329 u86 86) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R Z5080 u78 78) u102 102),Z1000,Z1000⟩,⟨(R u43 Z2213 43),(R Z5776 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3263,(R Z7445 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z206 1),Z4656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,(R Z5215 u86 86),Z1212,Z1212⟩,⟨(R u45 Z2331 45),(R Z6240 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3547⟩,⟨⟨Z401,(R Z4808 u86 86),Z401,Z401⟩,⟨Z1582,(R Z5376 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2617 113),Z6902,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩,⟨⟨(R u109 Z657 109),Z4947,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u45 Z1892 45),(R Z5660 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2949,Z7232,Z2949,Z2949⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R (R Z5130 u78 78) u102 102),Z1027,Z1027⟩,⟨(R u107 Z2236 107),(R Z5817 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3339,(R Z7648 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4728,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1283 90),(R (R Z5260 u93 93) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,Z3613⟩,⟨⟨Z474,(R Z4858 u93 93),Z474,Z474⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5416,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2673 120),Z6934,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3830⟩,⟨⟨Z772,(R Z4994 u102 102),Z772,Z772⟩,⟨Z2018,(R Z5684 u102 102),Z2018,Z2018⟩,⟨(R u43 Z3005 43),(R Z7309 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4132 u78 78) u86 86)⟩⟩,⟨⟨⟨Z152,(R (R Z4524 u93 93) u102 102),Z152,Z152⟩,⟨Z1101,(R (R Z5152 u78 78) u96 96),Z1101,Z1101⟩,⟨(R u43 Z2252 43),Z5861,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3436⟩,⟨⟨(R u87 Z340 87),(R (R Z4757 u78 78) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1365,(R Z5286 u102 102),Z1365,Z1365⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3656⟩,⟨⟨(R u43 Z531 43),(R Z4880 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1780 u102 102),(R (R Z5464 u86 86) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6995 u92 92),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3962⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5020 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2064,(R (R Z5714 u93 93) u96 96),Z2064,Z2064⟩,⟨Z3056,(R (R Z7333 u16 16) u92 92),Z3056,Z3056⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5064 u78 78),Z970,Z970⟩,⟨Z2175,(R Z5758 u96 96),Z2175,Z2175⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7381 u16 16),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z184,Z4596,Z184,Z184⟩,⟨(R u87 Z1188 87),(R Z5184 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2312 45),Z6072,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500⟩,⟨⟨Z387,Z4787,Z387,Z387⟩,⟨(R Z1435 u26 26),(R Z5324 u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2554 113),Z6833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩,⟨⟨(R Z612 u92 92),(R Z4918 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1862,(R Z5491 u86 86),Z1862,Z1862⟩,⟨(R u120 Z2879 120),(R Z7175 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4338 u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z5090 u78 78) u86 86),Z1004,Z1004⟩,⟨(R u43 Z2221 43),(R Z5787 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u64 Z3283 64),(R Z7451 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4674,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1222 u23 23),(R Z5221 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 Z2338 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3559⟩,⟨⟨Z405,Z4840,Z405,Z405⟩,⟨Z1591,Z5384,Z1591,Z1591⟩,⟨(R Z2650 u56 56),(R Z6918 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3774⟩,⟨⟨(R Z693 u16 16),(R (R Z4955 u86 86) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1944,(R Z5665 u96 96),Z1944,Z1944⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7295 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4484 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),(R Z5135 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5825 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3392,Z7680,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4739,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5265 u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z2482 u128 128),(R Z6456 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3617⟩,⟨⟨(R u90 Z488 90),(R Z4862 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5447 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),Z6942,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3848⟩,⟨⟨Z808,Z5001,Z808,Z808⟩,⟨Z2044,Z5690,Z2044,Z2044⟩,⟨(R u107 Z3028 107),(R Z7315 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4536 u93 93),Z160,Z160⟩,⟨Z1108,(R Z5158 u78 78),Z1108,Z1108⟩,⟨(R u107 Z2272 107),Z5972,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3454⟩,⟨⟨Z353,(R Z4761 u78 78),Z353,Z353⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨(R u113 Z2518 113),(R Z6748 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩,⟨⟨(R u107 Z548 107),Z4888,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u43 Z1789 43),(R (R Z5468 u86 86) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6999 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,Z3984⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨Z2082,(R Z5724 u93 93),Z2082,Z2082⟩,⟨Z3067,(R Z7339 u16 16),Z3067,Z3067⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5068 u78 78),Z989,Z989⟩,⟨Z2201,(R (R Z5763 u96 96) u102 102),Z2201,Z2201⟩,⟨(R u126 (R u94 Z3204 94) 126),(R Z7395 u16 16),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨Z188,Z4620,Z188,Z188⟩,⟨(R u87 Z1192 87),(R Z5197 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2317 109),Z6112,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3510⟩,⟨⟨Z393,Z4798,Z393,Z393⟩,⟨(R Z1490 u30 30),(R Z5355 u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2558 113),Z6857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3741⟩,⟨⟨(R Z616 u92 92),Z4932,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1879,(R Z5498 u86 86),Z1879,Z1879⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7181 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4346 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R (R Z5094 u78 78) u86 86) u102 102),Z1009,Z1009⟩,⟨(R u107 Z2226 107),Z5799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,(R Z7568 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z247,Z4690,Z247,Z247⟩,⟨(R u120 (R u87 Z1234 87) 120),(R Z5250 u102 102),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3575⟩,⟨⟨(R u1 Z423 1),Z4844,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u87 Z1618 87),(R Z5392 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2654 u56 56),(R (R Z6922 u16 16) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3800⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4959 u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1962,(R Z5672 u102 102),Z1962,Z1962⟩,⟨(R u126 Z2984 126),(R Z7300 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩,Z4109⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4494,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1063 u23 23),(R (R (R Z5140 u78 78) u93 93) u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z2244 43),(R Z5836 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3399,(R Z7750 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z307,Z4744,Z307,Z307⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5270 u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R Z2486 u128 128),(R Z6552 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3633⟩,⟨⟨Z500,(R Z4868 u102 102),Z500,Z500⟩,⟨Z1744,(R Z5453 u86 86),Z1744,Z1744⟩,⟨(R u113 Z2714 113),Z6963,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5009 u93 93),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z2050,Z5697,Z2050,Z2050⟩,⟨(R u107 Z3037 107),(R (R Z7322 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨Z164,(R Z4552 u93 93),Z164,Z164⟩,⟨(R u87 Z1176 87),(R Z5164 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2276 107),(R Z5992 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3460⟩,⟨⟨Z359,(R Z4767 u78 78),Z359,Z359⟩,⟨(R Z1409 u92 92),Z5300,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2523 49),(R Z6766 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3683⟩,⟨⟨Z559,Z4895,Z559,Z559⟩,⟨(R u107 Z1815 107),(R Z5474 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2818 120),Z7022,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4008 u93 93)⟩,⟨⟨(R Z908 u26 26),(R Z5035 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u120 Z2092 120),(R Z5735 u93 93),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7347 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R Z4212 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z957 u23 23),Z5046,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5744 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7356 u16 16) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z173,(R Z4564 u96 96),Z173,Z173⟩,⟨(R u87 Z1181 87),(R (R Z5171 u78 78) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2300 45),(R Z6037 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3467⟩,⟨⟨(R Z378 u16 16),(R Z4776 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1420,(R Z5315 u86 86),Z1420,Z1420⟩,⟨(R u49 Z2530 49),(R Z6774 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩,⟨⟨Z579,(R (R Z4910 u78 78) u93 93),Z579,Z579⟩,⟨Z1849,(R (R Z5481 u86 86) u102 102),Z1849,Z1849⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7055 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R (R Z5077 u78 78) u93 93),Z997,Z997⟩,⟨Z2206,(R Z5771 u96 96),Z2206,Z2206⟩,⟨(R Z3258 u128 128),(R Z7424 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z193,(R Z4640 u102 102),Z193,Z193⟩,⟨(R u87 Z1198 87),(R (R Z5212 u86 86) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z2327 109),(R Z6172 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3524⟩,⟨⟨Z398,(R (R Z4805 u86 86) u102 102),Z398,Z398⟩,⟨Z1576,(R Z5372 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2591 49),Z6871,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩,⟨⟨(R u45 Z627 45),(R Z4942 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1888,(R (R Z5655 u93 93) u102 102),Z1888,Z1888⟩,⟨(R u49 Z2902 49),Z7195,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4081 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4360 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,(R (R Z5127 u78 78) u93 93),Z1021,Z1021⟩,⟨(R u107 Z2232 107),Z5808,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,(R Z7644 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z263,Z4706,Z263,Z263⟩,⟨(R Z1276 u26 26),Z5257,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3589⟩,⟨⟨Z466,(R Z4853 u93 93),Z466,Z466⟩,⟨(R u64 Z1643 64),Z5407,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2669,(R Z6928 u16 16),Z2669,Z2669⟩,Z3820⟩,⟨⟨(R Z749 u16 16),(R Z4991 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1969,(R Z5680 u102 102),Z1969,Z1969⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7305 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4514 u93 93) u96 96),Z141,Z141⟩,⟨Z1096,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1096,Z1096⟩,⟨(R u43 Z2249 43),Z5851,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3432⟩,⟨⟨(R u87 Z334 87),(R Z4752 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1361,Z5280,Z1361,Z1361⟩,⟨(R u49 Z2499 49),(R Z6721 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3652⟩,⟨⟨(R u43 Z516 43),(R Z4876 u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1771,(R (R Z5459 u86 86) u93 93),Z1771,Z1771⟩,⟨(R (R Z2755 u56 56) u62 62),Z6978,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5015 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2058,(R (R Z5710 u93 93) u96 96),Z2058,Z2058⟩,⟨Z3047,(R Z7328 u16 16),Z3047,Z3047⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4242,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z962 u23 23),(R Z5057 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5754 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7375 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z179,(R Z4580 u96 96),Z179,Z179⟩,⟨(R u87 Z1185 87),(R Z5178 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z2309 45),Z6052,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩,⟨⟨Z382,Z4781,Z382,Z382⟩,⟨Z1431,(R Z5320 u86 86),Z1431,Z1431⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩,⟨⟨(R Z590 u16 16),(R Z4914 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,(R (R Z5487 u86 86) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2872 120),(R Z7133 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4330 u86 86) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R Z5083 u78 78),Z1001,Z1001⟩,⟨(R u43 Z2214 43),(R Z5778 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3270 64),(R Z7447 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,(R Z5216 u86 86),Z1213,Z1213⟩,⟨(R u45 Z2333 45),(R Z6244 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3553⟩,⟨⟨Z402,(R Z4810 u86 86),Z402,Z402⟩,⟨Z1584,(R Z5377 u96 96),Z1584,Z1584⟩,⟨Z2628,Z6910,Z2628,Z2628⟩,Z3765⟩,⟨⟨(R u109 Z659 109),Z4949,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u45 Z1899 45),(R Z5662 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7251 u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,(R Z5131 u78 78),Z1028,Z1028⟩,⟨(R u107 Z2237 107),(R Z5820 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3351,(R Z7650 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4733 u78 78),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1284 90),(R Z5261 u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2457 u16 16),(R Z6364 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3614⟩,⟨⟨Z477,(R Z4859 u96 96),Z477,Z477⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5444 u86 86) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2674,(R Z6936 u92 92),Z2674,Z2674⟩,Z3842⟩,⟨⟨Z773,Z4995,Z773,Z773⟩,⟨Z2020,(R Z5686 u102 102),Z2020,Z2020⟩,⟨(R u43 Z3009 43),(R (R Z7310 u16 16) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z156,(R Z4528 u93 93),Z156,Z156⟩,⟨Z1102,(R (R Z5154 u78 78) u96 96),Z1102,Z1102⟩,⟨(R u107 Z2269 107),Z5867,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3439⟩,⟨⟨(R u87 Z343 87),(R (R Z4758 u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,(R Z5287 u102 102),Z1371,Z1371⟩,⟨(R u113 Z2509 113),Z6728,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3660⟩,⟨⟨(R u107 Z542 107),(R Z4882 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1781,(R (R (R Z5465 u86 86) u96 96) u102 102),Z1781,Z1781⟩,⟨Z2787,(R Z6996 u92 92),Z2787,Z2787⟩,Z3976⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2067,(R (R Z5716 u93 93) u96 96),Z2067,Z2067⟩,⟨Z3061,(R Z7336 u16 16),Z3061,Z3061⟩,(R Z4179 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z979 87),(R (R Z5065 u78 78) u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2176,(R Z5760 u96 96),Z2176,Z2176⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z7383 u16 16),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z185,Z4600,Z185,Z185⟩,⟨(R u87 Z1189 87),(R Z5186 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z2313 109),Z6073,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3501⟩,⟨⟨Z390,(R Z4789 u96 96),Z390,Z390⟩,⟨(R Z1437 u26 26),(R Z5326 u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2555 113),(R Z6841 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨Z613,(R Z4920 u78 78),Z613,Z613⟩,⟨Z1863,(R Z5493 u86 86),Z1863,Z1863⟩,⟨(R u120 Z2882 120),(R Z7176 u16 16),(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4340 u86 86) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R (R (R Z5091 u78 78) u86 86) u93 93),Z1006,Z1006⟩,⟨(R u43 Z2223 43),(R Z5790 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7464,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u65 Z231 65),Z4676,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5247 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 Z2356 109),(R Z6264 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3560⟩,⟨⟨Z406,(R Z4841 u102 102),Z406,Z406⟩,⟨(R u87 Z1615 87),Z5385,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2651 u56 56),(R Z6919 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3793⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4956 u86 86) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1950,(R Z5666 u96 96),Z1950,Z1950⟩,⟨(R u126 Z2973 126),(R Z7296 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u92 92),(R Z5137 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5827 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3393,(R Z7691 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z300,(R Z4740 u93 93),Z300,Z300⟩,⟨(R u90 Z1341 90),(R Z5267 u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2483,Z6464,Z2483,Z2483⟩,Z3618⟩,⟨⟨Z489,(R Z4863 u96 96),Z489,Z489⟩,⟨Z1731,(R Z5448 u86 86),Z1731,Z1731⟩,⟨(R u49 Z2693 49),(R Z6949 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3849⟩,⟨⟨Z810,(R (R Z5002 u93 93) u96 96),Z810,Z810⟩,⟨Z2046,Z5692,Z2046,Z2046⟩,⟨(R u107 Z3031 107),(R Z7318 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4542 u93 93),Z161,Z161⟩,⟨Z1111,(R Z5159 u78 78),Z1111,Z1111⟩,⟨(R u107 Z2273 107),Z5984,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3455⟩,⟨⟨Z354,(R Z4762 u78 78),Z354,Z354⟩,⟨Z1397,Z5295,Z1397,Z1397⟩,⟨(R u113 Z2520 113),Z6758,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3677⟩,⟨⟨(R u107 Z551 107),Z4889,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1792 43),(R (R Z5470 u86 86) u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u120 Z2815 120),Z7009,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z3990 u86 86)⟩,⟨⟨(R Z904 u26 26),(R Z5030 u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u120 Z2083 120),(R (R Z5727 u93 93) u102 102),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u64 Z3070 64),(R Z7341 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4274 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5070 u78 78),Z990,Z990⟩,⟨Z2202,(R (R Z5765 u96 96) u102 102),Z2202,Z2202⟩,⟨(R (R u126 Z3205 126) u128 128),Z7411,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z189,(R Z4624 u102 102),Z189,Z189⟩,⟨(R u87 Z1194 87),(R Z5198 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3517⟩,⟨⟨Z394,(R Z4801 u86 86),Z394,Z394⟩,⟨Z1492,Z5358,Z1492,Z1492⟩,⟨(R u49 Z2576 49),Z6863,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3756⟩,⟨⟨(R Z617 u92 92),Z4934,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1884,(R Z5500 u86 86),Z1884,Z1884⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7182 u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4348 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1015,(R (R Z5095 u78 78) u86 86),Z1015,Z1015⟩,⟨(R u107 Z2227 107),Z5801,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3320,Z7570,Z3320,Z3320⟩⟩,⟨⟨Z255,Z4692,Z255,Z255⟩,⟨(R u120 (R u87 Z1237 87) 120),Z5251,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3581⟩,⟨⟨(R u65 Z437 65),Z4846,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5394 u102 102),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u120 Z2659 120),(R Z6924 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3810⟩,⟨⟨Z724,(R Z4960 u86 86),Z724,Z724⟩,⟨Z1964,Z5673,Z1964,Z1964⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7301 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1064 u23 23),(R (R Z5143 u78 78) u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z2245 43),Z5838,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3412,(R Z7763 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z309,Z4745,Z309,Z309⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5271 u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u49 Z2490 49),Z6624,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3637⟩,⟨⟨(R u90 Z501 90),Z4870,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1749,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1749,Z1749⟩,⟨(R u113 Z2720 113),Z6967,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5011 u93 93),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2051,Z5699,Z2051,Z2051⟩,⟨(R u107 Z3041 107),(R Z7324 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4556 u96 96),Z165,Z165⟩,⟨(R u87 Z1177 87),(R (R Z5165 u78 78) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2277 107),Z6000,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3462⟩,⟨⟨Z365,(R Z4769 u86 86),Z365,Z365⟩,⟨(R Z1410 u92 92),Z5302,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2524 49),(R Z6767 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨(R u107 Z1827 107),(R Z5475 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2819 120),Z7029,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4010 u96 96)⟩,⟨⟨(R u90 Z923 90),Z5039,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2093,(R Z5737 u93 93),Z2093,Z2093⟩,⟨(R Z3102 u92 92),(R Z7348 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R Z4216 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4234,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z958 u23 23),Z5048,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5746 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u45 Z3121 45),(R (R Z7357 u16 16) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z175,(R Z4568 u96 96),Z175,Z175⟩,⟨(R u87 Z1182 87),(R Z5173 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z2301 45),(R Z6038 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3488⟩,⟨⟨(R Z379 u16 16),Z4777,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1421,(R (R Z5317 u86 86) u96 96),Z1421,Z1421⟩,⟨(R u49 Z2531 49),(R Z6777 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩,⟨⟨(R Z586 u16 16),(R (R Z4911 u78 78) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,(R (R Z5482 u86 86) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2867 120),(R Z7056 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4304,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R (R Z5078 u78 78) u96 96),Z998,Z998⟩,⟨(R u43 Z2210 43),(R Z5773 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3260 u128 128),Z7426,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z194,(R Z4648 u102 102),Z194,Z194⟩,⟨(R u87 Z1199 87),(R Z5213 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2328 109),(R Z6234 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3545⟩,⟨⟨Z399,(R Z4806 u86 86),Z399,Z399⟩,⟨Z1578,(R Z5373 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2603 113),Z6872,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩,⟨⟨(R u45 Z628 45),Z4943,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1889,(R Z5656 u93 93),Z1889,Z1889⟩,⟨Z2942,Z7196,Z2942,Z2942⟩,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4366 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1022,(R (R Z5128 u78 78) u96 96),Z1022,Z1022⟩,⟨(R u107 Z2233 107),Z5810,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3327,(R Z7646 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z267,Z4707,Z267,Z267⟩,⟨(R Z1278 u26 26),(R (R Z5258 u93 93) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6320,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3591⟩,⟨⟨Z470,(R Z4854 u93 93),Z470,Z470⟩,⟨(R (R Z1646 u16 16) u30 30),Z5409,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u120 Z2671 120),(R Z6930 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3821⟩,⟨⟨Z750,(R Z4992 u96 96),Z750,Z750⟩,⟨Z2012,(R Z5681 u102 102),Z2012,Z2012⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7307 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4516 u93 93) u96 96),Z146,Z146⟩,⟨Z1098,(R (R Z5150 u78 78) u96 96),Z1098,Z1098⟩,⟨(R u43 Z2250 43),Z5854,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3433⟩,⟨⟨Z335,(R (R Z4753 u78 78) u86 86),Z335,Z335⟩,⟨Z1362,Z5282,Z1362,Z1362⟩,⟨(R u49 Z2505 49),Z6724,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3653⟩,⟨⟨(R u43 Z519 43),(R Z4877 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1778 u102 102),(R (R Z5461 u86 86) u93 93),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6993 u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3890⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5016 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2060,(R (R Z5711 u93 93) u96 96),Z2060,Z2060⟩,⟨Z3052,(R Z7330 u16 16),Z3052,Z3052⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4243,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z967 87),(R (R Z5058 u78 78) u86 86),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5755 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7378 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z181,(R Z4588 u96 96),Z181,Z181⟩,⟨(R u87 Z1186 87),(R Z5180 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2310 45),Z6056,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩,⟨⟨Z384,Z4783,Z384,Z384⟩,⟨Z1432,(R Z5321 u86 86),Z1432,Z1432⟩,⟨(R u113 Z2552 113),(R Z6819 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨(R Z591 u16 16),(R Z4915 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1859,(R Z5488 u86 86),Z1859,Z1859⟩,⟨(R u120 Z2876 120),(R Z7173 u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z4037⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4331 u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,(R Z5085 u78 78),Z1002,Z1002⟩,⟨(R u43 Z2216 43),(R Z5780 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3271 64),(R Z7448 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u65 Z225 65),Z4664,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,(R Z5217 u86 86),Z1215,Z1215⟩,⟨(R u45 Z2334 45),(R Z6248 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3555⟩,⟨⟨Z403,(R Z4812 u86 86),Z403,Z403⟩,⟨Z1585,(R Z5379 u96 96),Z1585,Z1585⟩,⟨Z2644,Z6911,Z2644,Z2644⟩,Z3767⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4951,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u109 Z1930 109),(R Z5663 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2970 u26 26),(R Z7293 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R Z4090 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4476 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z5132 u78 78),Z1031,Z1031⟩,⟨(R u107 Z2238 107),(R Z5822 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,Z7660,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4735,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5262 u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2476,Z6404,Z2476,Z2476⟩,Z3615⟩,⟨⟨(R Z483 u26 26),(R (R Z4860 u96 96) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5445 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2678,Z6938,Z2678,Z2678⟩,Z3843⟩,⟨⟨Z775,Z4997,Z775,Z775⟩,⟨Z2021,Z5687,Z2021,Z2021⟩,⟨(R u43 Z3016 43),(R Z7313 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4532 u93 93),Z158,Z158⟩,⟨Z1105,(R (R Z5156 u78 78) u96 96),Z1105,Z1105⟩,⟨(R u107 Z2270 107),Z5953,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3451⟩,⟨⟨(R u87 Z346 87),(R Z4759 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1383,(R Z5289 u102 102),Z1383,Z1383⟩,⟨(R u113 Z2510 113),(R Z6732 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩,⟨⟨(R u107 Z545 107),Z4883,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1782 u102 102),(R (R Z5466 u86 86) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2801,(R Z6997 u92 92),Z2801,Z2801⟩,(R Z3978 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5024,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2080,(R Z5720 u93 93),Z2080,Z2080⟩,⟨(R u64 Z3063 64),(R Z7337 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z980 87),(R Z5066 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2177,(R (R Z5761 u96 96) u102 102),Z2177,Z2177⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7386 u16 16),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z186,Z4604,Z186,Z186⟩,⟨(R u87 Z1190 87),(R Z5191 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2315 109),Z6085,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3503⟩,⟨⟨Z391,Z4793,Z391,Z391⟩,⟨Z1477,(R Z5353 u96 96),Z1477,Z1477⟩,⟨(R u113 Z2556 113),(R Z6842 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R Z614 u92 92),(R Z4926 u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1875,(R Z5494 u86 86),Z1875,Z1875⟩,⟨(R u120 Z2885 120),(R Z7177 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4342 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R (R (R Z5092 u78 78) u86 86) u96 96),Z1007,Z1007⟩,⟨(R u43 Z2224 43),(R Z5791 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z237 65),Z4682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1227 u56 56),(R Z5248 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6269 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3561⟩,⟨⟨(R u1 Z408 1),Z4842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1616 87),Z5389,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2652,(R Z6920 u16 16),Z2652,Z2652⟩,Z3794⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4957 u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1955,(R Z5667 u96 96),Z1955,Z1955⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7297 u16 16) u92 92),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4490,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u92 92),(R (R (R Z5138 u78 78) u93 93) u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2242,(R Z5829 u102 102),Z2242,Z2242⟩,⟨Z3394,(R Z7741 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z304,(R Z4741 u96 96),Z304,Z304⟩,⟨(R u90 Z1342 90),(R Z5268 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2484 u128 128),Z6476,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3620⟩,⟨⟨(R u90 Z495 90),(R Z4865 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1742,(R Z5449 u86 86),Z1742,Z1742⟩,⟨(R u49 Z2694 49),Z6959,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3854⟩,⟨⟨Z812,(R Z5003 u93 93),Z812,Z812⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u107 Z3033 107),(R Z7320 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z162,(R Z4544 u93 93),Z162,Z162⟩,⟨Z1114,(R Z5160 u78 78),Z1114,Z1114⟩,⟨(R u107 Z2274 107),(R Z5989 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3456⟩,⟨⟨Z356,(R Z4763 u78 78),Z356,Z356⟩,⟨(R Z1407 u92 92),Z5297,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2521 113),(R Z6764 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨(R u107 Z557 107),Z4891,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u43 Z1793 43),(R (R Z5472 u86 86) u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2816 120),Z7012,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z3992 u86 86)⟩,⟨⟨(R Z905 u26 26),(R Z5031 u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2084,(R (R Z5729 u93 93) u102 102),Z2084,Z2084⟩,⟨(R Z3099 u128 128),(R (R Z7343 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4276 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R Z5072 u78 78),Z991,Z991⟩,⟨Z2203,(R (R Z5767 u96 96) u102 102),Z2203,Z2203⟩,⟨Z3211,(R Z7413 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z190,(R Z4626 u102 102),Z190,Z190⟩,⟨(R u87 Z1195 87),Z5203,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2324 109),Z6124,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3519⟩,⟨⟨Z395,(R (R Z4802 u86 86) u93 93),Z395,Z395⟩,⟨Z1572,Z5360,Z1572,Z1572⟩,⟨(R u49 Z2579 49),Z6864,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨Z618,Z4936,Z618,Z618⟩,⟨Z1885,(R Z5502 u86 86),Z1885,Z1885⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7183 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,(R (R Z5097 u78 78) u86 86),Z1016,Z1016⟩,⟨(R u107 Z2228 107),Z5802,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,Z7574,Z3322,Z3322⟩⟩,⟨⟨Z256,Z4698,Z256,Z256⟩,⟨(R u120 Z1246 120),Z5252,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6296,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3582⟩,⟨⟨Z459,Z4848,Z459,Z459⟩,⟨Z1630,(R Z5396 u102 102),Z1630,Z1630⟩,⟨(R u120 Z2660 120),(R Z6925 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3814⟩,⟨⟨(R Z746 u16 16),(R Z4961 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1965,Z5674,Z1965,Z1965⟩,⟨(R u90 Z2987 90),(R Z7302 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4504,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1065 u23 23),(R (R Z5145 u78 78) u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2246 43),Z5840,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨Z318,Z4748,Z318,Z318⟩,⟨(R u90 Z1353 90),(R Z5272 u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u49 Z2491 49),Z6648,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3639⟩,⟨⟨(R u90 Z505 90),Z4871,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1754,(R (R Z5455 u86 86) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2726 113),(R Z6972 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5012 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2053,Z5701,Z2053,Z2053⟩,⟨(R u107 Z3042 107),(R Z7325 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4558 u96 96) u102 102),Z166,Z166⟩,⟨(R u87 Z1178 87),(R (R Z5166 u78 78) u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2278 107),Z6006,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3463⟩,⟨⟨(R Z374 u16 16),(R Z4773 u93 93),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1411 u92 92),Z5304,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2527 49),(R Z6768 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩,⟨⟨Z567,Z4902,Z567,Z567⟩,⟨Z1837,(R Z5476 u86 86),Z1837,Z1837⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7037 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R Z4012 u96 96)⟩,⟨⟨(R u90 Z924 90),Z5041,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u120 Z2094 120),(R Z5738 u93 93),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7351 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25529 ok25529)
