import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s15581 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822320294045380313118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 801732003874881574) (lf 26941189349391) (lf 26941189349391)) (lf 2056403) (lf 139651063988248)) (node (node (lf 11476787339) (lf 9371846805035894243374) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 936845484885508144) (lf 1531963) (lf 1531963)) (lf 16040911047) (lf 954842291477118992)) (node (node (lf 7674638256168252833928) (lf 14966587452) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 13490512007) (lf 1908953) (lf 95660598951960)) (node (node (lf 15100813457) (lf 7674584201973245181964) (lf 15100813457) (lf 15100813457)) (lf 5436416017) (lf 3178813) (lf 837764092583575580))) (node (node (node (lf 1089541) (lf 1008901980485435432) (lf 1089541) (lf 1089541)) (node (lf 97318524510351) (lf 107762877497404) (lf 97318524510351) (lf 97318524510351)) (lf 794719) (lf 954870333990141982)) (node (node (lf 1171471) (lf 1144016568389681204) (lf 1171471) (lf 1171471)) (node (lf 33539064504349) (lf 8560226103384309628990) (lf 33539064504349) (lf 33539064504349)) (lf 1876141) (lf 1008885487810969616)) (node (node (lf 116558232961156) (lf 6124949611188743929864) (lf 116558232961156) (lf 116558232961156)) (lf 128107668971721) (lf 1148555360443678942) (lf 95661001654296)) (node (node (lf 95668720124038) (lf 1044912086343712780) (lf 95668720124038) (lf 95668720124038)) (lf 64327135043605) (lf 3375445) (lf 123151745187868))) (node (node (node (lf 2617319431) (lf 1008922871206674472) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 8560081973902582349860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1013431976446263456) (lf 116561319460916)) (node (node (lf 1187857) (lf 1008922871206674486) (lf 1187857) (lf 1187857)) (lf 12819325103) (lf 1144045712428351662) (lf 8264979093723850162192)) (node (node (lf 1261056275853262856) (lf 7674584199774221926408) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 51132458639373) (lf 3227925) (lf 139646432886808)) (node (node (lf 90067113590792198824411146) (lf 747685509006147604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1777815) (lf 3514795) (lf 1144037459110920220))) (node (node (node (lf 40134926016521) (lf 954857684640301100) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266595197074) (lf 9002803832771928522790) (lf 102266595197074) (lf 102266595197074)) (lf 6778560549) (lf 1008922877850550356)) (node (node (lf 97316511015053) (lf 954876376337989708) (lf 97316511015053) (lf 97316511015053)) (lf 1663171) (lf 2007283) (lf 95660598853656)) (node (node (lf 1302559) (lf 9002947931467330224136) (lf 1302559) (lf 1302559)) (lf 8781650092566125297806) (lf 3473695) (lf 837756396002066460)) (node (node (lf 24741897609229) (lf 7010555462912068419604) (lf 24741897609229) (lf 24741897609229)) (lf 1777865) (lf 3539327) (lf 7822203200455068467230)))) (node (node (node (node (lf 1335429) (lf 8265096195010743402526) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 801734202898137130) (lf 61026184060943) (lf 61026184060943)) (lf 2056347) (lf 13086851100)) (node (node (lf 15944059559947) (lf 9371873826633658515502) (lf 15944059559947) (lf 15944059559947)) (node (lf 34638576115755) (lf 8781505959779352690736) (lf 34638576115755) (lf 34638576115755)) (lf 7047028777) (lf 6346391609265000529936)) (node (node (lf 10134659219) (lf 122606552842276) (lf 10134659219) (lf 10134659219)) (lf 40136939708425) (lf 2089211) (lf 5100601368)) (node (node (lf 352291) (lf 8560036924712169029644) (lf 352291) (lf 352291)) (lf 123709085573265) (lf 3227973) (lf 954857684640038940))) (node (node (node (lf 9463472261) (lf 116553870114856) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 134151156957244) (lf 131403519221903) (lf 131403519221903)) (lf 1843423) (lf 95668450738216)) (node (node (lf 43433863667727) (lf 123151745384500) (lf 43433863667727) (lf 43433863667727)) (lf 1423171020843745308) (lf 8523735143) (lf 8264916043329066860560)) (node (node (lf 14228299908) (lf 8559919828922833928200) (lf 14228299908) (lf 14228299908)) (lf 7969930299079227113608) (lf 3162371) (lf 1144009971319816216)) (node (node (lf 26940786663461) (lf 801728704132038670) (lf 26940786663461) (lf 26940786663461)) (lf 8117540287063797563540) (lf 3539285) (lf 123151745204252))) (node (node (node (lf 10134560903) (lf 1008900880973856812) (lf 10134560903) (lf 10134560903)) (node (lf 3288703017) (lf 9002812838871671652388) (lf 3288703017) (lf 3288703017)) (lf 1925349) (lf 116561319460918)) (node (node (lf 26939175854089) (lf 954865381221695546) (lf 26939175854089) (lf 26939175854089)) (lf 17114325167) (lf 860241) (lf 8265042144118633463824)) (node (node (lf 3959660571) (lf 7674593206973476683784) (lf 3959660571) (lf 3959660571)) (lf 12249052440094493409292) (lf 3473689) (lf 954873077803057176)) (node (node (lf 102815948431499) (lf 855771900063236116) (lf 102815948431499) (lf 102815948431499)) (lf 2023575) (lf 3482023) (lf 86865042800670))) (node (node (node (lf 110510650499205) (lf 8265096202707324796972) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834789) (lf 8781505954281794551846) (lf 33538661834789) (lf 33538661834789)) (lf 2007269) (lf 774698303697911824)) (node (node (lf 97317584773263) (lf 9371900865823608832078) (lf 97317584773263) (lf 97317584773263)) (lf 97926681115943859833552900) (lf 8523800631) (lf 116553869918232)) (node (node (lf 10551960982613777367054) (lf 666609714691473420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412365) (lf 3162407) (lf 94560953106460)) (node (node (lf 33538393350157) (lf 9002812830075578630164) (lf 33538393350157) (lf 33538393350157)) (lf 679963) (lf 107212047826960) (lf 86866519293982)))) (node (node (node (node (lf 1335431) (lf 94561624227880) (lf 1335431) (lf 1335431)) (node (lf 34637770743823) (lf 96767761154096) (lf 34637770743823) (lf 34637770743823)) (lf 6510321741) (lf 123158389325852)) (node (node (lf 42334217805837) (lf 102258474139700) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015911276715) (lf 1044939574134423612) (lf 105015911276715) (lf 105015911276715)) (lf 1958123) (lf 7822131135164449013776)) (node (node (lf 1220629) (lf 122606687060006) (lf 1220629) (lf 1220629)) (lf 128106595147973) (lf 17114816755) (lf 94561490010136)) (node (node (lf 1466531) (lf 792710504258076684) (lf 1466531) (lf 1466531)) (lf 123159329702032) (lf 3244363) (lf 95661135872028))) (node (node (node (lf 10000375941) (lf 123151745204264) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746027) (lf 7674593222366639472676) (lf 131404458746027) (lf 131404458746027)) (lf 1843297) (lf 954870335063883822)) (node (node (lf 113811198713999) (lf 1008922871206674484) (lf 113811198713999) (lf 113811198713999)) (lf 69823216705591) (lf 69826438094895) (lf 954842291477315600)) (node (node (lf 3691241495) (lf 6493920521460625080328) (lf 3691241495) (lf 3691241495)) (lf 8560262142083443753096) (lf 3178761) (lf 5100699672)) (node (node (lf 57727649128487) (lf 765690006005432334) (lf 57727649128487) (lf 57727649128487)) (lf 974937) (lf 3359067) (lf 1144016568389681180))) (node (node (node (lf 11208351879) (lf 927836086473244716) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 1098968476816998436) (lf 11879702701) (lf 11879702701)) (lf 1990887) (lf 954870335869190202)) (node (node (lf 44531361882121) (lf 8265096210403906191418) (lf 44531361882121) (lf 44531361882121)) (lf 1564849) (lf 8255348851) (lf 7822347307946563190800)) (node (node (lf 12550627475) (lf 7674638242969750470664) (lf 12550627475) (lf 12550627475)) (lf 100949364644900102929465358) (lf 3391773) (lf 1008922871206674456)) (node (node (lf 8633859947400709554314) (lf 6493992585651732906004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973385241) (lf 3252619) (lf 1144001175226744862))) (node (node (node (lf 109960827576454) (lf 954858784151732270) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 7674638261661448142890) (lf 64324987412517) (lf 64324987412517)) (lf 15369543845) (lf 1143993478645219344)) (node (node (lf 114908697043081) (lf 936823494854443016) (lf 114908697043081) (lf 114908697043081)) (lf 1026930679425286276) (lf 17114783987) (lf 774706000279355416)) (node (node (lf 8191075032088930599054) (lf 747685508469276684) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 6510223439) (lf 3244337) (lf 102258474024988)) (node (node (lf 11611234469) (lf 765702107344224292) (lf 11611234469) (lf 11611234469)) (lf 104576584825608356753915930) (lf 13086457880) (lf 837756396002263070)))) (node (node (node (node (lf 1597579) (lf 1144008871808172072) (lf 1597579) (lf 1597579)) (node (lf 61027123585063) (lf 855781796473192498) (lf 61027123585063) (lf 61027123585063)) (lf 6241755165) (lf 107212987334686)) (node (node (lf 774698310208405636) (lf 139646432886836) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1126004372998078634) (lf 1044949469739221052) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16040943819) (lf 79168461406224)) (node (node (lf 46732801187861) (lf 1044957720908464176) (lf 46732801187861) (lf 46732801187861)) (lf 128107132035269) (lf 16779215068) (lf 927836086473162776)) (node (node (lf 1026915284114751620) (lf 8560081960708442816524) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728707) (lf 3359055) (lf 1144009971319816220))) (node (node (node (lf 13221666949) (lf 1144016568389681192) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 7674611236765148987428) (lf 131404458745999) (lf 131404458745999)) (lf 1013431976714764496) (lf 13086670900)) (node (node (lf 7600842263877932630150) (lf 1144016568389681206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 34638307647519) (lf 1144045712696983758) (lf 954842291477331984)) (node (node (lf 1261021641035644936) (lf 87970057519112) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 13893197963) (lf 3440913) (lf 139646432870424)) (node (node (lf 57727112224777) (lf 936826793187835918) (lf 57727112224777) (lf 57727112224777)) (lf 581655) (lf 3375457) (lf 954876376337989660))) (node (node (node (lf 1122313) (lf 7822257251347178405932) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 792724797909237798) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 139651063988300)) (node (node (lf 10035389090457605750792) (lf 954873077803089992) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 565315) (lf 9224480056519836713138) (lf 9371954874934276915216)) (node (node (lf 10478164980977407000588) (lf 1044909887320457224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 131405666967695) (lf 3522845) (lf 774706000279355420)) (node (node (lf 26941055131685) (lf 6494001592850987663380) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 3359103) (lf 6862963501421172195358))) (node (node (node (lf 2885804043) (lf 1144009971319881774) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299797) (lf 1044928579018129450) (lf 64325524299797) (lf 64325524299797)) (lf 16577798375) (lf 783705503086903312)) (node (node (lf 114909770817673) (lf 1004399483322499084) (lf 114909770817673) (lf 114909770817673)) (lf 5302198343) (lf 2023657) (lf 954849988058529816)) (node (node (lf 8191210140077751713934) (lf 936836692819181580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6510223437) (lf 3506487) (lf 123151745089564)) (node (node (lf 11611185293) (lf 855774099891798052) (lf 11611185293) (lf 11611185293)) (lf 2056413) (lf 113262784528408) (lf 837756397210255390))))) (node (node (node (node (node (lf 1106053) (lf 954849988058906654) (lf 1106053) (lf 1106053)) (node (lf 61026184060971) (lf 91270203015206) (lf 61026184060971) (lf 61026184060971)) (lf 1728667) (lf 107212987154460)) (node (node (lf 11476885643) (lf 1008901980485681198) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399027) (lf 1044931877553012784) (lf 34638710399027) (lf 34638710399027)) (lf 16040911015) (lf 1008885487810871312)) (node (node (lf 1543675923) (lf 1004393987374891044) (lf 1543675923) (lf 1543675923)) (lf 15503843527) (lf 135256306680024) (lf 3489988632)) (node (node (lf 123156108132496) (lf 8560027917512914272268) (lf 123156108132496) (lf 123156108132496)) (lf 6510223377) (lf 3244349) (lf 900814488306286620))) (node (node (node (lf 872488965) (lf 1144009971319816232) (lf 872488965) (lf 872488965)) (node (lf 131403519221931) (lf 114359947362364) (lf 131403519221931) (lf 131403519221931)) (lf 778319) (lf 1008913529518686238)) (node (node (lf 25840603766799) (lf 954873077803057204) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064438813) (lf 8781587032269226901566) (lf 33539064438813) (lf 33539064438813)) (lf 15705342124) (lf 1143993478645350416)) (node (node (lf 14228299922) (lf 6493884492663606050824) (lf 14228299922) (lf 14228299922)) (lf 128107132035209) (lf 1148555360443547838) (lf 837765192095219736)) (node (node (lf 126455515504802) (lf 1071933684510588940) (lf 126455515504802) (lf 126455515504802)) (lf 102762089264516544363790356) (lf 3391829) (lf 139646432870428))) (node (node (node (lf 4764803079) (lf 1144030862041055272) (lf 4764803079) (lf 4764803079)) (node (lf 26941189333009) (lf 8781442902787499622436) (lf 26941189333009) (lf 26941189333009)) (lf 942115) (lf 123158389325876)) (node (node (lf 9346855575561) (lf 1144030862041055286) (lf 9346855575561) (lf 9346855575561)) (lf 12819325087) (lf 909417) (lf 9371783738148436525072)) (node (node (lf 1261056275853246472) (lf 8560027915313891016712) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 12249052440094493458500) (lf 3375385) (lf 954865381221548056)) (node (node (lf 90068884478223274941366282) (lf 792721505279934484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 2023647) (lf 3309923) (lf 774706000279437342))) (node (node (node (lf 40134926082057) (lf 1008900880974053420) (lf 40134926082057) (lf 40134926082057)) (node (lf 133053390676130) (lf 855775192826740774) (lf 133053390676130) (lf 133053390676130)) (lf 1908965) (lf 1144030866671910996)) (node (node (lf 114908697059469) (lf 1008919572671742028) (lf 114908697059469) (lf 114908697059469)) (lf 46734412161093) (lf 16443662549) (lf 3489890328)) (node (node (lf 10551960965571011592206) (lf 720654015100207116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8781650092566125265038) (lf 3490079) (lf 954849988058529820)) (node (node (lf 33538124898317) (lf 8781442893991406600212) (lf 33538124898317) (lf 33538124898317)) (lf 761931) (lf 107212047581200) (lf 8264925058224903012382)))) (node (node (node (node (lf 1597573) (lf 9371900839435329765406) (lf 1597573) (lf 1597573)) (node (lf 34637770743847) (lf 93469226270762) (lf 34637770743847) (lf 34637770743847)) (lf 9224371956932425629850) (lf 113262784528412)) (node (node (lf 15944059559941) (lf 8265096203806836424750) (lf 15944059559941) (lf 15944059559941)) (node (lf 94905178124558541550665754) (lf 8560226095687728234544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638257865) (lf 711647909451644944)) (node (node (lf 10403094675) (lf 1044957720103157796) (lf 10403094675) (lf 10403094675)) (lf 57729259970569) (lf 2056435) (lf 116553870016536)) (node (node (lf 1351843) (lf 6494019602851450667020) (lf 1351843) (lf 1351843)) (lf 123159329751240) (lf 3260741) (lf 1008900880973791260))) (node (node (node (lf 10000343173) (lf 123151745187880) (lf 10000343173) (lf 10000343173)) (node (lf 105015105904807) (lf 1098982773421408318) (lf 105015105904807) (lf 105015105904807)) (lf 1827023) (lf 123158389325864)) (node (node (lf 81605370723237347941498886) (lf 139646433067060) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1564735) (lf 8523735119) (lf 9371720687753653223440)) (node (node (lf 1237015) (lf 720654014831771656) (lf 1237015) (lf 1237015)) (lf 8560226109437932765320) (lf 3252619) (lf 3624304664)) (node (node (lf 22542605918217) (lf 87970460172302) (lf 22542605918217) (lf 22542605918217)) (lf 9003002018649834406036) (lf 3359063) (lf 139646432886812))) (node (node (node (lf 11208302727) (lf 1144008871808237612) (lf 11208302727) (lf 11208302727)) (node (lf 3288702993) (lf 936838887815741476) (lf 3288702993) (lf 3288702993)) (lf 1990885) (lf 123158389325878)) (node (node (lf 44531361898505) (lf 1144016568389828666) (lf 44531361898505) (lf 44531361898505)) (lf 17114325151) (lf 860209) (lf 927820693310636048)) (node (node (lf 3959676955) (lf 8560036922513145774088) (lf 3959676955) (lf 3959676955)) (lf 61028197523471) (lf 3490073) (lf 116553870311448)) (node (node (lf 129205167038635) (lf 1071944682177413140) (lf 129205167038635) (lf 129205167038635)) (lf 9076798002143725928598) (lf 3539313) (lf 837756396002148382))) (node (node (node (lf 79174032212100) (lf 9371900847131911159852) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538661834773) (lf 8560226090190170095654) (lf 33538661834773) (lf 33538661834773)) (lf 1876165) (lf 79168327057424)) (node (node (lf 114909770817679) (lf 9371954912317672259668) (lf 114909770817679) (lf 114909770817679)) (lf 125908377215173) (lf 2023667) (lf 123151744991256)) (node (node (lf 86441664369572064459407374) (lf 7010429357724455305228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 5436465229) (lf 3424553) (lf 95660598951964)) (node (node (lf 33538124849165) (lf 855765297222090772) (lf 33538124849165) (lf 33538124849165)) (lf 1007691) (lf 878304191582781456) (lf 954849988058710046)))) (node (node (node (node (lf 1597575) (lf 837764092583575592) (lf 1597575) (lf 1597575)) (node (lf 61027123585067) (lf 1044931881311469616) (lf 61027123585067) (lf 61027123585067)) (lf 6510321693) (lf 139651063988252)) (node (node (lf 95117487743109) (lf 5100716084) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015911211163) (lf 1071961172301299772) (lf 105015911211163) (lf 105015911211163)) (lf 2056427) (lf 9371657637358869921808)) (node (node (lf 29139004497941) (lf 1044957720237375526) (lf 29139004497941) (lf 29139004497941)) (lf 128107132035271) (lf 17114816699) (lf 94561624227864)) (node (node (lf 1351717) (lf 7010555458514021908492) (lf 1351717) (lf 1351717)) (lf 696403) (lf 3375437) (lf 837765192095219740))) (node (node (node (lf 11074117765) (lf 139646432886824) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 8560036937906308562980) (lf 131403384971407) (lf 131403384971407)) (lf 12986944728738600517712) (lf 1008901984982138926)) (node (node (lf 113811198697607) (lf 1144030862041055284) (lf 113811198697607) (lf 113811198697607)) (lf 34638576082975) (lf 140203773485263) (lf 1008885487811067920)) (node (node (lf 10671546515) (lf 666607515668217864) (lf 10671546515) (lf 10671546515)) (lf 5302231115) (lf 3293455) (lf 113254932578328)) (node (node (lf 57727112241161) (lf 792711603769704462) (lf 57727112241161) (lf 57727112241161)) (lf 729111) (lf 3391835) (lf 954873077803057180))) (node (node (node (lf 13355835527) (lf 954857684640120876) (lf 13355835527) (lf 13355835527)) (node (lf 11879702673) (lf 8560226089090658467876) (lf 11879702673) (lf 11879702673)) (lf 1892547) (lf 1008913531397734458)) (node (node (lf 44533509398541) (lf 9371900854828492554298) (lf 44533509398541) (lf 44533509398541)) (lf 1564833) (lf 7852679219) (lf 8265069165716397735952)) (node (node (lf 12550627467) (lf 8560081958509419560968) (lf 12550627467) (lf 12550627467)) (lf 100949364644900102929432590) (lf 3440925) (lf 1144030862041055256)) (node (node (lf 8633913990596238000266) (lf 6567779561946705330196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510288921) (lf 3449251) (lf 6420241643651337650206))) (node (node (node (lf 109960827576452) (lf 1008901980485484590) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412501) (lf 8560081977201117233194) (lf 64324987412501) (lf 64324987412501)) (lf 7047274535) (lf 711647907975233552)) (node (node (lf 97317584773261) (lf 936823495659749384) (lf 97317584773261) (lf 97317584773261)) (lf 8412670170696942895236) (lf 17114783975) (lf 86864908501016)) (node (node (lf 8191210140627843104918) (lf 765699906978791436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 53331750412305) (lf 3359031) (lf 5100601372)) (node (node (lf 11611234445) (lf 792723705108496420) (lf 11611234445) (lf 11611234445)) (lf 1827037) (lf 107212987154456) (lf 954849988058726430)))) (node (node (node (node (lf 1335443) (lf 95661001654312) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 936846589766008882) (lf 61026049777679) (lf 61026049777679)) (lf 15101305045) (lf 878304192522305566)) (node (node (lf 94567664820362) (lf 927843783054671924) (lf 94567664820362) (lf 94567664820362)) (node (lf 1126004372998078618) (lf 1071971067906097212) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943787) (lf 837748699420753936)) (node (node (lf 83418980840616371454885892) (lf 127557509644348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 114912455598217) (lf 8523833455) (lf 954857684640038936)) (node (node (lf 125355399856260) (lf 8781442889593360089100) (lf 125355399856260) (lf 125355399856260)) (lf 1990867) (lf 3440975) (lf 3624304668))) (node (node (node (lf 13221798021) (lf 954873077803057192) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 8560054952304818077732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8302034753247350751392) (lf 107214866432052)) (node (node (lf 7600842271574581174410) (lf 116553870311478) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 69823216672815) (lf 1144045712696983726) (lf 1008885487811084304)) (node (node (lf 10330573011789929414664) (lf 6125057697579801018376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1053955576127045770) (lf 3457297) (lf 102258474139672)) (node (node (lf 57727649128457) (lf 1044913185855340558) (lf 57727649128457) (lf 57727649128457)) (lf 103367511432038938879508502) (lf 3408225) (lf 1144027563506122780))) (node (node (node (lf 13745036271623) (lf 8264979109117012951084) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284441139) (lf 7010555472807673069606) (lf 32439284441139) (lf 32439284441139)) (lf 1597603) (lf 954876383787122766)) (node (node (lf 10035389090457605734408) (lf 1008916274136842312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 581699) (lf 2007157) (lf 86863432089624)) (node (node (lf 10478164998020038606868) (lf 7674728314962298044424) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 131405532684431) (lf 3359007) (lf 783713199668314140)) (node (node (lf 33538393350187) (lf 6567788569145960087572) (lf 33538393350187) (lf 33538393350187)) (lf 1777877) (lf 3383707) (lf 7822194193255813709854))) (node (node (node (lf 9597722763) (lf 8264979110216524578862) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 1071950177185005610) (lf 64324987297813) (lf 64324987297813)) (lf 15638257863) (lf 79168327090192)) (node (node (lf 6493974569610265067656) (lf 116007872462860) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 98531217785703672605851654) (lf 16443580633) (lf 1008893184392282136)) (node (node (lf 10805829777) (lf 6272631652368769122316) (lf 10805829777) (lf 10805829777)) (lf 53331750395921) (lf 3359035) (lf 139646432772124)) (node (node (lf 792728653582860428) (lf 936838893184614436) (lf 792728653582860428) (lf 792728653582860428)) (lf 1810587) (lf 116559171977240) (lf 7822257243650597011486))))) (node (node (node (node (node (lf 1138821) (lf 1144001175227039774) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 1071947981517602854) (lf 26941189316623) (lf 26941189316623)) (lf 2056395) (lf 107214061027356)) (node (node (lf 13624500363) (lf 1144009971320061998) (lf 13624500363) (lf 13624500363)) (node (lf 34638710399019) (lf 1071953475719888944) (lf 34638710399019) (lf 34638710399019)) (lf 15503777959) (lf 1143993478645252112)) (node (node (lf 1812111379) (lf 1004399484933111844) (lf 1812111379) (lf 1812111379)) (lf 13893165191) (lf 2056315) (lf 3624206360)) (node (node (lf 303139) (lf 8781388846397831544844) (lf 303139) (lf 303139)) (lf 123709085573321) (lf 3547567) (lf 94563100622876))) (node (node (node (lf 4630585349) (lf 3624304680) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 127554087092284) (lf 97318524477583) (lf 97318524477583)) (lf 1040479) (lf 1144021518340046878)) (node (node (lf 43432789811215) (lf 1144024264971190324) (lf 43432789811215) (lf 43432789811215)) (lf 33538661785629) (lf 1957999) (lf 774698304369164304)) (node (node (lf 116558232961156) (lf 630578718649188360) (lf 116558232961156) (lf 116558232961156)) (lf 128107668906121) (lf 1148555359906676926) (lf 954858784151683096)) (node (node (lf 1035923583015338118) (lf 747685508603494414) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 102762974726248130400632852) (lf 3424597) (lf 102258474139676))) (node (node (node (lf 4765048839) (lf 1144037459110920232) (lf 4765048839) (lf 4765048839)) (node (lf 3288719401) (lf 801730897652367396) (lf 3288719401) (lf 3288719401)) (lf 106994141370981130044981282) (lf 139651063988276)) (node (node (lf 26939175854093) (lf 1144037459110920246) (lf 26939175854093) (lf 26939175854093)) (lf 17114325179) (lf 909393) (lf 900799095412162576)) (node (node (lf 1269787) (lf 6494001586253917896712) (lf 1269787) (lf 1269787)) (lf 12248998395249496195084) (lf 3408153) (lf 1008908577555300376)) (node (node (lf 102816082665643) (lf 801728704534691860) (lf 102816082665643) (lf 102816082665643)) (lf 2023623) (lf 3285391) (lf 783713199668396062))) (node (node (node (lf 79791760605864921497911300) (lf 1144008871808434220) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133052920774802) (lf 1044926379994873894) (lf 133052920774802) (lf 133052920774802)) (lf 15638241477) (lf 1144037463741677664)) (node (node (lf 88520417992841) (lf 1008922871206674508) (lf 88520417992841) (lf 88520417992841)) (lf 97926681079912863791333380) (lf 2007269) (lf 3624108056)) (node (node (lf 10551960982613777399830) (lf 639588116927201292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8781650092016033906830) (lf 3522847) (lf 1008893184392282140)) (node (node (lf 33538393350181) (lf 801722101559345172) (lf 33538393350181) (lf 33538393350181)) (lf 1007709) (lf 107212047613968) (lf 86865042898974)))) (node (node (node (node (lf 1138823) (lf 9371954882630858309662) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 855777398426681386) (lf 25841409253391) (lf 25841409253391)) (lf 1810525) (lf 116559171977244)) (node (node (lf 24740957921293) (lf 9371900848231422787630) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 855781789896507442) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 128108541542600) (lf 711647909585862672)) (node (node (lf 12013707411) (lf 1004399485067329574) (lf 12013707411) (lf 12013707411)) (lf 99135754527527676485877768) (lf 2056427) (lf 123151745089560)) (node (node (lf 1368227) (lf 765688906493804556) (lf 1368227) (lf 1368227)) (lf 114912791167120) (lf 3227975) (lf 1144008871808172060))) (node (node (node (lf 11074084997) (lf 139646432870440) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 6494001601647080685604) (lf 131403384971431) (lf 131403384971431)) (lf 2089183) (lf 954857689941966892)) (node (node (lf 113809185431691) (lf 954876376337989684) (lf 113809185431691) (lf 113809185431691)) (lf 34638576148527) (lf 8523735087) (lf 8264925050528321617936)) (node (node (lf 2080579607) (lf 639585917903945736) (lf 2080579607) (lf 2080579607)) (lf 8560262138234951729288) (lf 3293443) (lf 102258474123288)) (node (node (lf 57727112241189) (lf 1071944681774759950) (lf 57727112241189) (lf 57727112241189)) (lf 9003002017000365523092) (lf 3424599) (lf 954865381221548060))) (node (node (node (lf 13355786375) (lf 900814488306368556) (lf 13355786375) (lf 13355786375)) (node (lf 3288670225) (lf 1044925280483246116) (lf 3288670225) (lf 3288670225)) (lf 1876163) (lf 107214866579514)) (node (node (lf 44533509398543) (lf 7822347331036307374138) (lf 44533509398543) (lf 44533509398543)) (lf 105015911243935) (lf 663601) (lf 954842291477512208)) (node (node (lf 10671579283) (lf 7674611221371986198536) (lf 10671579283) (lf 10671579283)) (lf 100949364644900102929465414) (lf 3522841) (lf 139646433067032)) (node (node (lf 129205167055019) (lf 1098966279941685268) (lf 129205167055019) (lf 129205167055019)) (lf 1777753) (lf 3228021) (lf 954849988058611742))) (node (node (node (lf 900799099506311300) (lf 9371954890327439704108) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299827) (lf 792726996932493354) (lf 64325524299827) (lf 64325524299827)) (lf 1876133) (lf 837748699420622864)) (node (node (lf 88520417976457) (lf 1004392885984198664) (lf 88520417976457) (lf 88520417976457)) (lf 117111478853765) (lf 2089207) (lf 139646432673816)) (node (node (lf 88521357582479) (lf 7674512144379207122956) (lf 88521357582479) (lf 88521357582479)) (lf 44535523155985) (lf 3162411) (lf 3489988636)) (node (node (lf 97318390292621) (lf 1071938082557100052) (lf 97318390292621) (lf 97318390292621)) (lf 614427) (lf 107212048007184) (lf 1008893184392462366)))) (node (node (node (node (lf 1204363) (lf 954857684640038952) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 1071953479075741744) (lf 61026049810447) (lf 61026049810447)) (lf 6241820749) (lf 774706000279396382)) (node (node (lf 774698310208405636) (lf 116553870131252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138001528610987) (lf 1044942872669356092) (lf 138001528610987) (lf 138001528610987)) (lf 1925323) (lf 774698303698042896)) (node (node (lf 46731190542357) (lf 116010288382000) (lf 46731190542357) (lf 46731190542357)) (lf 114912455614601) (lf 2056437) (lf 900814488306286616)) (node (node (lf 88255274378863047984037892) (lf 7231916387398939181068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 679955) (lf 3391821) (lf 954858784151683100))) (node (node (node (lf 13221601413) (lf 102259682132008) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746023) (lf 6494019616045590200356) (lf 131404458746023) (lf 131404458746023)) (lf 123709890961617) (lf 1008913530592428078)) (node (node (lf 113811198828687) (lf 1144037459110920244) (lf 113811198828687) (lf 113811198828687)) (lf 69823216705583) (lf 140203773452495) (lf 1143993478645448720)) (node (node (lf 10671546503) (lf 7674512142180183867400) (lf 10671546503) (lf 10671546503)) (lf 5302214667) (lf 3375377) (lf 116553870114840)) (node (node (lf 26940786647049) (lf 7010555459613533536270) (lf 26940786647049) (lf 26940786647049)) (lf 680007) (lf 3539291) (lf 116553870311452))) (node (node (node (lf 11208417415) (lf 1008900880973873196) (lf 11208417415) (lf 11208417415)) (node (lf 11879686289) (lf 765703200144965670) (lf 11879686289) (lf 11879686289)) (lf 1990891) (lf 116559171977292)) (node (node (lf 44533509398537) (lf 9371954898024021098554) (lf 44533509398537) (lf 44533509398537)) (lf 1450145) (lf 16443662515) (lf 8265096187314162008080)) (node (node (lf 837756402512576650) (lf 7674647250169005228040) (lf 837756402512576650) (lf 837756402512576650)) (lf 131405666967755) (lf 3473693) (lf 1144037459110920216)) (node (node (lf 8633913991695749628042) (lf 738671706776043540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5973286937) (lf 3187075) (lf 774706000816341022))) (node (node (node (lf 2885787659) (lf 1144009971319865390) (lf 2885787659) (lf 2885787659)) (node (lf 33538661720085) (lf 855777391849996330) (lf 33538661720085) (lf 33538661720085)) (lf 6912794663) (lf 79167521783824)) (node (node (lf 114909770817677) (lf 1044957718224109576) (lf 114909770817677) (lf 114909770817677)) (lf 1026937276495052932) (lf 16577896681) (lf 86865042718744)) (node (node (lf 8191210140627843104910) (lf 792721504743063564) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436465169) (lf 3408183) (lf 113254932480028)) (node (node (lf 11879686309) (lf 801730904363253796) (lf 11879686309) (lf 11879686309)) (lf 1810643) (lf 107214866432024) (lf 1008893184392478750)))) (node (node (node (node (lf 1597587) (lf 95661135872040) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 1098976176351641650) (lf 97318524510375) (lf 97318524510375)) (lf 1843421) (lf 107212987531294)) (node (node (lf 94567463469188) (lf 954865381221548084) (lf 94567463469188) (lf 94567463469188)) (node (lf 1126004372998013082) (lf 1071984262045827132) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15772246187) (lf 79169937801232)) (node (node (lf 83418980840616371656237060) (lf 127558314950716) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 128107668906181) (lf 8523735103) (lf 1008900880973791256)) (node (node (lf 30239724216359) (lf 9002803818478277361676) (lf 30239724216359) (lf 30239724216359)) (lf 1728659) (lf 3457359) (lf 102258474123292))) (node (node (node (lf 7231862348606289805445) (lf 123151745384488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 792723698397610020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1013431976714764448) (lf 13086851124)) (node (node (lf 7600842271574581174406) (lf 123151745384502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 69823216672799) (lf 1076488969238724782) (lf 1143993478645465104)) (node (node (lf 1261056275853262868) (lf 6493992579054663139336) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 42336231399437) (lf 3522833) (lf 116553870131224)) (node (node (lf 10920940892388331929636) (lf 1071934784022216718) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1777875) (lf 3440993) (lf 1008922871206674460))) (node (node (node (lf 22541666230281) (lf 9371783753541599313964) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284424723) (lf 7674638259462424887334) (lf 32439284424723) (lf 32439284424723)) (lf 8929278100447367282850) (lf 1008919579315667022)) (node (node (lf 79724190736521) (lf 8265069196502723313736) (lf 79724190736521) (lf 79724190736521)) (lf 1614019) (lf 1675403390463279156) (lf 2684583960)) (node (node (lf 10478164998020038606860) (lf 8560226073697495678984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8781650092566125297862) (lf 3408159) (lf 86864908501020)) (node (node (lf 26941055131661) (lf 6567833605142233874452) (lf 26941055131661) (lf 26941055131661)) (lf 15101272265) (lf 3441023) (lf 8264916051025648255006))) (node (node (node (lf 10403029131) (lf 9371783754641110941742) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578646) (lf 855780690384879664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638257831) (lf 79168461307920)) (node (node (lf 7674638247921714299016) (lf 122604942229516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 13893181639) (lf 2007273) (lf 1144001175226662936)) (node (node (lf 123705863954577) (lf 6493992581253686394892) (lf 123705863954577) (lf 123705863954577)) (lf 5436448785) (lf 3391803) (lf 94561490010140)) (node (node (lf 1433647) (lf 1098968479770247204) (lf 1433647) (lf 1433647)) (lf 2056415) (lf 116561319460888) (lf 8264979101420431556638))))) (node (node (node (node (node (lf 1204357) (lf 7822347315643144585246) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 792727003643379754) (lf 61026184060967) (lf 61026184060967)) (lf 1663131) (lf 107214866432028)) (node (node (lf 1155085) (lf 7822347324439237607470) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 1098975073886765104) (lf 33539064487979) (lf 33539064487979)) (lf 9076870068535266164902) (lf 711647908646338576)) (node (node (lf 82814444134824463330082835) (lf 116009483075620) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1646665) (lf 8523833403) (lf 102258474024984)) (node (node (lf 319523) (lf 6494001588452941152268) (lf 319523) (lf 319523)) (lf 114912858284177) (lf 3178821) (lf 927836086473162780))) (node (node (node (lf 4630814725) (lf 102258474123304) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 130852622024764) (lf 131403519221927) (lf 131403519221927)) (lf 778271) (lf 94568939094056)) (node (node (lf 43433863553039) (lf 116553870311476) (lf 43433863553039) (lf 43433863553039)) (lf 11658617006051033448476) (lf 8523735147) (lf 7822194185559232315408)) (node (node (lf 116558232961156) (lf 7674476113383164837896) (lf 116558232961156) (lf 116558232961156)) (lf 8560262142083443769540) (lf 1040481) (lf 1008901980485435416)) (node (node (lf 126455045701766) (lf 792721504877281294) (lf 126455045701766) (lf 126455045701766)) (lf 9003002018649834406084) (lf 3473749) (lf 116553870131228))) (node (node (node (lf 9597689991) (lf 954857684640104492) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 7010564478907416199204) (lf 3288719377) (lf 3288719377)) (lf 1892581) (lf 113262784528438)) (node (node (lf 44531361898509) (lf 7822320309438543102010) (lf 44531361898509) (lf 44531361898509)) (lf 12819226783) (lf 909361) (lf 7822320286348798918672)) (node (node (lf 2080612379) (lf 747672308961034248) (lf 2080612379) (lf 2080612379)) (lf 12249052440094493458444) (lf 3424537) (lf 1144016568389681176)) (node (node (lf 96218878664843) (lf 87970862825492) (lf 96218878664843) (lf 96218878664843)) (lf 1630359) (lf 3457393) (lf 86864908582942))) (node (node (node (lf 110510650499207) (lf 7822347323339725979692) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089973376418857106) (lf 1071947978161750054) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15638241445) (lf 79167521751056)) (node (node (lf 114908697059465) (lf 1144030862041055308) (lf 114908697059465) (lf 114908697059465)) (lf 97926681115941660810297348) (lf 2007253) (lf 102258473926680)) (node (node (lf 10551960982613777399822) (lf 6493920523659648335884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1712209) (lf 3227941) (lf 1144001175226662940)) (node (node (lf 26941055082509) (lf 7010564470111323176980) (lf 26941055082509) (lf 26941055082509)) (lf 761883) (lf 878288798419763216) (lf 837756396002246686)))) (node (node (node (node (lf 1204359) (lf 94561490010152) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 936842191719497770) (lf 61026049810471) (lf 61026049810471)) (lf 6510321749) (lf 116561319460892)) (node (node (lf 42333143965709) (lf 9371954891426951331886) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124557991190806554) (lf 1098976173398392882) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7449960491) (lf 6862900443329807499280)) (node (node (lf 12013723795) (lf 116009617293350) (lf 12013723795) (lf 12013723795)) (lf 99135754527527676485861384) (lf 2056379) (lf 139646432772120)) (node (node (lf 1400995) (lf 7674611223571009454092) (lf 1400995) (lf 1400995)) (lf 123159329751184) (lf 3424585) (lf 95661001654300))) (node (node (node (lf 13221568645) (lf 102258474139688) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 747687702123823140) (lf 105015105904783) (lf 105015105904783)) (lf 1826975) (lf 954870334929666092)) (node (node (lf 113810124972175) (lf 1144027563506122804) (lf 113810124972175) (lf 113810124972175)) (lf 34638576148511) (lf 7449731119) (lf 9371729694952907980816)) (node (node (lf 3691192343) (lf 6051198663690790535176) (lf 3691192343) (lf 3691192343)) (lf 8560262142083443769480) (lf 3547567) (lf 109955995041816)) (node (node (lf 26940786663433) (lf 747675607495917582) (lf 26940786663433) (lf 26940786663433)) (lf 729159) (lf 3539287) (lf 1008908577555300380))) (node (node (node (lf 10134610055) (lf 94563100704812) (lf 10134610055) (lf 10134610055)) (node (lf 11215841098488869093392) (lf 1071946878650122276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1925351) (lf 927848738104918074)) (node (node (lf 26939175837705) (lf 9371873833230728282170) (lf 26939175837705) (lf 26939175837705)) (lf 1144019321196232862) (lf 1657385142991847472) (lf 1008885487811264528)) (node (node (lf 12550660251) (lf 792708305234821128) (lf 12550660251) (lf 12550660251)) (lf 100948774286038799349235726) (lf 3375389) (lf 954876376337989656)) (node (node (lf 8633913991695816810658) (lf 6125057704176870785044) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 6510288981) (lf 3277173) (lf 1008893184392364062))) (node (node (node (lf 109960357789828) (lf 95661135921198) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 7010555475006696325162) (lf 29140480991253) (lf 29140480991253)) (lf 16443547813) (lf 954842291477086224)) (node (node (lf 97316510998665) (lf 1004399483054063624) (lf 97316510998665) (lf 97316510998665)) (lf 1026937276696404162) (lf 2023655) (lf 86864103194648)) (node (node (lf 105014031999119) (lf 738678309214519308) (lf 105014031999119) (lf 105014031999119)) (lf 5436465225) (lf 3309867) (lf 3624206364)) (node (node (lf 11879686315) (lf 1098959680723976212) (lf 11879686315) (lf 11879686315)) (lf 1007643) (lf 1144021517400522768) (lf 1144001175226843166)))) (node (node (node (node (lf 1335435) (lf 1008900880973791272) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 97867272781874) (lf 34637770711055) (lf 34637770711055)) (lf 6241820701) (lf 774706001822973982)) (node (node (lf 79174300680324) (lf 123151745204276) (lf 79174300680324) (lf 79174300680324)) (node (lf 855786745484361882) (lf 1071964470836232252) (lf 855786745484361882) (lf 855786745484361882)) (lf 1925291) (lf 79168327188496)) (node (node (lf 46732801155093) (lf 122607358148656) (lf 46732801155093) (lf 46732801155093)) (lf 128106595147913) (lf 2007261) (lf 94563100622872)) (node (node (lf 125355869642914) (lf 7674638245168773726220) (lf 125355869642914) (lf 125355869642914)) (lf 1745107) (lf 3457357) (lf 1008901980485435420))) (node (node (node (lf 11074183301) (lf 1008908577555300392) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 765702100633337892) (lf 131403384938639) (lf 131403384938639)) (lf 123709890896033) (lf 1144009973803499566)) (node (node (lf 6420178585566483398790) (lf 1008908577555300406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 69823216705567) (lf 131407143362735) (lf 837748699420868624)) (node (node (lf 86871553228934) (lf 792721504474628104) (lf 86871553228934) (lf 86871553228934)) (lf 99740291179273090748661770) (lf 3408145) (lf 123151745187864)) (node (node (lf 57727649128485) (lf 855761998687207438) (lf 57727649128485) (lf 57727649128485)) (lf 974919) (lf 3318163) (lf 139646433067036))) (node (node (node (lf 13356032135) (lf 1144008871808253996) (lf 13356032135) (lf 13356032135)) (node (lf 97318457409680) (lf 6567833615037838524454) (lf 97318457409680) (lf 97318457409680)) (lf 1925315) (lf 116561319460940)) (node (node (lf 10035389090457605750796) (lf 927851479636213832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12752126112) (lf 16577880243) (lf 9371900831738748370960)) (node (node (lf 33537050976269) (lf 936823494652952584) (lf 33537050976269) (lf 33537050976269)) (lf 114912858267791) (lf 3490077) (lf 86864103194652)) (node (node (lf 1417261) (lf 9002749779680795328532) (lf 1417261) (lf 1417261)) (lf 15101272277) (lf 3416479) (lf 774706000950558750))) (node (node (node (lf 5033271307) (lf 1008901980485500974) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299813) (lf 936842186350624810) (lf 64325524299813) (lf 64325524299813)) (lf 16040927463) (lf 774698303697944592)) (node (node (lf 114910844559501) (lf 1004392886252634124) (lf 114910844559501) (lf 114910844559501)) (lf 1630279) (lf 2023669) (lf 837756396002066456)) (node (node (lf 8191210140627843072142) (lf 87970325954572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5436448841) (lf 3424567) (lf 116553870016540)) (node (node (lf 11879686285) (lf 90170691387428) (lf 11879686285) (lf 11879686285)) (lf 1810635) (lf 13086851096) (lf 1144001175226859550)))) (node (node (node (node (lf 7158066364012550996100) (lf 837765192095219752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 104464342564924) (lf 105015240155307) (lf 105015240155307)) (lf 1810645) (lf 927848736225869854)) (node (node (lf 94567664820356) (lf 1008908577555300404) (lf 94567664820356) (lf 94567664820356)) (node (lf 1126002723126591642) (lf 1099009158747635772) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925293) (lf 954842291477217296)) (node (node (lf 10000416900) (lf 720652915320127496) (lf 10000416900) (lf 10000416900)) (lf 128106595131529) (lf 115457101795695841518534718) (lf 1144008871808172056)) (node (node (lf 88859811084653856798556166) (lf 936825693676208140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1744981) (lf 3539279) (lf 5100699676))) (node (node (node (lf 1006706695) (lf 954876376337989672) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 7674638258362913259556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1013431976714698912) (lf 113262784528436)) (node (node (lf 7600842271574514024582) (lf 139646433067062) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 69823216607263) (lf 1144045712696787118) (lf 7822257235954015617040)) (node (node (lf 10330573011789929414664) (lf 738665109706276872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 44535388872717) (lf 3391763) (lf 123151745204248)) (node (node (lf 1400875) (lf 738678309751390228) (lf 1400875) (lf 1400875)) (lf 1777863) (lf 3473761) (lf 1144030862041055260))) (node (node (node (lf 40133852274697) (lf 7822320301741961707564) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878470707) (lf 8560081975002093977638) (lf 63225878470707) (lf 63225878470707)) (lf 7852564549) (lf 1144027568137027662)) (node (node (lf 88520417992845) (lf 9371900862525073948744) (lf 88520417992845) (lf 88520417992845)) (lf 1630403) (lf 13724904574675183108148) (lf 94560953008152)) (node (node (lf 85837127663780156267462668) (lf 8781587002582412951560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8191291231262545068174) (lf 3440927) (lf 86865042718748)) (node (node (lf 33538124898341) (lf 792714902304587796) (lf 33538124898341) (lf 33538124898341)) (lf 1843417) (lf 3506559) (lf 9371720695450234617886))) (node (node (node (lf 11476770955) (lf 7822320302841473335342) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503480342) (lf 882802288551755824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16577847527) (lf 837748699420655632)) (node (node (lf 7674638256168252850316) (lf 14161281084) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15503794375) (lf 2007257) (lf 94560953106456)) (node (node (lf 15100813471) (lf 738667308729532428) (lf 15100813471) (lf 15100813471)) (lf 6510223433) (lf 3506491) (lf 94561624227868)) (node (node (lf 26941189349415) (lf 792724804620124198) (lf 26941189349415) (lf 26941189349415)) (lf 1728715) (lf 123158389325848) (lf 9371783745845017919518))))))
set_option maxRecDepth 524288 in
private def p15581 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4c21081410b9a065257bc12d15ed2cb6014806a965710ac17e83ca965315f42ae4317862e0f2a593c12f0d292c9657481389647109c0968164832f062c0cb4315862a01c2590c50d0a1611722c7c5d30b1d161622e858309d6140a2acc5850ab12c7e2eb8595068d2c762728ade9637141c15882989633090c58bc19d13fd0c3e171830e87470e4c1d143a7811e0572175c3a705d6128a58ac4171627045434a4b1189222042587c5990a692bce20c8af289bf139c26f47c38f8604f44348b0d82220eae1ed83aa8a5b04640ad4001800216dc2964b0b825a04f2584c05d0281213e352808f109d2a9e21382bd154d2c1e21382b9154d14f62c2853c8b33176c2cc45d9805202520a1c18f0bb104e60a183b302712bfe15d8afe960b0fbc1f2815a87570e5c1d54b03811e0db406b45c78b92171a1d5c4e707552c061e887c295ff067413f4afd822a056a57dcae702792be609d8ac58832023c2a3c547158a056257ac1490542044c0ad4af3811e0562554c417022a04b434a481987f20fec14d481786b202ea145c27d0516204e2ba857d8bae15f22b9c5db0ae516ae2ed85ab0775204627884f308b9096612c827c8b3b17242ce480f80be05023e1c115027915a6214856887870b2c21785130786148a14cc25b05311da602f813a832f119c0cb43c9885e1da21e1c3c307921da61618aa88757107c1d545658b0a1592204c4090a31158e2b187688c4f157c13e85778ba615da2e6c5bd0b13174c2a345639022203c2b188190b12189c5798817085217340bf841d05a61f0c28c82bd0a1e142c409826304b60a845464af38ac6149c40c495b89de13ac22e48158a1e146237fc12f055e2bda2b1c8f31026204440786ff09da1da45798af512b61f0c21382af0a9a24d41f285628b4710840a584330b72176c09682b30b45156e40a855a95ef0f4c210814b06020592018c031023e005404e45118736144426c4af591e6204c150880e95e7203c08986fe95e308545424aef872e0eaa576c397074d2bae248854095d3056c573c5510a8915360a3812d0a9a0592180cab1027901ce18083ca80e301c4001807295cb107428c4ae388ee2b86231848c8b13162440c84ed085a1394284852115bf124425145638296109c1558811154e096c2b182990b8215fa56cc4ed126b10b449a496189da256e21682cb126b142429148158bb616e22d1c55b02c916263b489350dfe168c409814909b6139c40a880f072604641e883a50542162249ac41712c11a561e883931269168e2d187688bb3125c0e845a38b46149c4ad45a58bb617622d1cad90f86051c2738815082e0e4c21284db101e0464293881703021a5437f83d1025a0e942d185a50bae174c2ae85450aa6058c0a08add8186056256ccad902fe149c40b4ad98c4e143c2708ad385862b2e0a7842f15520a6c099826492c3139c40a495b902e254621485cc92930bf41974935874a04f4493c5a30bae1512479c51309da10b4162852291e3168c2eb855c8b9b0f7c2b445898b4a174c2a9815a8b071384272845c8b0317042b145518bae15422b4c41d087915360ad85318ab6176c2a7419587a610ca013c0270329019603285690baa14c2242c49b0975015e0c6848500ad05be277816e8a9717042a5454188c6128a173c49705cd123e041840a843f087c24b81ce813f11a428c409b8136001404f41c3891e085403c81c28a5702dc02783ca8a53142428c42218102088226fc41f0a3113460c88580844308840e84455889611542514341835a2522174c46308b90b9e03f81f303a50aa6188848c80af015c0d3416f890a0f2a08ec15302a2007a08dc50f053d041622a84ba820714a4000407582de02da010c1c112a2062c01081d708da0664019892703d2255a010c95700ea25844af80210066249c01d895b006e24d40ab8ad911e623c415483a108be0b642c1852b0a8216242e6811b023a0b9c17484df020604141ea8341067a13441f885b5028214be297854c92bf062c236819a85eb0b7417a45cf88ee12322e2c5c50b9d255602881a4929b06840d1800d089e075203ac07503e211bc0c5819680eb11bc0c58197129a11bc0c5895700ea0a04143895515a6001c0cd407583f2249c4ab894d031211bc56c818b0336000c01b893500ea25340e08951031607f45658203034a120c4af4adb831611b40f8819695b3062c236819b000e00dc4ab893504f209ac4b089550b031354132456d831600ec238819a854f124c24a840a838307d4568407582ae01d40f182a7038215b42c04ad785ba00ec23882f08adb17542b64ad5892e128a569c4d504cd2b460c5846d032d159e2e88566959f127404281d288e714d405ec5db0ab502ee05d800d0179067e0208473033d2b36040849703a92b2e4a4895103fe25324a1c1b10352250a55cc42907be10f218ec42b15710c4618e831107950cc624d84bc86570cc41df832a9593175c2d14ac78b4a2b162e985529587104c0ac8433158315442eb85ba957f11dc25d4abd8a1e2aee0e2829c95730bf41b14ab785fa10a41c2835e956b144c29244c18936075225fc4c1089e12fa559c1411563156c2ed8542955f158c2e085de85330524150828a852f0a642048296955b04cc0a681789557127c250845c9553053c0b9413f825e045c09f4aa782620592552c10d04c9) (q (ReplayFast.packedGroup 6 0x1e0c1934089822604f203bc05d02710116094800702450006187804500021c6c429841d02fe1f6c09681810d4e022442f83d500be01dc4358ab316bd01de20e817f0fb618b4317807710b205045588b4c8113051c1ee843910c20e1420c808f16c6219a03bc509058a149440a4001808a00041874043825a051c1e88115082e175c1d285a10b5202f42ac8add02c5000620b817f0302107400087130cd21bc40988b110e3e2d7c2ae859500861c541c08717011e0b8c1a44043828e0f7421c8717070a023c5b187188003107420b817f0302045412f80430fae1a240978695082e045417d87d90c2e18541e8800080870f4408a841d082e051c09680430d4a0974426805f109e151c09d4043825a051c21283d1022a105c1c984e9057a2a9c2ae855f0b0215942a88ac90b1214fc2ef8159074a0e8c09d82db09b60c2402185190a0a0fc428f8077067a022212fc17f04be2c443ef425f87a2045420e8417030204b419b847510ae0974284884d00be097c2eb4475825a045420b85d10d2a150c26d80bd102a2d34294885c866f045420b86ab0d2a142412f42fb825e205426d869484bb04b40a383dd0872213c1c2815904ba214212fc4db0a31097605285a68117059447883a4808b01144348527162221aa044c4ab0952129c17d8336808b0c3c5b487c302f625842e1871d022a1aa2000c2b10a0e05242748425025e045420b8393027a150c2a285730b4a16ac2a88ac904fa09fc28f81590746097412f804508ea129c045808908be0002354c855025e2584436817b0d520b4c16a813d1092158c2a1824d0af62c6c42d850f029e2df414d844b154a218c04d808f12cd170e29386ab0e3e215c1c1812f0b851f0e0c180c110ca1c743ee885516d6051c5bd855f0b121f0a432cb110a4e1c7c0608417022a2dac169813d15b216242de843306f221925bec50f029e0b0c56a829c96f72d34553885b11e621b25bbc24701b1170e2e186de96eb126c11681d0929b04f42e686de8f0b15cc2a14783805e0bd23c0c2e108151dfe15f8b768dbf103c219430f96ea1b7c18787888cef136c40a430f82fe1d640c0867716221e343bf841d129a0d9c1e884e9057a2dec3c08b450a0e157c2c0858f0bbe147c26184ab0f0e0e143c1878500be0c3a5bdc3d1102a1df426d893496f30ae45bbc0a302d12dd63c585270f1a2c461698ad8926b04b408b813d0d2a150c1f380bd154d14962348935162214925b9c49108b92dc61648522969702945a5835096df0fb41a34b6d814a058a5a2c14b16890d36255834c96d704bc09686a502f61f5a5b4cb690e360f4c4344b6987a20f3c38e4b6780ba2cba5b2c4b509661172178c46b05e12d8e1be8333014a2d860b18b1f0ab92d7e0a38aa696bb051c0b24b4f969e058a184c393084e04c4553855d0612157a5adc2fd06b92d660a3815a96af02940b3455b8ab610ca5aac50916a713b4290447188e20bd25a8c3a5159216ec2194b4f87720d3a5a6c2af02962cf25a5c3ed02c52d2617e838e968f15440ac4b45856e2c8a2cdc12d014a04ec2c4859a8baf175c1d2459787ba10f22aac3470b2e15525a1c00f023d2d062ce856080e7013c0394b3f822e1a5259ac41d129905e60a781788b67005408f459b8abe166c2d94aff85fa0d7a561cb210a3105060978140929b0f7c21c4943825a051c0b145a78a62058a1a1c2e307460d0c2cb85a68bb704cc00f4309959214fc18483a288830f7c22044458a121492000c0010889175e493813a8bab1424290434d86660d322e9c413167517460978b008b93105c59d85c38b7a17062c48b008b6f01341e545b588d211ac28183c5064d16ce2118b3485d70e5c175454d884e15322d8c4211585168e2748afe88c30f4c2d1413f87a204fa013c461004d16be0c7894c843f063c10f45ad835e250a0cfc1b3033d059e213816685cb0b64172434f88460d3a1d2c393074905ae213816a82c7109c0b14169884e05a228fc4250a3d0d4e2118352869b108c1a6435188460d422abc5c10aad0bee2e882fa8b2f17242cb453b8b9214ea29fc5d30a7d15ae2e9856a8b1b175c2c641078bae041a2cac5d70b2916462ed85908af7176c2bd45338b6e14ca081c5d5020511162e1844487e316d41f845918b620fc22c6c5b307e10eee2d783ba8a7f16b41dd43378b220cda17dc58d05f5041e29f8106967b04c40b2c42702c92cee1e98433884210ca59cc4d50387043c13241898312070a110c18f044125560c68954959b063c5664ab5885a2ad2260c18f0981066e0c5819a85df0b7417742f385ba0bca26cc39b09b106660c58198834f06340d3443f885210fa21ec429087910ee214843a887310a421c41a5831a06920d1c18d034506860c681a0875b0e5c1d643a9872e0ea219dc2e106750bc616e82f086bf10ac1af4441885211020eac18f03a9073e0c781ce83a7063c0e941d1831e07421b0c42b06c10d76215835c86c710ac1b1436588560d92290c42d0a4114962168524928300844a042678322099a132c19104c909860c8826084c706441314aa583222a920bbc42f02ed05c6217817082e710bc0b94175885e05d2291c42d0a451446278851085cf063c1734acf831e2b3a556c42f155905e62178178966f0bfc1e54b3582c60fb41a74b3385fa0e1c1974b31801e0492597c12f032b) (ReplayFast.packedGroup 6 0x19161648ad885d70f641754643895e170a320c003000a02da31ec3dd070a25221a7c333014a058c5a0834e8c770b7c1cc83ca8c7326741d0896688cb29fc54383a113bd0cbe197832908ca0bd2318c37d06f20dac369460d872610542c6443d8c1a183c00f417782ea05dc1fd843c88770e1c57f43c1871210ec1df83c106be101c0b843a788320e9a044c12f011116d623185b486df0dc41b74625805601aa30cc13116f10e562098b58820f0e54083418589062132013c185004d087e0f7821e85cf0f5c173461196222542302c05f16ed16b625d836484cf1c5c13385ad146606d44a545ff90c62182149c2930815022e20b808a881b0adc5ab42678e2e254c52081ab14bd049e133852708ba17fc00582e10732007400c8611085a2b642848265058a0b2c164815503aa102c206841f024e186430386030c1218141bc84610be1186620f840d00262b6416481a505960b1415585090c3213b45a986250d55186631d86190c72190431e8149167a0f3c1bc855a8c4b107c005801d0032004c31286490ca21954318825b06f2286c5048a0106b208344d4462582322714312826d138d189628b89cc8c23149c16e800b003a191430989450826198c09381190c2217bc312884f099a13144e189cb04a612ea312c645003a271c13682651389184632281190c4917fe22e82dd1622191430989450cc604642ff86110c4a17ba31ac2a10292056a312c3ed0cb118460bd86250c0204b42e445ff86f2196219cc5d315822bd2045c119028e022a133c45d0c6a190c005801d002617fc308865304ce192c12d86230cc2049408b82d5033618ac0d383388c470b744a2461188ba0b744798665128a190c2ff8661022e0f4400e864b04ca04bc09e8543017a192c30888f116be136c31188150586206231ac45d0c8618d422e898f003a099c32982d10016066c325899715b219924cbc25b05ba002c00e82b1151a291c4a28275024a279a4c7c2dd128a143c3308ad30c46192c4798665057a17fc2ac86108c6b1174005801d00260994321819b0c56069c325898f0c6a06741228a57145a09a452c498f8bfe190c16e800b003a25143308125022e0ce412d865305820b5a19cc9dd13a606a44ed40ad815a0ce41af434388320f5408a834285cf106c1d4425f80fe097c16082e68133000c0068098931b00d423582f4922f1b0c15786bc921310ac214838e91fb000c00280be91df01fc12f419f8322063c14f4187830e067a476c8ed11dd113e22781d091f311f40d148f7920a23e447e81e511ed241648b890503d2242248bc1e703d6245a485c14b164523d622784a291db23b447a81b5121523b60db88ec9233120c0d348ef920a23bc0dc8918931711f40d349838096069a476c1bb11d9260624181a2922701440d049119212245c0d48910921b012c0d04903921a260448181b7122526060d881a9121524364828919035a24323e4c7c90fa20ae441947c9857e0aec3e4497f955e147a4bdc2b1056e1f224b9c477085610b424884b892c7020426046df879e1b7a4aac48312a9088624b81ef04410c6e18d8ad68cab195c32a801e8d57115c3558b710971235e1bc88d686df0dac1b788da91af0dc41bf88d6928b0f6c20f84e715d924f61d28ac715e524ee23184690a0524ae1bc85c891e3192c2ff86110a4a198238bc717036e06c40dd893a8e2f1c5c0dc81ad12891c5e38b893c912b07ac0d6898690cf219c53c8a4d03b22a0a433c86703b6079451d48679482077c539486590ca29344d081e715052196432899903ca260a432c1eb03d22902431c863149607844cf486383c6077c4c0486194ee263c0f58a3890bf0de409785c890b30ae42ac4853835a06c451e485182aa102a427c3cf16a1213611681a29027023c06d47db89221f0e0eb84a28f0725cc0ef896e8e37088c38cc49b039d1c5e0d98a2c8e2b04bc2edc3d30bb51c4e00a812682bf1064048815e8de30d441f184328d57114c22b84bc8d531574353c08f08322d1a34acaed0d2a2bba352c14f030504365778aed021a1a5601c811e8d130fe41fd829c8cd3143c205462f86fa023c4cb462d840a28120ccc0330331185e22582628c2b05ec16182d68bbf053c0ba43218bbe0c84137826b13ed177e4e28a1704ea27d20a6c14d026605ca2d8c2c302e90fb61e7841706f6023c21985b10b760fb458f45db8226104c57d8af48baf0d641c745d18052025a2e1c33306a116ae26a8b4c8b53054413245a7825e04b43f2459b826a176a1a1c3770685156608a83d1028e0c0221fc389087d151e1e483c10ad114fe097812d0ebd149620b812f1625148e0a38b2289ab16042bc4321938e09a44df430182620c0459e42f985f20c82254c3f90a4510f61e0843c83bb077426a84a914da07ac4c544d583b2079c0f2898c8953077c0f0899083bb077451e897d03c628d20eec1dd12f607a451b41dd83ba076c4bf44a7821204da23ac00316610fc6096830116450d0e19983428643017c2cd430986420c4c1e542fb88f611e41e542db881e0e920fcc30905b609b417d419988da07e40cc433d885e10b4167430994520c2450e433791660af444a430f89aa2a92184c26913f90bee13b89f485b7285c13889f684bf07cc0a1425d85822aea0a0c12f0273096c15884e91636204c13e412992c624ac06789a68247))) (q (ReplayFast.packedGroup 6 0x276c2a88ac910d6000456882db0f1a01141ca8277137d05a609c84dd02d10b1615e84e9025e141c12d830082d30b140b481110756166c2c34169857a13a409783d308422c2c1f885430b1214bc1f383e907de051c05e85a50b7a0eec0b4851f16760bdc050834b094a0d9c1b18786858b0b143ac45878b0e1df226ec4dd0271177e1e980888b5704bc58444dd8a4e215c38f884b0bbe137442e413990da16ac3ee88490272177e28782c3029e276c14e80010bbe088416b44d5825e168c26a877e8b57215415e871d0b56216c4ed88690ab21e2a2d5c855057a1c7409784e91092096c2d546278346260427985d48b8b04c42d5c5ab04f9155e2c08b4c82ab006400e81550f010c9658d8149054215fc2ab8324875f2b644b082ab0b160eba1bdc37b16cd16fe02e8b248b37044c2cd443f830210fa121c0a50c86189a06cc3d300ba090c1b980a701b214d429d85990b7e1bc22cdc115108d0c060a5830082731c7442a885b10da04bc09c878a89bb04bc26e458b828e0fc2145c3b10515161e08b81130f1113762ed878c89a7044408b83ab10d50c06180828a80930124035445f805e0bc2221c50305cb13ac13241e383c627c40f58a0a83c7078c0f089f685b3075c04d41078b360f2a081c2d908be0b942c3858b0b8a137422184d3020e040a1d1c11507451a7e1d5894500720bc2348c181157118f620b863c8d0304541e8893c80db00a4036866f801a025a332c417022a0562316c17f0ad11706258851e8b630a5c14e815182a213422b7c41d08710476096811c8aa717042a9453386b212fa296c52d05660ad43e8452d8f960afc41c44a989da12a455c448f8ef61dac15d876e8327064c51881b3017d064e0c981b9017d11e60a380a505190ebe16287dc83a72b3c24b848f03a50b163ea83af058a1f642ed812f0fad0b161e982c1058a1f4c3eb87df025e02242a185730b46158a1d7cad90a4e1f7a03ec07d012d0c464ba80c3126d0bce23c82fb06220f6c179434d87a2051c08c83f0823b01741e88ab31215007e00f811d0cc90c9620b852c859b05fc2d84283850623cc36b82890a4e1b52144c28311e61b5c34086b112a205fc348866f028e044c59a86cd0d720d9c15e8b3d07e215841d783d50b3a1b1c1c2834d0da10a1e0bf895085071ae435886bf0cde04bc34085db02821b5430886d684f7053c1668abc84f3044c4b4406383a20b040e9406180c21a7c031805d0d8d0186030874884e709c450f82830512282a138c283050e283202bc057034e01541e5421b8436285431689ac843709c4104821b13fd09c64d38207134909be13789c3137e06a44e0426f84de27dc0ab896e84df09ac0ab8975035225c2135ca110352280a134c26b04de09c413b826913d109ae13d826b14a209cc522426b84d609e4524427b93a6275413689d684e309bc4f2827113dd09be13d827504de2a3a0c4c00d000a01aa055c32500e101e603c8189015614cc2b7480f87aa203a4b3c41106f62cea1c4c599017a051c4b3417d871205f2325ca330c960e4251ac2ff065928ce1f083df072128760078015017128160028a049437103c20884130f69281604089a891db23140d1847d11d928061228a5a88cf119c0cd49fd833a20aa1dcc14b02620abc0b543b387660ee4186430586ba0d8418280b693eb00340d2427f89d209fa2a6c1130a99279e199836d014e0d445878b028217042c08f4605870218121e0c37b0ab618620bec0af078205f41fb83fb06be0f1c0b849df86660db40528419011e051c5b045218576067453445138a261482187c27504ee09a44ec8a61061e295a4edc41f09ce205224ec49d03a1263e08a83f08c87166405e898e802f004400b80b6884f109c2b0436b86d6190a1e0c17d078116d61f085b485b70f3c16d493d882e24f244ac1e5112924d61e88934939b0da456543b7876e147a0b1c0a502c60d424a6c117129926a64af81fa8d3f1a7c02f883a873b0e741cd8264933b0e0c5b3499780c62cba056c38701591e061cc8780931f02945a583b906a5259e19980a5169d257608b8af6817f257452981ab14d501ce03980be82bf0a940af463d822a0e922e1c2af0ab1006e004801b023d0576151815c8b3f1e8c08b87be86d306440c7829682c7167c2b2816281530da405485c2851b04b4559816282cf2ca4146415d883202440ae40d781ae059a206c14b081915560478555074d0cbe17e8387065d01961ee80648677127419d41cd8a1e0a7455e81cd0945189e29a80d882470e1417e83dd024618f2213c0a30a76181206bc47301ad061e2138333014a0db41a78163076a16342ae4065870a10e2020c18700820192180c12d06022cf4135862692a70e1c18e494b86d602a4321494986d602a40b58b410c8500ce019846e82df05bc0d345ad88a60b7c22b82e10b59245e02380b680c31c2c030866e88e300ec23842ef88d60bba01bc037033523c603d80b6918b06840d1805502dd0f8e24b81d28693062c0c781fa868b0d141f1834890c7218c15b82af1189218e46a82bd116d2186421824d0dad213e0f78688909b028c12380d68d6f245c15b82bd0d6d1c5e023806a8d57125c0e7466583920a72237c46f0335101e203835e8cc30b1455a419580b2065232cc2ab15b1192e1968b49065502b617e80ac8c930d841b282fd0721) (q (ReplayFast.packedGroup 6 0x27e2269c7c909a620722d6c7010e0a0aec38745a385a20fb656c882d0a4e2544415434f869e2d7a1d2c115158a2c020e7c11907d9054e0e883a5039e054c205459b8c8a23cc0e74593810202e22c8c44711e916360d9820f0045010627084d88047008c020458787b60f2a03ac04f00e90ca61f083288aff09cc50b457b8de62d34395455b80062d0a2abc1130b7d137626e89468aab06e44fb4547800a16ca297c25500010a66157852f05310ace15980d689bb1374532453183f60774000452f8aae15fa28dc94f03662a0a26ec1b9145d134e41182bd0f890e6627e851885d3063c1cd8399092e0ba224ec1a9120d116e016806a887b039438b4439805a257a21bc47707360e642318b728867111c22484ba884f004c00c80b6852b0a541be83790d910a56362838311b5035e1be80d685270a54149441b8c72265203cc21500f101ee03d8a0486f710441bd43a387a20e8a1f2c3d10c790e9e2d6801c867700b42374085810a0cea1d2c08509390d3e29883a6830f104c0c342e78e7204543d1410382060b3a11bc23712a90a2e14582e7147e06c452942e7835a06a4545428b94d629740db8a308513045c3b641558466258a092c76d033a1e6a090ca031422081c51340438542096c157814b026215342c583e50515009612982d6803b010c00e841b004a186c30e860312a210742138815024206042f9814509b61a042f34043824a055420d88f30c26254420e88150842060430084db008617ba092c41b083a106c092869105ce0e9414485fd025a183c1a78656874b106c1ef843906ce1a4409283a50be2179430484ab024a0ccc096841b02aa058c0a28426874b106c0aa84330d22178c08a83d1082e0e942ae8b5f0bd10e965648677074910ce20b841b07be10e41b38155024a10cc1998389011e0d1a219c5f70cee010a0aac41b0852007401281250c0e051c2fa82e70ca2105c20e869102aa17ac282805b0c99109e21482e1073210743344335857a13a44bf8b5e803b0a1c19a80250ca6053c1618459003a143c212c2650535108e1648444882b05fc2a342cd829e0b321d4c41315f90e4e20f82dd0016007408f83a886a729dc53881e514710cd6218841a85f310642aa4271943e09c450c40a5814a141c1ba8352830f156c5ae412185ba1092012c41b07be009417381210c5a1882090c125004a061c17c833300160b9c00e812108520a042118019072610544a8817f0302180c04b85e7029204541b6808f15e625b42a784370b2214140aa42f987be18b42f94187804a0f7c316861c82c30f7c0c08568804b04940128951083a0b744a2814b02c210a4140818102aa1414284818705f21004144841900b50be6199814b08461054306805b0aba2d142f741878666052c21185fd0bc61804306855d0819016e0968186804b254401281810bd9009659a8367083a0b744a2814b02c210a414081250846002c00e8019002617dc32a812d07260f445b681550c1215742af8505082e010c08a85511592162457a858d07460be409d8335004a016a1a9c5650bc215842ce84ab056e0edc1a94425928a1882210c2dd128a198a200c2dd0016007400c8013128a10f2173c2dd0016007408f82e687d3051c5748b0a824b191c2fc86230cb6049432e860b07be18fc1e880890a8618b405e861f08020fa41a64125803a1164132863f0c46196c00585270cbe23cc327825b0bf2049408b8b11138905d60bd81748837116422d844d08ae114c093440191e6193c5a6864687e3051c3548b5c87d3197c15e8646868710041fe83ca85f70fcc1fa82fa8673104c19c417d883e2bb2081c2d302f9016e02d810282fb05f420f839712a20b1c165842f07b6139c1d5894505ba00e428c846b06862c84277850305e604cc08f43438c6e149c319417d858e0b2c1a1888d05960b1c4a8888f02fa1abc1c18875081e0f3c16582c7058621f443c82ab086616e42dd857b0aa21e641ebc2a10532046458243438a4e254416182c705960d0c43d43cd818a247a1e0c46f0a050d0e43b83cd111d05f61f883e9058e0b2c1e0888f02fa18b444483dd07ae2204446888506861e621e0c3f107d20b0c163841b10ee0f0443d441b82f625421f8c3e902f60b1c4a8872687d30b1c16583e90a4e1ca21f4c3e905860b1c16583f10a4e106a0fcc56d03f1106e097887d0bb621d21f8c2c705960fbe293879887d30b1c165852710f10f9e30b819a879b1c9c1e0c87302821e5a1ddc93f035e28ba0bac14f0a1e0b0c0ba829d044218521dac4270c310d1e2c98346875f04b44ef439582262bcc5738300869f10640a3842506660db41a78b6d02c60ed42ae851b0b190c061ea876882d704b4051830102d5035e0a380a301ad05960a383950a6205921b1c32307210d2e09785a2860311cc30242f7856e1532176c41107810bae20981470ab62c1a06bc247011e035a16dc013003a04dc31d42a794b226cc1068a6c82731404133410b96561232000c00116aa2bac0008b5515a223cc30884ed163a14a4281841f079a1154022826304d21c443be859b075d000609c810b12a21a7c000410b827210a416d841b072e251427383ab05da042c15382ea85b700044a84169828e0f444c74139827205a4293885682d304e40b485270e3d05a609c84dd02d21f7c42583d309a61bfc585885d0a8a) (ReplayFast.packedGroup 6 0x23c20e8419028e04b40368b63110e019443f839510e1028e02180a90582143c20e851908d207340a2816302c20a0c1be80db0f9a017412688130a6e1fac2a880a281b7058c141837d008602a4160850f083a146423481cd028a023c4798419025a2d8c0af806500c2036c139824d102614d429b853d017a15442e58b2315e6147408984cf0912228a139c83b072a20a206dc28310c2036c46f415f86fa20fc02e824d115a204c08986a70a6d028e0898af280db028c239884c80b70ae406b404381520a1c0af80a9083a058c02d80430e861fec4668161025a019414188c707aa017c44e834515f1010e02d815f015210740b180430df21d3c21f828305661c9432287530e6a0a8413d404380b602a420e816308320584141808f0c220cdc03280431002017c02287eb0542044c499806d12d1010e0968b3506ce010c28382b7168a0fc42af85610aca044c2c7853b0bc2228c1ea805f1026132c26383b70619010e45981130086230a02dc0a9083a058c02d87430ff604b44ef833480b7057c054841d02c6016c37c82730ea61a44180828280b7057c0b1841906960a0c14282f90a0e016c13c82a10fd50a161b6808f06661064322834706da16641c482850fc10d2e0b080a884e72b64322873d055609cc3924337900e184447488ad05ef0a8417b42f9875e202a13dc34f0e7909e6199836d05f1057e0a381490ff502a6054815f0c161ef20afc0a902be1d44479860682bf02a40b188f302be05d4141827912ce16f42ed85890bbe186213cc1630152057c0ba8283011e0b0c287814f053a23cc47588c104f2222c12382bb008a22c4089896b03da278213cc0a902c6057c0ba8283011e09ec000809b008a22c4152827882bf02a44798163066e18344798619028e0f4c0af861706f20baa0afc8f30c32176c2b181130bbe0004573815e866f02a40b1880911e623ac4608b5f0abe15dc15e833711160d2c42043378832148c2b18091000107b60f6809a853319241c740a981521ef430480a90f7a1ba40b184110f5a1d8c29387bf0c8a1e5412cc37908c102a619b80a904b2258429388d284b30cdc054874302c61fec1bc85270c0a0f0a054c3370b5602a44b086068153058c37c80a90ea6141c39e82990e6902a637c85fd0bf613b45aa850915b21914252873d05561c945a681310aba157c2b085510aee16740ae80a900021d3c25a84b30b060de4555818709b20ec412c45ab866e16ac4b085db0e2a18622d5c33707a6058c2f985ab0556186c1578ad911850cde3a888d1066e1d440b18419101223045a6855d0aa22bd4458461f86ca18761fb84050a3116ae2f9812d06f2061a206c5ab0f0a0d2a0aec14902b90cde4b088c111d605044584301814a103206dc12d00be0e0406d85350a7202f42c48b5d0602044c19b42438f7212ac121461b85620adc3f9416b8ec61e9c3d9879502960abc0b5460992c2182230cc5271185185e293888c8c2712b43f0460f86ca0072306c5271015182e47986098a4e1efa303c5270ea5181632c88d28c07256c1e5456f8ea623cc3a143dd83ee095a0b1c3dd11ce058c29388e48ac707141608689052e143c28c815115790f761ee88f311910f7645d816311ca1d2c3da8715114d058e20e8163066b1a441414163850e200c3a5812d0c22239c0b188d90f6a229c08983010a8602f45af88ba82c71d2c1438803025a1844473841d07ba01942b787b511c20d9c0a384ab02c60fac19a88ba88e711cc4a1435384ca09a214fc1dd03f6158a0c8c191031609a20edc50f102a0fec14f41d986a6076c0ef81d883b7076c52546019226243407d409d8006003404e45f994f608244d841db86a6076c51f41d994ee076454045f78b7e17c62f881df03ca281a2f8c9f303b627c22dfc9f714160764508435d85be0b841ae801c87db20841f685f080ff01fc2df45f583d627422f9c7f30fd61c543fd45f190821f3c3bc81690e19138e20f850b09c614622f7caa90e6d0afe15f87548bdb051c09685530cc9148e29181470aba15443328159022622c22f5c5eb036206bc49445eb924206ec4c445e99246261c0d989988bcf0054003809c8bcb081452a45e38226010a1a2c11902261d0a171c37705c60d122edc527116516fe014809c8b6721c43c781150e4116b615882bd0fcd0eb620f83ac8aff124455f452d822a1cb2254c0050e25059e0a581671699110e191856e878704b41e98186870b1a8c29386a086d7003c003806a808f011c0c480b8824712fc2198122850b029c1b542758a4e1a8a139c131129109c6416852710550416228810482ef20843e782bf108905ce13882730afe0a14504414d84a209541688275078612a455c84d307920fec0b9813502ee05341fc83df08821a2440c89cd0b261344221844b08a20e1424643c98b66207440f82b110450f0e13a82d104a20f0c1e485ad15b214b22d6c8f309a50f261e1827505a209443e288210792207c479848f8a4e208a1e4c2b707910f0e16882510786208429383c995b2208a1e1c27504a209542df83c9078604ac2d685db05762114351838313b6123c2e488428bb720c429388328b7f09d42d185b38b660ad415688328b6720bc15d88388b470b4456c43ed8f9e0ae4418427585a2287c13a8a2b03ea27e413b83ec84eb0b4450f84e7008a168c4e4827503ea)))) (q (q (ReplayFast.packedGroup 6 0x3ec1178121063d079e483891503ce23ea0e6c27508c6125c0c7838501920e441c78a3309160c4c21582e903760f2c1dd81cd05ad0c2e2318ad484eb118c24b81f30945086622c8126840b034424b81ef0a81065e1028196839b05b40c1419794b22a1410c8a7c81a3073421c8b55039a06640cb8ad10ada07d40d88021018209d406889908043192c0108384832f07342368197006e13f42b683ab008611942638a9707422a7a0ddc4eb024d065e0e681f5032d06c60d881bb14b10b2e13a8a8509862a0a13ac4c709962a720ddc1b10376251a068ca5914da2a144a78a8306161632010c021129e26440688a8084870eb4121423d8062179c1a94213842613142668a8484272a042638a9a841313242628a9c813f0a6410483f7080a027a107ca27098a288a104c4a3092a0a62103c4870b05073610382750a62073411e820f063d073613a8531040e08f418f80d50426082418f837d0596109c4788017039a02621bec247070908f613a823d05a6289c2638a1084eb081c13a825306f90c7e410852716aa208a13ac20704ea0c7c1bec2d104260fea18fc25100020bce16a829483c3130c52689a103c229e213ac3b3040e07dc12b8423042e09ae16a8a22842f085c350837d1079085e1c18274840f081c29881d504d6081c29881d5005206a448882f307b212744874207840e095400082d5042e03bc14ac1e312ed081e14a8210805700ac1034295852a0b5427e8071063e2514212c04504850ed61b684c50bfd09ae076826b13ed0bce0d481d5122224541ec420f81aa037c179420994b229b41078a84835306a452c8853150507560ea820914b1073625081cc8407160c56141b988ce000c4c5416b840605aa0dac1b5147a253c0dc8a82861729fc1858a8281970ed4065894e876f120c4fa8b7483ff111c22481ff0349030e16a80c2836f24e42aa8a24819303240db429388160a4c04184c08197032c54042a7876e2842061c977018626aa06ac0d5054d0f0627a84fb07810f6627c850100920f0618b80708363146c0d881af12b1075610481d51479090e121804287632ce41e5403b80760ec42388ad707b20f02108c2d50421106616a814c8417082c1f8440985a210921d0c3a113d90fee22283f1891e20821c0c477097e12ec219849915fe173a14ac2d5042f280c49c81ab13ed041e083852a841b0e0414a420b84160832108c9f7140606b4512420b842226bc10589b08423085c1088a54841b26dc531820d14e90f5654e8a79042a26ea0d9c1b309b90cde0d081a3001a113a0d9c337035a06cc49f4337949a25640d58a6486630e5c2c342f3866e280a109c2f30426299c1058a7a85e729d4549820f14c5084e10c821314a9080653e82d3142107560d5894e836f0bcc4c840cb819626ca056c49b066202b40ea406f801a001403740cf8312025a010c0cf004106a60db81a9036229320dbca2f036e2992083c42f020d07fe00681d081ab03544d881ff135d035610085e4819f0354067899e876b0ed44ab80cd12590ede1db89aa879b0c2c53f420788ea01aa102c20714ce08144de43bb810208bc03a4021924a034c01040c981922494062892c819303240678964837706ec0d78a64876f032449c437788fa14041bb42038bf2080c10089bc836b06d449f81bb149906d60db81b512b108261dd81b50352251a103c207041226ba1dac0d5019226e20a9c49103de088c355850f02a50ece07b81f701350ec618c8ad6875f0e0c1bc837f0d890dde27c805686df0dbc46e837711c50e8e1bb86ce872b1e6425787ba8713218c3fe42e385c61cba1b6ca4f1346078453d434f84aa18521a5c1c50b250d1e163817f05ad0cde513820f14150c461438abc85e7253c06189b2808313ac0204193888e0bca02cc059032504a6094831101920f3213fc57304fd0cd616f82e10c1d0cce14b85a905390c3650e8aac8603142426f42f9910622f40ce883c85670d7c00e4273873e09ca143c3fb081104ee09d80d10cc90a1608c852c85030464173427b9326266c10c898684f3105c5808927074509ce08c85b28487271c51083a1145107362ea849f102105ae4d98af114d9057e4ff8a13036624da0a2c19d13b1036e2018170815327f444b40a387c2140a036c12d028e045420b855302b50186126862e808702a414380a9083a010c3748763025a058c1a5828300c21eb447987bf01461e54036877f0f661584032859d12961ee2051c0a9083a010c03087ad102a11a447987bf02c60d2c141837d0ec61ba416081cd0eee051402e824d0146019412140a386960a0c12680430dd201843d688f30f7e058c1be8763025a1ecc244880f0a86152405e85c716461474267406186960a0c054841d00861ba43b1812d02c6052c03087bf15b21914155879502d6252403287b880c3010c3b1834b050602a420e86e9025a2d142af80a50b121ee4032806080db058c1be80430dd20ed43d34061901e1eca02fc0030cdd010e02180a9082a017c054841d02c6010c37c82810ade1a44141837d00da1d3c03287490e1609340308489102614d429c853d017a163c2e583b3099e14745ae406d811e10641998389068d017e054804311e6058c0b082830146023c20e841906fa01b440587e10c26091c4f3880700ca1fac400811300be204c29b85510b2a2dbc579406d86fa) (q (ReplayFast.packedGroup 6 0x21604e898a8107002404183350596015e24f84a1031a11f42468aab04060f844ad839b07e6015a041c009004f120c24f84a1031a24642b1800f00260984013403b83c20db201bc0370012095412982d500022b4419b8294806f00dc01d800911f20b2a01bc03b01a6002401b803b066a0b2c03ac497031a11f4174820307e60dda01bc03b0a6208fc23682d3006e03fc07d831b0676090a01dc009007601be1138980807700240c280090a6211b456f89a900062462017c20909862a6a014c44d0431009e4ad85830195008e0c68491090610cc082845c80230efc1e2893a801300242d18010804316cc13981170dc1004601080230012020c00880c309da124423b8aeb15c612f456c82fd07c213f4294861d07ea0d7c595807b00e9004600480210046020c01380c311e6124423b8aeb15c612f41f080ad0a62024c180832f01ba0042013c0c311e6124423b80290979008601180090106009c01084ed085a12441c78a330bae12d44b0850312760b6c0e6802f0b050086004802711e613b4011842d0106124403784bd0716111c240802107c2142456c851709ce2c440e6803b010a038c0aa829e810b0254078829f010a23fc1494095865a263407d403b87c200ec19d8a3480df009c0418359070e020c00484b511e6008c01481a900de112c25084690e320354298823d103501be0048b11004606a40178083092202541ed84ff05de1092014c4b5092211b40144027801223cc01180830922118c23b84bd06b2009c570832306322b644b08945055600a40ea8b11054e199c141869b0d421a5c4ae8686805f063c06a86288053062c0cd8007001609845b285830a21009e0418491004611dc25e838715c5008e3228008804313b40514009804611b40cb8083005e00240118027033206c42b68021018614cc075823905ad009e248857f08ee2b8c25c80b101660d6c1ac845b0ada0ca2011c009005e020c01180270a6208cc29980c2804f009c07180c2804f175c0614023892215fc23b823909720b5c05880b5030500260178009019a008c0cc895f15b600b406a80fb018a0fc2011c0cd0052002401780830046009c29880c301f20b5c1558231097e10cc1aa843b15be117c037894509820d3c1f6852714361c3c3e8882d0a9a1dea013c029001200bc07880c2804700a400480c1005e020c011846b094210cc00081fd004e033c43240278002030c07a8120804703340148009005e03a407d817b00460b4c2698a7d09962a42011c0cd00520344017800901d203f4298834903ae0304041849103fa158c0e3802306aa10ec25b809507b613fc17780450086119412784cb0ae2159c0134023805200bc00480fd01f605ec0608083092212e4042838b018e120418383e1065a145428b84e700460bd42658007123a246c42840e98052002401780c301ea28942658a1081a32b7c04140cf8996008c1e6894e8187030c26684c915050336014802f035211b40e640cb9642136455540c7803a0e2c4ad80a281872a042658a98809b235c1b740298012020c248847715c612e4008c43b07ee10141cc4009805e00440cc8009070a10e40644009802211b4004802f03990046004802f010612440d48385006a004402684a1071e28cc215835500520d242988189012a12dc23f84c10a06143c28b83f1048e245450886a5081502560dd850309c2049a014c009005e06a41c280350052033a026c49108aa026c298804d03120742026c23105ae06241f1850f0d4a0a6c1b58264802300bc0048385006a030c04a81f301aa0fc401783850186020c0048035012a07cc250802900920334248823b05a601ac0688011009a2634480895b066100d606480cb0c96263401a83ab0a8e025a004c02f010612442bf897308ee2b8c25c83e105fa002406381d509f2062c56d8467086e08ec001800716560b1c09b40c781061244017897308ee12e457182fd08c600242bf8adf070a032415381f3018b0b4c11d400988c60d8c066835f07ee0ffc20282030a32002402483c0805f031c110802f01d203840e08255052a0002017c0830922031c11484bb097e0c0c29980c504ae070401781b3083100be038871707c200bc19340c781061244063825504a6164425d40c7818a070410880c703de0b44128820a818f031c04181c10002095c11182f2818f03140e08211042e031c04181f715be11ac325826a818f06240fb85d8818b020c231857f04a22b7a013ca4d004e2a52061c0c3018a031a0e6c1a90362065e016819a82430b5c12f85be812b00a40c4809481a301c459683e1009a0c9a011c1b114b226445418023129d033616f82e10565030e06189648107020c0688497031e11140668081045e050c566851309e213cc2508126819b020c06680d1066a125c0c785d51022034e23182ca818f26cc0638a80819b020c0688661043e1112041c0d301060b2a061c991019a267a041c0c301a207bc12981430d560054041850f08aa1022061c0d115b6034411081ef01a6125c09082d5018601c4251809f0b69030e0d98385018624e2090c1ed01a1039e003826081a7034456d8121040a065c10983230716039c570847b09fa187a062c0d3018a26e20cbc121032e03440f783630425065e18580d0824308140ea80d104ea084c0e6812101d60b4c1208197063d04860ea80d105ae) (ReplayFast.packedGroup 6 0xc02f819b02520c8404d86b2818701d4169895113b6011447983a7018612fc0828433016e03140c5856d0336001c016857f155609943258481080e046a062c1fb00be15fc5968266816f0724148848508ee07c413383210ba209bc05b86e281870114021821b0042272c26389c280eb23cc1d3850f06d2276c16b81830852107459a83df102a139427e84e109ee127c2c2833303e201d413380c3024601c203ac00f00ea2312061c267062a121a05bc67b0eba1e6c3c784d50f45016e37787010e0a016c38440b58dba1b9436d80a30dc102ce33381690d0d02be03d80b680eb100c14d406b80ea19f2024c30f1459003e0d181a108a2003c13240198032099c48180490b6e01aa03ac679048a01d200cc90d11d90036026828a800b00640068005002a007a056c72701470ae40ce8a00813f091c3174099838a09740a882968117109c1d3401f86d2007a044c3a701d6027a01bc043006e02640e78119011623cc06080270862060c02289c7054a00042b180890146149c061874c8147009c2938804813302bc04588f3006e030402180270862060c05682c10ac6011404c89c90146000415e808d0bda1ce204cc8f3006e03040218115013102b60458037015e23cc02180a30a4e1ce443a82b9015902be04588f3015d02c637e86f7064a1bd2056c147079e04b459180ad078502be01380ae815b04542ae855f0aa2162409d4037806e022c0218431015a002405882a50002158c47985270112030c33840b191e6026a056c027006e022c47980ac806f010c058808b016610c400482a5000223cc1e785630a4e02d401b80c382620d3415c85ed0b9209e419f8884806f1ca401b82ea816b1d0445f812d125502ce47980270a4e20143fb885f0df902c6218808b001223cc05180270162010c02285270e720b9c42c887504a6158c00085ed15a207a42fa40b191e602be29387ee815b149c34940a78d161a4c0a0868c811702bc056804301622b6416482ab028e0f3c0598119069a1cec3918131167a0bac0b2808b0abe1c1c26684c904ee15ac05340b39122156439640b1815e010c01387f1004e1bdc09785c906f21fe2057c0ad00862b6415583cf015e02c45a681310aba061c2a8857d06f20f5c2ac873081630b24209843100120a84437872b08c20de444940af804e10c4057800905421bcc097892b0fd102be013843101261f92056c0ad004e149c3ff80430e8e04b42f682790b920cfc46540ad808602bc29383cf08260a0405682a10c6a153c05e8b4d07d21d02056c527050202bc1e78739015a22aa057c527004e1fbc01386fd0e2a1fda056c3790ba6173458540a7833a06f204fc45308ae12ec1ae408586e6029c25886df0b7216642d2835107d6021203ec9130b5e05c403e81fa812b10bc48980db1189020e2778b36804f258404a80270106053c161850f053a02b44ed843100120a9400081130826010c0228089025e2cfc2e4827703de07c426689d08113149c35e81cf117d020e04a80ad07a6009c209809f0162020c04485890b7a02ba041c4130a4e020a058c4130aa216ec057c3831675027e04f87150a4e1af2056c027012a026c05184130a4e267441640a38a4e226204fc5270d85026e29386b4812b025401389610133149c338873913b6010c0e7874c812b258404c80950862024a04cc5270e8d02564b085270e71009e4b08025012a05d4293802707a6104c04c80890e2a16242de8b3b06f2232a04cc8b906720de445f40278a4e104c4508899025e009c0578099114a0e1c1f08953070222ac599837903290266209837f132e20b2013c52710ea05ec25f88af095e0dc42e985bb0aa2009c2978a15048a20b204ac1750862149c3a3873901270a84004408589d20aec2e0408391322bd445c40278546009a03ac19d0576296a037c245162d0096163817b004900861cf802080af03041064051845a0eda020c50b0081012e2f585e880770f8c0ee403786f21d3201ac913034204d40bc402f89621482013c149082605740ad8b0d004d00a61578166804f058c0a483a8804704441d5859e80270adc15e87a4801300240118013044a244a011c009002608dc028898b0595004e004802300262432011c0130046009c1ee80090046004c01388f9018624243258a33131a0e5c46240278026008c00488f9004e030c12b81f505aa06dc0a640278012008c00988f9031a009c12b84a1093e192c519838f05ba10ac2c284830c920ffc46240278012008c00988f901920e441f0802700022b4447b81e71189009e004818d0942127c32582dd0ada16144ad81b5090617541c24013804e004c12880090046164404c81a68027009c12880010012089c10e8013038200ea013c009004e012c00989190595009e01380130595009e00484830922063401480130046009c0cc81b5010a00d41c24027801208b42418491031a14c4236845d004e1152009c0090026089c1288023013e2b44000821d01360ed2009c0090046262c009802f00ae0262017c98b0026118c03a81b90a61008e0048037004603dc077808311f203cc03788ef033206dc18f802f07a9020e01b80230012089c07b80f3041d008e00480830c4e00dc04188ef033200241d3802302d60c7c47c890d036902165aa8009046a2b62041c083006e002404282cb001200dc041809d1231))) (q (ReplayFast.packedGroup 6 0x9b413b893113ba274401683e6803700cc02f8027006e0e7c1cb83db083e139c4a283ab09c6108428c855b003600e42538aab07fa020c178403391aa22e436187470826267200cc06b00820014023801905a20b54128803280d7010c200839707b6107c27389450756138c034c5190d2a006c01c8aab07fa0bc40848082806701a4019805307a201ac33d879b081a1e3a035c39f008a045c4e440198082011c002806900320b4c0c1842f00d6010c200839707b6107c27389450756138c34a856d0036156c3128039155604cc0b7819304cd01ae1cf804500a601cc08b806b049a278429382b10f51011e3e086850f561bb41bd87b680330014020806905ae00641638035008e01ce29387a0808f011c02183db083e139c4a2810d03f1011e1cf804500ea014c08b89c3005f011c162802e806b1f043d586ed0ece008c37f401985ae001402082cf067a01cc01a804308020e5c1ed841f09ce25141d584e30a321a54235856d003600e4555850d0266256c0c98018806b0e7c022803480eb0f3c1e886ea80e7068c0d08447000601540cd807c80d7149c34140698f62149c3d7405f80120a8445a404f80120a843f6404b80120a843594041800a2b643228b1105a2189c1808951008a010c01a80370096010400489c30542045439b4035806a270c4ff8021024a067408b86e480971b0445b8b1910f5011e126867c807b0adc158875e8067003c15a8790805f0934339401f849a1a1200bca5b0b5e26044898a6f151208544da400f801e0ab415d87b0801f1e4c1588798800b005c479800513b605d42b18161005d001600284db002e09542b1801f02c2003a00fc563002e05d400284f709c213f412a88f3031600cc237802d0006002c0d0801f05a603ec08088fd06ae14cc2438aaa803f143c0f885b0801f276c022804302ea23cc0078037001200f400f804f155214943fa403d8e4e2aa43f1401f807a046400f875500e60914256898113c5007e55483e50fea20342d0819d025e09fa007c0530a7e017c3d087650f8224d43d44005802e0954479800505560b0416182d3102a107420f84a10086003c022802f00d606640f8895f005a076c023800901f6040400f8533009601a40ab815f098e272a035c043001201a401b807307a204542c587ed0fea01ac3f140738e7e1c9c39b806b833a09140244069808a014c29f806700bf017c29383790f6d019e3d087970f52045c030c2450289014e37585270dd9003e12a8601001e07cc0ed40058622014c40a841f002e06040bd88f3000a00be01783ed001b149c3bd400580a6205440c8017001e23cc04484a1093e0da44ad868903e218740c0817b04aa0024002801f0a06099c1df80f901ca0d7c006401f8a02123422881c305f5001640a8819001e107c02284a1093e0da44ad868903e207cc02183f507e61874287800504aa23cc1f0801f0a0615fc03083670612019c095803700d2045458a806b04ee225c43980a30fd901ae4e8892f035e273a034c6fb015a1cfa033c0b50a7e017c3b2879701461ea202fc05f0dbd018607e8b5b00e5017e1e885bd0b1204f402dc5270045007e1f0801f0a06043c18b401f80d2019c00f4053802e095416b404f857e1bea023c06901f604041c388fc8083091412686ac807b17bc3f64035848a093433c402f808600dc3e7870d02ee05a200bc50f002e0b0455e8099050d005e287801705a200bc0f785b0805f213c40a40178a1e23cc00b803500f600bc0a782c3082a0a740238053017201041ab81f30079011e01a802f05860b5c0b6850f029e0a6c1ce80170586143c0a7829d0396067c20a842f11e612840f98041004e00f43158a330c0501063bd85270ef100be4ed8045006a01ec00b88f30c82022c017809705a626a44a8829103e20fb419080370ed900d600b850f11e600d40a782c3059a05e4556829d05360f1c4ed8b3904ca010c30e810506ca0a640f9803d0cea1dac3b7877b0ef202143ba403d804e2084350809f107900d647983a7002e276c021802f05a625441f68037079e1d5c33a876b0ee60bb43b7402f802e276c02188f309a6143c1b482d7030610a420e8b3507be205426d84e509fa13dc24f8585003a00bc14d8403079604ac01a80b3162a016a01ac7570dba1dbc3bd89350ed900be1ce83b0803b0bfc181838c802f143c0178913002e10bc0a782c3053a0a6c4ed839d05ae01140b68035003a001c132844b08a2135c0f881f304ce0aa401e401d805e005c161850f029e0a6c16b816d006a0e740cf829d00f6244c00e84a103e2099c27e850109f2205417d810a803b0e742178913003a0c341a5826500a6112c26b819b0272041a01ac39d00e210f402383e11656001c1724017805e01ec48988f30c8202bc04580170176245c029804f012e26a40e589db008a017c0c182d7016e0a44020803511e6022c40a861d060a07c45558a3305f6099a02fc017083a2cd440a8817006b13f427b8206805f143c479805f029e0b0c1668035155a0a7414d89db04ca13440218045020a1874324829903e601ac0138009005e01d4030888280eb091413d808f02ae0be44ec402f8da61ab436c802f0d7501ae03580750dd61e5c3d487c107a2103203ac5270f321bb43dd839501b101ae035868480bf23cc03a82d313b6254402280c3034624340d0800f088e) (q (ReplayFast.packedGroup 6 0xb542208027033200d41328023052e0eac4c6832b009a003c1e4804880330ecc00082d901c2010412982d115b2005c1b088ef05aa11040cc8035005a13f42808493050e006414e826104d2011a024caa309862a82023c04702e6227c1b8889a802f10cc3ed400b86ce005c18e800a808f283c51181df13f5010624a861d08d21f0a01fc9a3130a07944cd402b892e00aa01ec89512f900be0178000805700ac000401b944625e40f589fa8007075c00d40018006000201dc1d700fd00e60eb8aea806f075c0a1403583ae179a019c1d7013900c60eb8590805f075c2cd402d83ae1502015c1d700c500a60eb86aa804f075c22a402583ae1c6a011c1d7006100860eb8256803f008400f8087003a000c000802313b60eac2a3803a8047000c00081eb03d2010c02289d102ae0a2436e4021803a021c00180010046219400f81eb03d20774012800300020074043801f03ba125c2cd8267004205840138547008a276c01d4027800600040f581e9075627440218157004d00860018001003e07ac0f4801d010e077424b81890076143c4ed802b13a2055c02180210006000404381dd092e166c013c053022e001a012c0510986290a011c00300020074043846315aa077200fc00300020074043890503ce007c51e802300120584012837714b206ac4a780ab088601c2012c0030002007451e8865036a06b452c85911305008e01181610011008e01180030002007404381dd0076020435581e7037e2414004841d068e06240e980c90a0a1a6434380290d35008e0018001010e00740ee84970a1e0024010cae508d2128a00fc0030002092400180010012058400f808d01221a7200fc0030002092c33a401d80062b4200dc22b03fd006608f8045007205f200bc631002e0dc41ba86ce802f18c4365838311c5004e12f82d6801f016405f8341128100360f187830529002e02b83af07461b22003c0730f45001620e84410b2e0e32001c00302c2000c12a80050016003c009802d0012001c0218045001a017c15088970e6e0ac408a8169009e05ec012801b10e602a400e400d8e8a22dc08a800d02f6009400d806110f500361c4800c8027004c005400f80160c0401b804315b20aac4b080050012003415088970e6e15643f6400d916e1ff42ac87448017002c0018255001a1de43d4800f0eca05ec375806b005a0094022801b00cd003e00287af0f42096c3e082b109d2141c00180c103ae052c098827d0aea15e42bb857d0a9616042ee828f0772147c255806b00f21bac01f813e801b002c006800b001e149c3d5400f8006003c012800b002e149c01a4017800a005a007c00b00060954002800f02f6006408182d68033001400182550016005c007817b005a011400d80190011006e0d0891300aa05c404a84ff050d0066122819d13b2016c00d40178a4e1ec2007c3ef059e003c0ce8245002d002e0018255000a1914313800b0ef21ea43cb8245033a29643d487af0f42096c00c400b8c8a258400580050ee21d5c3b5877308220de423086dc80172b6415586450c4e2c444b0800304aa0014005806b005a0024010801f0f361b944ae875e80431b843ad802115ed007e022840f0036018408b879f04b21d7200ec24513b1006e0ce86e304b6091400cc04914ae039c1f3400b8f4a01bc3c94003805a0064308801f003a002c00d80030086011408a895110662094169817f12f60a844f5401f8016000c382401d8016000c002882e8017007c00c801b0006001401689510086011458882d302fe002c08a83d1003a20b43e382b10b15002e381800b0e1d007e00280030032006c34d801f10721c1c4138113005a2544021817f07a21f2c15e858a803f258456c86450f960aac40f80d7106900760a085e30fa1006e001876f0006006400287710dba1db4035861112a20f443bd817f058a1d5a00cc0030032001c3b7401980060064003c005005a00dc00388368033006400186750ef20e0c1e9812f0eda2534035401980061b743868013805a00da003c0931055000e0028041005a010c0228019083a254416982d502fe004c20b80030292001c00d8115003a169c58085430a8a02f42a88b4502b21fa404780a6803b052420b82a1064a0bdc2ab868c8037001c005857b0cd61bcc2ae80a5049a0adc2ca873313c20804032815705c61cc2005c2a1023202c415b89ea800f001c00588990b861fba005c149082e0a842ab806d0d25001e33887390dfa1d0412682a1055e0802001c3df166a107400d801f000622443f385ad02d1000e08a802300ee151456483e509b6064428c84a1093e142c13182690336000c003800b026e2c844ad801d0685008e34786b70699007e39d872d0cda1bdc1a2824d057a278200dc2810ffe1b0c3a381471552093402e83d1051a136c4988479014218740388ab7119d004e009801b007a007c011867b023a1d72011c3d1007a045c01789e0803f00f437186e50db613a412d85c480371eac376801f0ece008c15789e080271ec433f879d0dce1d8412681170026278200cc02d0086006401b80090036052402582a1112e1cdc09783a51151006e00c802d006e0014020801b0086009c3a288b70d8209441e8840d10f500b61cb83db083e139c4a283ab09c60e4c0344027873e105c022803700121d1445b86c1113e044c1268b2700ba) (ReplayFast.packedGroup 4 0x3a001c001800105aa14c2000c497000a000c003846b08d2118c2368001128a011402182d5003e106c2658864800b1f0c00040038002003424b87c308d20a1c0208adb004e001c00182d70442001400483f90016094c0148037002a1022005c0010042088c0054009801a001c000802715b6125c3e1800305ae0014234822100822054014802504a6002a002c2210002010421484410ad210d40b08005077a0efc0a98364800711a4231802b002a0994004850f102a107c254826915ca125c017846305a2000a004c0010052087c1188865003e130c01f400380020b5c00f8865000609c400484cb0079002e00582990035003600e8001001a001e00082d9000e03b40788441007603bc0cc85f10011001e007800105b2001c07a8013001e00040cc82d9000e03d42fb8000800f003c0008027033200d4008846300721f0c59a8b5509fa125c004802304ca07641d581db04d213142668043000e278c15182848023003c000819905b200b400c82d70082005c06f849706be00443e14019805a003c00c402d801e066400082d304be17da00cc00115b200c40cc803305b20b5c06f801711de125c25c81a70481005e0ec84c910cd003e00c83b300020b64070804104a60b4456c801706c200cc01881a511de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15581 : (runProg 6 (evenMask 217) (s15581,get4 s15581 0) p15581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h96 h102 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15581 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5279,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R Z7309 u16 16),Z1151,Z1151⟩,(R u109 Z2323 109),(R Z4120 u76 76)⟩,⟨⟨(R u65 Z232 65),Z5558,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,(R Z7654 u94 94),Z1466,Z1466⟩,(R u113 Z2613 113),(R Z4762 u78 78)⟩,⟨⟨Z405,(R (R Z6260 u16 16) u94 94),Z405,Z405⟩,(R u107 Z1819 107),(R u124 (R u92 Z3098 92) 124),(R (R Z4938 u76 76) u84 84)⟩,⟨⟨(R u96 Z823 96),Z6940,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u56 Z2068 56),Z3598,(R Z5091 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5335 u84 84),Z35,Z35⟩,⟨Z1177,(R (R Z7363 u16 16) u94 94),Z1177,Z1177⟩,(R u45 (R u43 Z2383 43) 45),Z4232⟩,⟨⟨Z300,(R Z5607 u90 90),Z300,Z300⟩,⟨Z1525,Z7803,Z1525,Z1525⟩,(R u126 (R u118 Z2778 118) 126),(R Z4794 u84 84)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6717,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1880,(R Z3258 u128 128),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z7004 u94 94),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,Z2175,Z3707,(R (R Z5122 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5403 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z7429,Z1199,Z1199⟩,(R Z2486 u128 128),(R Z4448 u90 90)⟩,⟨⟨Z353,(R Z5693 u91 91),Z353,Z353⟩,(R u96 Z1600 96),(R Z2838 u120 120),Z4854⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6787,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1961,Z3415,(R (R Z5001 u76 76) u91 91)⟩,⟨⟨Z1063,(R Z7174 u16 16),Z1063,Z1063⟩,(R u107 Z2230 107),Z3763,(R Z5186 u78 78)⟩⟩,⟨⟨⟨Z160,(R Z5482 u102 102),Z160,Z160⟩,⟨(R (R Z1301 u90 90) u91 91),Z7510,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u49 Z2532 49),Z4676⟩,⟨⟨Z382,(R Z5817 u102 102),Z382,Z382⟩,(R u113 (R u65 Z1723 65) 113),(R u126 (R u124 Z2973 124) 126),(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z724,Z6872,Z724,Z724⟩,Z2046,Z3464,(R Z5062 u78 78)⟩,⟨⟨Z1101,Z7230,Z1101,Z1101⟩,(R u124 (R u107 Z2276 107) 124),Z3886,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,(R Z7321 u16 16),Z1158,Z1158⟩,(R u109 Z2327 109),(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z249,Z5571,Z249,Z249⟩,⟨Z1477,Z7664,Z1477,Z1477⟩,(R u56 Z2647 56),Z4769⟩,⟨⟨(R u65 Z434 65),(R Z6316 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1841,(R u126 (R u109 Z3134 109) 126),(R (R (R Z4944 u76 76) u84 84) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6954,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2084,Z3635,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5346 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R (R Z7368 u16 16) u94 94),Z1184,Z1184⟩,(R u109 (R u107 Z2409 107) 109),(R Z4258 u84 84)⟩,⟨⟨Z320,(R (R Z5627 u90 90) u102 102),Z320,Z320⟩,(R (R Z1545 u32 32) u62 62),(R u56 Z2792 56),Z4808⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z6726,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z1885,Z3317,(R Z4978 u76 76)⟩,⟨⟨Z990,(R Z7057 u16 16),Z990,Z990⟩,Z2203,Z3715,(R (R Z5133 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5438 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1214 56),Z7442,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u113 Z2507 113),(R Z4492 u91 91)⟩,⟨⟨Z359,(R Z5726 u102 102),Z359,Z359⟩,(R u96 Z1607 96),(R u64 (R u56 Z2857 56) 64),Z4871⟩,⟨⟨(R u45 Z628 45),Z6800,(R u45 Z628 45),(R u45 Z628 45)⟩,(R Z1969 u54 54),Z3436,(R Z5023 u76 76)⟩,⟨⟨Z1076,(R Z7180 u16 16),Z1076,Z1076⟩,(R u107 Z2240 107),Z3830,(R (R Z5196 u84 84) u91 91)⟩⟩,⟨⟨⟨Z180,Z5494,Z180,Z180⟩,⟨Z1312,Z7543,Z1312,Z1312⟩,(R u118 (R u113 Z2553 113) 118),(R Z4736 u76 76)⟩,⟨⟨Z387,Z5842,Z387,Z387⟩,Z1756,(R u43 Z3018 43),(R (R Z4915 u76 76) u78 78)⟩,⟨⟨(R Z749 u16 16),(R Z6908 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2051,Z3498,(R (R Z5073 u78 78) u84 84)⟩,⟨⟨Z1109,Z7246,Z1109,Z1109⟩,(R u45 Z2308 45),(R Z4004 u91 91),(R (R Z5239 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5315 u84 84) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1162,(R (R Z7334 u16 16) u94 94),Z1162,Z1162⟩,(R u45 Z2331 45),(R Z4172 u78 78)⟩,⟨⟨Z267,(R (R Z5587 u90 90) u91 91),Z267,Z267⟩,⟨Z1503,(R Z7771 u94 94),Z1503,Z1503⟩,(R u118 (R u113 Z2708 113) 118),Z4778⟩,⟨⟨Z459,(R Z6368 u94 94),Z459,Z459⟩,Z1866,(R u109 Z3143 109),(R (R Z4953 u76 76) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6973 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2101 u102 102) u120 120),Z3665,(R (R Z5103 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5358 u84 84) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1189,Z7405,Z1189,Z1189⟩,Z2435,Z4400⟩,⟨⟨Z336,(R Z5638 u90 90),Z336,Z336⟩,Z1585,Z2807,(R Z4832 u90 90)⟩,⟨⟨(R u43 Z531 43),Z6752,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1889,Z3351,(R (R (R Z4983 u76 76) u90 90) u102 102)⟩,⟨⟨Z996,(R Z7098 u94 94),Z996,Z996⟩,(R u43 Z2213 43),Z3733,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5447 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),(R Z7459 u94 94),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2512 113),Z4532⟩,⟨⟨Z366,Z5738,Z366,Z366⟩,(R u96 (R u92 Z1656 92) 96),(R u49 Z2898 49),Z4883⟩,⟨⟨(R u109 Z663 109),Z6823,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2020,Z3452,(R Z5042 u76 76)⟩,⟨⟨Z1091,Z7190,Z1091,Z1091⟩,(R u43 Z2246 43),Z3854,(R Z5207 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5515 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1316,Z7572,Z1316,Z1316⟩,(R u113 Z2558 113),(R Z4750 u76 76)⟩,⟨⟨Z392,Z6005,Z392,Z392⟩,(R Z1780 u102 102),(R u107 Z3037 107),(R Z4922 u76 76)⟩,⟨⟨Z772,(R Z6918 u16 16),Z772,Z772⟩,(R u56 Z2057 56),Z3547,(R (R Z5077 u78 78) u84 84)⟩,⟨⟨(R u118 Z1128 118),(R Z7294 u16 16),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u45 Z2312 45),(R (R Z4052 u76 76) u78 78),(R Z5247 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5326 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1166,(R Z7345 u16 16),Z1166,Z1166⟩,(R u45 Z2338 45),(R Z4204 u90 90)⟩,⟨⟨(R Z296 u102 102),(R (R Z5597 u90 90) u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1514 u94 94),(R Z7782 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2719 113),(R (R Z4787 u84 84) u91 91)⟩,⟨⟨Z478,Z6476,Z478,Z478⟩,Z1875,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z4959 u76 76)⟩,⟨⟨(R Z932 u84 84),Z6977,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 (R u107 Z2139 107) 109),Z3680,(R Z5114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5372 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,Z7417,Z1194,Z1194⟩,(R Z2482 u128 128),(R (R Z4424 u90 90) u91 91)⟩,⟨⟨Z349,(R Z5662 u91 91),Z349,Z349⟩,Z1589,(R Z2834 u120 120),(R Z4843 u91 91)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z6770 u16 16) u94 94),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u109 Z1931 109),Z3394,(R (R Z4990 u76 76) u90 90)⟩,⟨⟨Z1005,(R Z7139 u94 94),Z1005,Z1005⟩,(R u43 Z2223 43),Z3758,(R Z5172 u78 78)⟩⟩,⟨⟨⟨Z141,Z5458,Z141,Z141⟩,⟨Z1254,(R Z7503 u94 94),Z1254,Z1254⟩,(R u113 Z2518 113),(R Z4648 u102 102)⟩,⟨⟨(R Z378 u16 16),(R Z5790 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u49 (R u1 Z1688 1) 49),Z2942,Z4897⟩,⟨⟨(R Z693 u16 16),(R Z6851 u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2032,Z3458,(R Z5058 u78 78)⟩,⟨⟨Z1096,Z7203,Z1096,Z1096⟩,(R u107 Z2270 107),Z3880,Z5211⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5531 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1326,(R Z7600 u94 94),Z1326,Z1326⟩,(R u113 Z2603 113),(R Z4754 u78 78)⟩,⟨⟨Z397,Z6056,Z397,Z397⟩,(R u43 Z1789 43),(R u124 (R u92 Z3087 92) 124),(R Z4931 u76 76)⟩,⟨⟨Z776,(R Z6926 u16 16),Z776,Z776⟩,(R u56 Z2063 56),Z3578,(R (R Z5083 u78 78) u84 84)⟩,⟨⟨(R u118 Z1140 118),(R Z7299 u16 16),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u109 Z2316 109),(R Z4096 u76 76),(R Z5260 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5286 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1152,(R (R Z7311 u16 16) u94 94),Z1152,Z1152⟩,(R u109 Z2324 109),(R Z4124 u78 78)⟩,⟨⟨(R u65 Z237 65),(R Z5561 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1467,(R Z7655 u94 94),Z1467,Z1467⟩,(R u113 Z2614 113),(R Z4763 u78 78)⟩,⟨⟨(R u1 Z408 1),Z6296,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u107 Z1827 107),(R (R u124 Z3099 124) u128 128),(R (R (R Z4939 u76 76) u84 84) u90 90)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z6941,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R u56 Z2069 56),Z3601,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5339 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1178,(R (R Z7364 u16 16) u94 94),Z1178,Z1178⟩,(R u45 (R u43 Z2393 43) 45),Z4236⟩,⟨⟨Z308,(R Z5619 u90 90),Z308,Z308⟩,⟨Z1527,Z7805,Z1527,Z1527⟩,(R (R u118 (R Z2783 u102 102) 118) u120 120),(R Z4798 u84 84)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z6719,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1882,(R Z3260 u128 128),(R Z4968 u76 76)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z7006 u94 94),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,Z2177,Z3708,(R (R Z5126 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5407 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1207,Z7431,Z1207,Z1207⟩,(R u49 Z2503 49),(R Z4452 u90 90)⟩,⟨⟨Z354,(R Z5697 u91 91),Z354,Z354⟩,(R u96 Z1601 96),(R u64 (R u56 Z2845 56) 64),Z4858⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6788,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R Z1964 u54 54),Z3432,(R Z5006 u76 76)⟩,⟨⟨Z1065,(R Z7176 u16 16),Z1065,Z1065⟩,(R u107 Z2236 107),Z3773,(R Z5193 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5483 u102 102),Z161,Z161⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z7531 u94 94),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u118 (R u113 Z2549 113) 118),Z4692⟩,⟨⟨Z383,(R Z5818 u102 102),Z383,Z383⟩,Z1742,(R u126 Z2978 126),(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨(R Z746 u16 16),(R Z6885 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2047,Z3465,(R Z5067 u78 78)⟩,⟨⟨Z1103,Z7235,Z1103,Z1103⟩,(R u45 Z2299 45),(R Z3976 u76 76),Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1159,(R (R Z7323 u16 16) u94 94),Z1159,Z1159⟩,(R u109 Z2328 109),(R Z4164 u78 78)⟩,⟨⟨Z258,Z5572,Z258,Z258⟩,⟨Z1489,Z7673,Z1489,Z1489⟩,(R u124 Z2662 124),(R Z4771 u90 90)⟩,⟨⟨(R u65 Z437 65),Z6332,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1853,(R u126 (R u109 Z3137 109) 126),(R (R Z4946 u76 76) u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6959,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2096 u102 102) u120 120),Z3637,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5347 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1185,(R Z7375 u16 16),Z1185,Z1185⟩,(R u109 (R u107 Z2419 107) 109),(R Z4296 u84 84)⟩,⟨⟨Z323,(R (R Z5631 u90 90) u102 102),Z323,Z323⟩,Z1572,(R u56 Z2795 56),Z4812⟩,⟨⟨Z512,(R Z6732 u16 16),Z512,Z512⟩,Z1886,Z3322,(R (R (R Z4979 u76 76) u90 90) u91 91)⟩,⟨⟨Z992,(R (R Z7059 u16 16) u94 94),Z992,Z992⟩,Z2204,Z3716,(R (R Z5137 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5442 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1217 56),(R Z7455 u94 94),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u113 Z2508 113),(R Z4496 u91 91)⟩,⟨⟨Z360,(R Z5731 u102 102),Z360,Z360⟩,(R u96 Z1608 96),(R u64 (R u56 Z2858 56) 64),(R Z4876 u102 102)⟩,⟨⟨(R u45 Z634 45),Z6801,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2015,Z3437,(R (R Z5030 u76 76) u102 102)⟩,⟨⟨Z1077,(R Z7185 u16 16),Z1077,Z1077⟩,(R u107 Z2241 107),Z3832,(R Z5197 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5498,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1313,Z7552,Z1313,Z1313⟩,(R u118 (R u113 Z2554 113) 118),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨Z388,Z5856,Z388,Z388⟩,Z1771,(R u124 (R u107 Z3028 107) 124),(R (R Z4916 u76 76) u78 78)⟩,⟨⟨Z750,Z6909,Z750,Z750⟩,(R u56 Z2052 56),Z3510,(R (R Z5074 u78 78) u84 84)⟩,⟨⟨Z1112,(R Z7257 u94 94),Z1112,Z1112⟩,(R u45 Z2309 45),Z4008,(R Z5241 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5316 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1163,(R Z7338 u16 16),Z1163,Z1163⟩,(R u45 Z2333 45),(R Z4188 u78 78)⟩,⟨⟨Z285,(R (R (R Z5590 u90 90) u91 91) u102 102),Z285,Z285⟩,⟨Z1506,(R Z7773 u94 94),Z1506,Z1506⟩,(R u118 (R u113 Z2712 113) 118),Z4783⟩,⟨⟨Z471,Z6384,Z471,Z471⟩,Z1869,(R u109 Z3147 109),(R (R Z4954 u76 76) u91 91)⟩,⟨⟨Z883,Z6974,Z883,Z883⟩,(R u45 (R u43 Z2103 43) 45),Z3671,(R Z5104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5362 u84 84) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z7406,Z1190,Z1190⟩,(R Z2457 u16 16),Z4402⟩,⟨⟨Z345,(R Z5642 u90 90),Z345,Z345⟩,Z1586,Z2827,(R Z4833 u90 90)⟩,⟨⟨(R u107 Z551 107),(R Z6755 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u45 Z1892 45),Z3388,(R (R Z4984 u76 76) u90 90)⟩,⟨⟨Z999,(R Z7109 u94 94),Z999,Z999⟩,(R u43 Z2214 43),Z3735,(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5448 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1235 96),Z7474,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2513 113),Z4536⟩,⟨⟨Z369,Z5742,Z369,Z369⟩,(R u96 (R u92 Z1657 92) 96),(R u49 Z2902 49),Z4884⟩,⟨⟨(R u109 Z664 109),Z6824,(R u109 Z664 109),(R u109 Z664 109)⟩,Z2021,Z3454,(R Z5046 u76 76)⟩,⟨⟨Z1093,Z7191,Z1093,Z1093⟩,(R u43 Z2249 43),Z3861,Z5208⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5516 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1317,Z7573,Z1317,Z1317⟩,(R u49 Z2579 49),(R Z4751 u78 78)⟩,⟨⟨Z393,Z6007,Z393,Z393⟩,Z1781,(R u107 Z3042 107),(R (R Z4924 u76 76) u90 90)⟩,⟨⟨Z773,(R Z6919 u16 16),Z773,Z773⟩,Z2058,Z3572,(R (R (R Z5080 u78 78) u84 84) u102 102)⟩,⟨⟨(R u118 Z1131 118),(R Z7295 u16 16),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u109 Z2313 109),(R Z4056 u76 76),(R Z5252 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5327 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,(R Z7347 u16 16),Z1167,Z1167⟩,(R u109 Z2356 109),Z4212⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5601 u90 90),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1515 u94 94),(R Z7784 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2720 113),(R Z4788 u84 84)⟩,⟨⟨Z484,(R Z6582 u94 94),Z484,Z484⟩,Z1876,(R u64 Z3213 64),(R Z4960 u76 76)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z6979,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u109 (R u107 Z2140 107) 109),Z3683,(R (R (R Z5115 u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5384 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z7418,Z1195,Z1195⟩,Z2483,(R Z4428 u90 90)⟩,⟨⟨Z350,(R (R Z5681 u91 91) u102 102),Z350,Z350⟩,Z1590,(R Z2835 u120 120),(R Z4844 u91 91)⟩,⟨⟨(R Z587 u16 16),Z6779,(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1939 u102 102),Z3395,(R (R Z4991 u76 76) u91 91)⟩,⟨⟨Z1008,(R Z7140 u94 94),Z1008,Z1008⟩,(R u43 Z2225 43),Z3759,(R Z5177 u78 78)⟩⟩,⟨⟨⟨Z146,Z5459,Z146,Z146⟩,⟨Z1255,Z7504,Z1255,Z1255⟩,(R u113 Z2520 113),Z4652⟩,⟨⟨(R Z379 u16 16),(R Z5791 u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u49 (R u1 Z1694 1) 49),Z2946,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R Z694 u16 16),Z6863,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2041,Z3460,(R Z5059 u78 78)⟩,⟨⟨Z1097,Z7204,Z1097,Z1097⟩,(R u124 (R u107 Z2271 107) 124),Z3881,Z5216⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5537,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z7602 u94 94),Z1327,Z1327⟩,(R u113 Z2604 113),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z400,(R Z6066 u94 94),Z400,Z400⟩,Z1807,(R u124 Z3092 124),(R Z4932 u76 76)⟩,⟨⟨(R u96 Z811 96),Z6933,(R u96 Z811 96),(R u96 Z811 96)⟩,Z2064,Z3589,(R (R Z5087 u78 78) u84 84)⟩,⟨⟨(R Z1142 u94 94),(R Z7301 u16 16),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u109 Z2317 109),(R Z4098 u76 76),Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5291 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R Z7317 u16 16),Z1154,Z1154⟩,(R u109 Z2325 109),(R Z4136 u78 78)⟩,⟨⟨(R u65 Z239 65),(R Z5565 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1468,(R Z7657 u94 94),Z1468,Z1468⟩,(R u113 Z2617 113),(R Z4767 u78 78)⟩,⟨⟨(R u1 Z411 1),Z6304,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u107 Z1828 107),Z3105,(R (R (R Z4940 u76 76) u84 84) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2080,Z3620,(R (R Z5094 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,(R (R Z7365 u16 16) u94 94),Z1180,Z1180⟩,(R u45 (R u43 Z2394 43) 45),Z4252⟩,⟨⟨Z309,(R Z5624 u90 90),Z309,Z309⟩,Z1536,Z2787,(R Z4801 u91 91)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6722 u94 94),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1883,(R Z3261 u128 128),(R Z4973 u76 76)⟩,⟨⟨(R Z985 u84 84),(R Z7054 u16 16),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2178,Z3710,(R (R Z5127 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5411 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1208 56),(R Z7435 u94 94),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u49 Z2505 49),(R Z4468 u90 90)⟩,⟨⟨Z356,(R Z5701 u91 91),Z356,Z356⟩,(R u96 Z1602 96),(R u64 (R u56 Z2848 56) 64),(R Z4868 u102 102)⟩,⟨⟨Z618,Z6794,Z618,Z618⟩,(R Z1966 u54 54),Z3433,(R Z5007 u76 76)⟩,⟨⟨Z1070,(R Z7177 u16 16),Z1070,Z1070⟩,(R u107 Z2238 107),Z3823,(R Z5194 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5487 u102 102),Z164,Z164⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7534 u94 94),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2551 113),Z4708⟩,⟨⟨Z384,(R Z5823 u102 102),Z384,Z384⟩,Z1754,(R u126 (R u124 Z2983 124) 126),(R (R (R Z4909 u76 76) u78 78) u91 91)⟩,⟨⟨(R Z747 u16 16),(R Z6892 u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2048,Z3467,(R Z5068 u78 78)⟩,⟨⟨Z1106,(R Z7239 u94 94),Z1106,Z1106⟩,(R u45 Z2300 45),(R Z3980 u78 78),(R (R Z5235 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5306,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R Z7324 u16 16),Z1160,Z1160⟩,Z2329,(R Z4166 u78 78)⟩,⟨⟨Z261,Z5576,Z261,Z261⟩,⟨Z1490,(R Z7697 u94 94),Z1490,Z1490⟩,(R (R Z2677 u84 84) u120 120),(R Z4772 u91 91)⟩,⟨⟨(R u65 Z440 65),Z6356,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1862,(R u126 (R u109 Z3139 109) 126),(R (R Z4947 u76 76) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6962 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2098 u102 102) u120 120),Z3645,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5351 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z7399,Z1187,Z1187⟩,(R u109 (R u107 Z2420 107) 109),Z4346⟩,⟨⟨Z330,(R Z5632 u90 90),Z330,Z330⟩,Z1583,(R u56 Z2796 56),Z4821⟩,⟨⟨(R u43 Z519 43),(R Z6739 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1887,Z3325,(R (R Z4980 u76 76) u90 90)⟩,⟨⟨Z993,(R Z7065 u16 16),Z993,Z993⟩,Z2206,Z3719,(R Z5142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5445 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1220 56),(R Z7456 u94 94),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u113 Z2509 113),(R Z4524 u102 102)⟩,⟨⟨Z363,Z5732,Z363,Z363⟩,Z1612,(R u64 (R u56 Z2860 56) 64),(R Z4877 u102 102)⟩,⟨⟨(R u109 Z657 109),Z6812,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2017,Z3439,(R (R Z5035 u76 76) u102 102)⟩,⟨⟨Z1083,(R Z7186 u16 16),Z1083,Z1083⟩,Z2242,Z3845,(R Z5202 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5502,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1314,(R Z7569 u94 94),Z1314,Z1314⟩,(R u118 (R u113 Z2555 113) 118),(R Z4740 u76 76)⟩,⟨⟨Z390,Z5972,Z390,Z390⟩,Z1772,(R u124 (R u107 Z3031 107) 124),(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z755,Z6911,Z755,Z755⟩,Z2053,Z3517,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩,⟨⟨Z1124,(R Z7262 u94 94),Z1124,Z1124⟩,(R u45 Z2310 45),(R Z4020 u102 102),(R Z5242 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5321 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,(R Z7340 u16 16),Z1164,Z1164⟩,(R u45 Z2334 45),Z4193⟩,⟨⟨(R Z294 u78 78),(R (R Z5592 u90 90) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1507,(R Z7777 u94 94),Z1507,Z1507⟩,(R u118 (R u113 Z2713 113) 118),(R Z4784 u84 84)⟩,⟨⟨Z472,(R Z6458 u94 94),Z472,Z472⟩,Z1870,(R u126 (R u118 Z3189 118) 126),(R Z4957 u76 76)⟩,⟨⟨Z906,Z6975,Z906,Z906⟩,(R u45 (R u43 Z2115 43) 45),Z3672,(R Z5109 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5365 u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,Z7411,Z1192,Z1192⟩,Z2472,Z4404⟩,⟨⟨Z346,(R Z5646 u90 90),Z346,Z346⟩,Z1587,Z2830,(R Z4837 u90 90)⟩,⟨⟨(R u107 Z556 107),Z6758,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u45 Z1905 45),Z3392,(R (R Z4985 u76 76) u90 90)⟩,⟨⟨Z1001,Z7110,Z1001,Z1001⟩,(R u43 Z2216 43),Z3741,(R (R Z5166 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5449 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1241 96),(R Z7492 u94 94),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2515 113),(R Z4626 u102 102)⟩,⟨⟨Z372,Z5746,Z372,Z372⟩,(R u96 (R u92 Z1668 92) 96),(R u113 Z2928 113),Z4889⟩,⟨⟨(R Z665 u78 78),Z6833,(R Z665 u78 78),(R Z665 u78 78)⟩,Z2025,Z3455,(R Z5050 u76 76)⟩,⟨⟨Z1094,(R Z7193 u94 94),Z1094,Z1094⟩,(R u43 Z2251 43),Z3866,(R Z5209 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5520 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1324,(R Z7597 u94 94),Z1324,Z1324⟩,(R u49 Z2591 49),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨Z394,Z6012,Z394,Z394⟩,(R Z1782 u102 102),(R u124 Z3080 124),(R (R Z4925 u76 76) u91 91)⟩,⟨⟨Z774,(R Z6920 u16 16),Z774,Z774⟩,(R u56 Z2059 56),Z3574,(R (R Z5081 u78 78) u84 84)⟩,⟨⟨(R u118 Z1134 118),(R Z7296 u16 16),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u109 Z2314 109),(R Z4080 u76 76),(R Z5253 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5328 u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,(R Z7351 u16 16),Z1175,Z1175⟩,(R u126 (R u109 Z2358 109) 126),(R Z4224 u102 102)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5602 u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1516 u94 94),(R Z7788 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2726 113),(R (R Z4791 u84 84) u102 102)⟩,⟨⟨Z485,(R Z6584 u94 94),Z485,Z485⟩,Z1877,(R u64 Z3220 64),(R Z4961 u76 76)⟩,⟨⟨Z941,Z6980,Z941,Z941⟩,(R u109 (R u107 Z2141 107) 109),Z3684,(R (R Z5116 u78 78) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z5392 u84 84) u102 102),Z87,Z87⟩,⟨Z1196,(R Z7425 u94 94),Z1196,Z1196⟩,(R Z2484 u128 128),(R (R Z4440 u90 90) u102 102)⟩,⟨⟨Z351,(R (R Z5682 u91 91) u102 102),Z351,Z351⟩,Z1591,(R Z2836 u120 120),(R Z4848 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6781,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1950,Z3399,(R (R Z4996 u76 76) u91 91)⟩,⟨⟨(R Z1011 u28 28),(R Z7142 u94 94),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u107 Z2226 107),Z3760,(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z158,Z5463,Z158,Z158⟩,⟨Z1266,Z7506,Z1266,Z1266⟩,(R u113 Z2521 113),Z4656⟩,⟨⟨Z380,Z5797,Z380,Z380⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2968 u60 60) u62 62),(R (R (R Z4905 u76 76) u78 78) u84 84)⟩,⟨⟨(R Z695 u16 16),Z6869,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2043,Z3462,(R (R Z5060 u78 78) u90 90)⟩,⟨⟨Z1098,Z7227,Z1098,Z1098⟩,(R u107 Z2273 107),Z3883,Z5217⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5541,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1383 u28 28),(R Z7652 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2605 113),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨Z402,(R Z6068 u94 94),Z402,Z402⟩,(R u107 Z1815 107),(R u124 (R u92 Z3093 92) 124),(R Z4936 u76 76)⟩,⟨⟨Z812,Z6934,Z812,Z812⟩,(R u56 Z2065 56),Z3591,(R (R Z5089 u78 78) u90 90)⟩,⟨⟨Z1148,(R Z7305 u16 16),Z1148,Z1148⟩,(R u109 Z2320 109),(R Z4100 u76 76),Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z7320 u16 16),Z1155,Z1155⟩,(R u109 Z2326 109),(R Z4148 u78 78)⟩,⟨⟨Z247,Z5566,Z247,Z247⟩,⟨Z1471,(R Z7658 u94 94),Z1471,Z1471⟩,Z2626,(R Z4768 u84 84)⟩,⟨⟨Z429,(R Z6314 u94 94),Z429,Z429⟩,Z1837,(R u45 Z3121 45),(R (R Z4941 u76 76) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2082,Z3632,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5341 u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R (R Z7367 u16 16) u94 94),Z1181,Z1181⟩,(R u45 (R u43 Z2395 43) 45),(R Z4254 u84 84)⟩,⟨⟨Z310,(R (R Z5626 u90 90) u102 102),Z310,Z310⟩,(R Z1540 u32 32),(R u56 Z2789 56),Z4807⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6725,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1884,(R u64 (R u56 Z3272 56) 64),(R Z4974 u76 76)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z7056 u16 16),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,Z2202,Z3712,(R (R Z5132 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5437 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1211 56),Z7436,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u113 Z2506 113),(R Z4488 u91 91)⟩,⟨⟨Z357,Z5719,Z357,Z357⟩,(R u96 Z1606 96),(R u64 (R u56 Z2849 56) 64),Z4870⟩,⟨⟨(R u45 Z622 45),(R Z6797 u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z1967 u54 54),Z3434,(R Z5011 u76 76)⟩,⟨⟨Z1071,(R (R Z7179 u16 16) u94 94),Z1071,Z1071⟩,(R u107 Z2239 107),Z3829,(R (R Z5195 u84 84) u90 90)⟩⟩,⟨⟨⟨Z174,Z5488,Z174,Z174⟩,⟨(R Z1305 u90 90),(R Z7536 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2552 113),(R (R Z4735 u76 76) u84 84)⟩,⟨⟨Z386,(R Z5827 u102 102),Z386,Z386⟩,Z1755,(R u126 (R u124 Z2984 124) 126),(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R Z748 u16 16),Z6905,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2049,Z3491,(R Z5072 u78 78)⟩,⟨⟨Z1107,Z7240,Z1107,Z1107⟩,(R u45 Z2301 45),Z3984,(R Z5236 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5314 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,(R Z7326 u16 16),Z1161,Z1161⟩,(R u45 Z2330 45),(R Z4168 u78 78)⟩,⟨⟨Z262,Z5580,Z262,Z262⟩,⟨Z1492,(R Z7703 u94 94),Z1492,Z1492⟩,(R u49 Z2694 49),Z4773⟩,⟨⟨(R u65 Z446 65),(R Z6366 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1863,(R u126 (R u109 Z3141 109) 126),(R (R Z4951 u76 76) u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6965,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2099 u102 102) u120 120),Z3654,(R (R Z5102 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5352 u84 84) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,(R Z7402 u94 94),Z1188,Z1188⟩,(R u109 (R u107 Z2421 107) 109),Z4348⟩,⟨⟨Z335,(R Z5637 u90 90),Z335,Z335⟩,Z1584,(R u56 Z2797 56),Z4825⟩,⟨⟨(R u43 Z522 43),Z6749,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1888,Z3339,(R (R Z4982 u76 76) u90 90)⟩,⟨⟨Z995,(R Z7086 u94 94),Z995,Z995⟩,(R u43 Z2212 43),Z3724,(R Z5143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5446 u91 91) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1222 u32 32),(R Z7458 u94 94),(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u113 Z2511 113),Z4528⟩,⟨⟨Z365,Z5737,Z365,Z365⟩,(R Z1624 u91 91),(R u56 (R Z2863 u54 54) 56),(R Z4878 u102 102)⟩,⟨⟨(R u109 Z660 109),(R Z6820 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2018,Z3451,(R Z5036 u76 76)⟩,⟨⟨Z1090,Z7188,Z1090,Z1090⟩,(R u43 Z2243 43),Z3847,(R Z5203 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5509 u90 90) u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1315,Z7570,Z1315,Z1315⟩,(R u113 Z2557 113),(R Z4745 u76 76)⟩,⟨⟨Z391,Z5984,Z391,Z391⟩,(R Z1778 u102 102),(R u124 (R u107 Z3033 107) 124),(R (R Z4921 u76 76) u84 84)⟩,⟨⟨Z767,(R Z6917 u16 16),Z767,Z767⟩,(R u56 Z2055 56),Z3524,(R (R (R Z5076 u78 78) u84 84) u91 91)⟩,⟨⟨(R u118 Z1125 118),(R Z7263 u94 94),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u45 Z2311 45),Z4048,(R Z5246 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5322 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R (R Z7344 u16 16) u94 94),Z1165,Z1165⟩,(R u45 Z2336 45),Z4195⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5593 u90 90) u91 91),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1513 u94 94),(R Z7779 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u118 (R u113 Z2714 113) 118),(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z475,(R Z6460 u94 94),Z475,Z475⟩,Z1873,(R u126 (R u118 Z3201 118) 126),(R (R Z4958 u76 76) u102 102)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z6976,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R u109 (R u107 Z2129 107) 109),Z3675,(R Z5110 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5368 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z7414 u94 94),Z1193,Z1193⟩,Z2476,Z4418⟩,⟨⟨Z347,(R Z5658 u91 91),Z347,Z347⟩,Z1588,Z2832,(R Z4838 u91 91)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z6767 u16 16),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1913,Z3393,(R (R Z4986 u76 76) u90 90)⟩,⟨⟨Z1002,(R Z7137 u94 94),Z1002,Z1002⟩,(R u43 Z2222 43),Z3756,(R (R Z5171 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5453 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z7501,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u113 Z2516 113),(R Z4628 u102 102)⟩,⟨⟨(R Z377 u16 16),(R Z5789 u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R u96 (R Z1675 u94 94) 96) u128 128),(R u113 Z2934 113),Z4893⟩,⟨⟨Z688,(R Z6850 u94 94),Z688,Z688⟩,Z2029,Z3456,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨Z1095,Z7200,Z1095,Z1095⟩,(R u107 Z2269 107),Z3875,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5527 u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1325,(R Z7599 u94 94),Z1325,Z1325⟩,(R u113 Z2602 113),(R Z4753 u78 78)⟩,⟨⟨Z395,Z6044,Z395,Z395⟩,Z1784,(R u124 (R u92 Z3082 92) 124),(R Z4926 u76 76)⟩,⟨⟨Z775,(R (R Z6923 u16 16) u94 94),Z775,Z775⟩,(R u56 Z2061 56),Z3575,(R (R Z5082 u78 78) u84 84)⟩,⟨⟨(R u118 Z1137 118),(R (R Z7298 u16 16) u94 94),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u109 Z2315 109),(R (R Z4092 u76 76) u102 102),(R Z5257 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5329 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1176,(R (R Z7362 u16 16) u94 94),Z1176,Z1176⟩,(R u126 (R u109 Z2361 109) 126),Z4228⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z5603 u90 90),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1517 u94 94),(R Z7794 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u126 (R u118 Z2769 118) 126),(R Z4793 u84 84)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z6715 u16 16),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1879,Z3237,(R Z4965 u76 76)⟩,⟨⟨Z959,(R Z7003 u94 94),Z959,Z959⟩,Z2155,Z3688,(R (R (R Z5119 u78 78) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5397 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z7428,Z1198,Z1198⟩,(R Z2485 u128 128),(R Z4444 u90 90)⟩,⟨⟨Z352,(R (R Z5686 u91 91) u102 102),Z352,Z352⟩,Z1592,(R Z2837 u120 120),Z4853⟩,⟨⟨(R Z589 u28 28),(R Z6784 u94 94),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1956,Z3403,(R (R Z4997 u76 76) u91 91)⟩,⟨⟨Z1042,(R Z7173 u16 16),Z1042,Z1042⟩,(R u107 Z2228 107),Z3761,(R Z5182 u78 78)⟩⟩,⟨⟨⟨Z159,Z5475,Z159,Z159⟩,⟨Z1267,Z7507,Z1267,Z1267⟩,(R u49 Z2530 49),Z4672⟩,⟨⟨Z381,Z5806,Z381,Z381⟩,(R u113 (R u65 Z1720 65) 113),(R Z2971 u62 62),(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z696,Z6871,Z696,Z696⟩,Z2044,Z3463,(R (R Z5061 u78 78) u91 91)⟩,⟨⟨Z1100,(R Z7229 u94 94),Z1100,Z1100⟩,(R u124 (R u107 Z2274 107) 124),Z3885,Z5221⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5553,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1385 u28 28),(R Z7653 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2612 113),(R Z4757 u78 78)⟩,⟨⟨Z403,(R (R Z6258 u16 16) u94 94),Z403,Z403⟩,(R u107 Z1818 107),(R u124 (R u92 Z3094 92) 124),(R (R Z4937 u76 76) u84 84)⟩,⟨⟨(R u96 Z813 96),(R Z6937 u94 94),(R u96 Z813 96),(R u96 Z813 96)⟩,(R u56 Z2066 56),Z3595,(R (R Z5090 u78 78) u91 91)⟩,⟨⟨Z1149,(R Z7308 u16 16),Z1149,Z1149⟩,(R u109 Z2322 109),(R Z4104 u76 76),Z5267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15581 ok15581)
