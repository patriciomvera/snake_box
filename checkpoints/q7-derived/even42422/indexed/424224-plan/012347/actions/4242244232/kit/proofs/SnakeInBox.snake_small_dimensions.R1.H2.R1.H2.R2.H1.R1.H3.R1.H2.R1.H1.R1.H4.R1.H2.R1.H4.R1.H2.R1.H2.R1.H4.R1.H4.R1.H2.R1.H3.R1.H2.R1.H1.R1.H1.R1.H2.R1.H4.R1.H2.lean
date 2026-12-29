import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30529 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211277) (lf 3589) (lf 3589)) (node (lf 59060881) (lf 33325903896) (lf 59060881) (lf 59060881)) (node (lf 8177645701663880) (lf 17072527568992) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61198023) (lf 16785836374024) (lf 61198023) (lf 61198023))) (node (node (lf 4757210232804084740) (lf 13420736819216) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 22726396040) (lf 7892865451577374) (lf 22726396040) (lf 22726396040)) (node (lf 107089) (lf 19080706062) (lf 107089) (lf 107089)) (node (lf 17486886587598) (lf 16787446984724) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4866635141830415366) (lf 14594750326842) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 15719492147) (lf 7895890450753576) (lf 15719492147) (lf 15719492147)) (node (lf 114375) (lf 29974100006) (lf 114375) (lf 114375)) (node (lf 32831085) (lf 31972685872) (lf 32831085) (lf 32831085))) (node (node (lf 14592727393412) (lf 12388865697808) (lf 14592727393412) (lf 14592727393412)) (node (lf 21723557160988) (lf 26891292726) (lf 21723557160988) (lf 21723557160988)) (node (lf 65119) (lf 31999188024) (lf 65119) (lf 65119)) (lf 215327))) (node (node (node (lf 99975) (lf 215387) (lf 99975) (lf 99975)) (node (lf 5263726380768838660) (lf 15415736553500) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 10891856397) (lf 14522662278152) (lf 10891856397) (lf 10891856397)) (node (lf 33481412265) (lf 15961736372236) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048438653193348) (lf 13425302336536) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62215845) (lf 12803061609502) (lf 62215845) (lf 62215845)) (node (lf 30253882057) (lf 15347299144724) (lf 30253882057) (lf 30253882057)) (node (lf 6705727369733253172) (lf 22027464740) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 6581131785) (lf 55674452) (lf 6581131785) (lf 6581131785)) (node (lf 32930883221) (lf 14042952394798) (lf 32930883221) (lf 32930883221)) (node (lf 59093717) (lf 28364533802) (lf 59093717) (lf 59093717)) (node (lf 66973423) (lf 15969252575292) (lf 66973423) (lf 66973423))) (node (node (lf 6414433838244998) (lf 33323806736) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 100933) (lf 7473130642643002) (lf 100933) (lf 100933)) (node (lf 58983) (lf 16246171031632) (lf 58983) (lf 58983)) (lf 197931))) (node (node (node (lf 18106885) (lf 201065) (lf 18106885) (lf 18106885)) (node (lf 24606232199) (lf 14042952394780) (lf 24606232199) (lf 24606232199)) (node (lf 31867642573) (lf 16247762769928) (lf 31867642573) (lf 31867642573)) (node (lf 62773995) (lf 11701385712654) (lf 62773995) (lf 62773995))) (node (node (lf 53288587) (lf 12528863702046) (lf 53288587) (lf 53288587)) (node (lf 14910510607) (lf 15415736556584) (lf 14910510607) (lf 14910510607)) (node (lf 109141) (lf 16385204870164) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 15965226033190) (lf 66974455) (lf 66974455))) (node (node (lf 28089588361) (lf 19339425808) (lf 28089588361) (lf 28089588361)) (node (lf 64843443) (lf 30097326126) (lf 64843443) (lf 64843443)) (node (lf 6237280849675981850) (lf 28366627888) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 209815)) (node (node (lf 14863981684872) (lf 7047752515075096) (lf 14863981684872) (lf 14863981684872)) (node (lf 54366919) (lf 27701320776) (lf 54366919) (lf 54366919)) (node (lf 124611) (lf 6272594664233992) (lf 124611) (lf 124611)) (lf 205107))) (node (node (node (lf 37556871) (lf 202101) (lf 37556871) (lf 37556871)) (node (lf 14107824679) (lf 27412961308) (lf 14107824679) (lf 14107824679)) (node (lf 14918913551) (lf 15972885909516) (lf 14918913551) (lf 14918913551)) (node (lf 62248653) (lf 6907426805663764) (lf 62248653) (lf 62248653))) (node (node (lf 38083205) (lf 51181614) (lf 38083205) (lf 38083205)) (node (lf 5516420680164066322) (lf 7190416297325608) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600133718083732) (lf 15971281588260) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17144231350488) (lf 13491852310570) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 11416121877) (lf 7470651104317456) (lf 11416121877) (lf 11416121877)) (node (lf 95803) (lf 27696077876) (lf 95803) (lf 95803)) (node (lf 25475661) (lf 32807643184) (lf 25475661) (lf 25475661)) (lf 216337)) (node (node (lf 9998691925767180) (lf 7893689279997976) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 5912387943877871624) (lf 17069843214412) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61196997) (lf 8174200038640648) (lf 61196997) (lf 61196997)) (lf 198973)))) (node (node (node (node (lf 9735) (lf 215375) (lf 9735) (lf 9735)) (node (lf 18979) (lf 17475181279256) (lf 18979) (lf 18979)) (node (lf 5948486421909898250) (lf 66649212) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62770855) (lf 8388192490790920) (lf 62770855) (lf 62770855))) (node (node (lf 4758337233298133510) (lf 11564217028624) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31182899336) (lf 12803044301854) (lf 31182899336) (lf 31182899336)) (node (lf 13040393801) (lf 15352397864974) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 11429457447972) (lf 64349875) (lf 64349875))) (node (node (lf 7258857692533894) (lf 51213370) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8202250773) (lf 30108860456) (lf 8202250773) (lf 8202250773)) (node (lf 126615) (lf 15971282112550) (lf 126615) (lf 126615)) (node (lf 32827965) (lf 16379155083314) (lf 32827965) (lf 32827965))) (node (node (lf 8139287) (lf 12526304652304) (lf 8139287) (lf 8139287)) (node (lf 95903) (lf 27696602166) (lf 95903) (lf 95903)) (node (lf 130783) (lf 28371355708) (lf 130783) (lf 130783)) (lf 198949))) (node (node (node (lf 99987) (lf 211297) (lf 99987) (lf 99987)) (node (lf 60117669) (lf 17477328719900) (lf 60117669) (lf 60117669)) (node (lf 5984585725245949964) (lf 28355620872) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31332864681) (lf 13487825778700) (lf 31332864681) (lf 31332864681))) (node (node (lf 71179) (lf 42807320) (lf 71179) (lf 71179)) (node (lf 61953188) (lf 8951007962242078) (lf 61953188) (lf 61953188)) (node (lf 15421268400328) (lf 15348372890644) (lf 15421268400328) (lf 15421268400328)) (node (lf 33484556981) (lf 16789594468388) (lf 33484556981) (lf 33484556981))) (node (node (lf 9573450028423176) (lf 30115952736) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 32796664980) (lf 47737902) (lf 32796664980) (lf 32796664980)) (node (lf 59093705) (lf 14526160865322) (lf 59093705) (lf 59093705)) (node (lf 33354337) (lf 16245742149692) (lf 33354337) (lf 33354337))) (node (node (lf 9855475836790792) (lf 17474107537424) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5840189336935760900) (lf 7895480549809210) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6381115388755739682) (lf 16248993536104) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207147))) (node (node (node (lf 51712645) (lf 199021) (lf 51712645) (lf 51712645)) (node (lf 15828072088710) (lf 12806265531420) (lf 15828072088710) (lf 15828072088710)) (node (lf 29715958413) (lf 15344344246284) (lf 29715958413) (lf 29715958413)) (node (lf 65920747) (lf 12251141530638) (lf 65920747) (lf 65920747))) (node (node (lf 72205) (lf 14594742986782) (lf 72205) (lf 72205)) (node (lf 6589010449) (lf 6556685278144552) (lf 6589010449) (lf 6589010449)) (node (lf 6128983214411523140) (lf 15346766466084) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 22295900198) (lf 64874167) (lf 64874167))) (node (node (lf 13380115) (lf 19359873040) (lf 13380115) (lf 13380115)) (node (lf 7664855593) (lf 33318563886) (lf 7664855593) (lf 7664855593)) (node (lf 128733) (lf 21788720) (lf 128733) (lf 128733)) (lf 206089)) (node (node (lf 7616011) (lf 6344752262828056) (lf 7616011) (lf 7616011)) (node (lf 54365831) (lf 52492360) (lf 54365831) (lf 54365831)) (node (lf 28627557) (lf 10188751906824) (lf 28627557) (lf 28627557)) (lf 213303))) (node (node (node (lf 39657095) (lf 215971) (lf 39657095) (lf 39657095)) (node (lf 14105727525) (lf 58769436) (lf 14105727525) (lf 14105727525)) (node (lf 6020685853485730830) (lf 15344344770574) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074804271) (lf 11427313110036) (lf 17074804271) (lf 17074804271))) (node (node (lf 73231) (lf 51210292) (lf 73231) (lf 73231)) (node (lf 6556824359486610) (lf 12804403786792) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 42567) (lf 16383598451748) (lf 42567) (lf 42567)) (node (lf 33484820696) (lf 16378081343530) (lf 33484820696) (lf 33484820696))) (node (node (lf 4973805503337735172) (lf 11564231970832) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 11056284680610842) (lf 15417354534964) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 32815701) (lf 29977245746) (lf 32815701) (lf 32815701)) (lf 208149)) (node (node (lf 19666394952726) (lf 24467500056) (lf 19666394952726) (lf 19666394952726)) (node (lf 31327621829) (lf 30118821966) (lf 31327621829) (lf 31327621829)) (node (lf 62245541) (lf 18269364232) (lf 62245541) (lf 62245541)) (lf 207165)))) (node (node (node (node (lf 69253) (lf 212309) (lf 69253) (lf 69253)) (node (lf 84643) (lf 21238922268) (lf 84643) (lf 84643)) (node (lf 61710027) (lf 15343269451784) (lf 61710027) (lf 61710027)) (node (lf 119401) (lf 10189288777740) (lf 119401) (lf 119401))) (node (node (lf 22720877189) (lf 14044983498768) (lf 22720877189) (lf 22720877189)) (node (lf 10492234943714850) (lf 8738115021727774) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 10891858449) (lf 16383592684558) (lf 10891858449) (lf 10891858449)) (node (lf 16807945781) (lf 22026412068) (lf 16807945781) (lf 16807945781))) (node (node (lf 14177456166022) (lf 14595423774792) (lf 14177456166022) (lf 14177456166022)) (node (lf 15718443541) (lf 33330098216) (lf 15718443541) (lf 15718443541)) (node (lf 31765077) (lf 16383598976038) (lf 31765077) (lf 31765077)) (node (lf 16807934525) (lf 16791473518642) (lf 16807934525) (lf 16807934525))) (node (node (lf 40185491) (lf 7895062595801104) (lf 40185491) (lf 40185491)) (node (lf 130719) (lf 33333768246) (lf 130719) (lf 130719)) (node (lf 59095761) (lf 31197024316) (lf 59095761) (lf 59095761)) (lf 207141))) (node (node (node (lf 5509637) (lf 218465) (lf 5509637) (lf 5509637)) (node (lf 8034428933981316) (lf 26862443548) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 31864494795) (lf 14526151952392) (lf 31864494795) (lf 31864494795)) (node (lf 16042568028328) (lf 16374054811660) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 11279883) (lf 26221245468) (lf 11279883) (lf 11279883)) (node (lf 6589011495) (lf 33327476766) (lf 6589011495) (lf 6589011495)) (node (lf 15421268398224) (lf 29969381396) (lf 15421268398224) (lf 15421268398224)) (node (lf 17075377129652) (lf 16239836559396) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 9575653213214728) (lf 66684542) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 7664854567) (lf 24997033006) (lf 7664854567) (lf 7664854567)) (node (lf 65385113) (lf 15971283161130) (lf 65385113) (lf 65385113)) (node (lf 197891) (lf 16798721298492) (lf 197891) (lf 197891))) (node (node (lf 9857679021583368) (lf 12389920552984) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 28642216581) (lf 30113579066) (lf 28642216581) (lf 28642216581)) (node (lf 117443) (lf 16798749354088) (lf 117443) (lf 117443)) (lf 201009))) (node (node (node (lf 43330181) (lf 207213) (lf 43330181) (lf 43330181)) (node (lf 6587436581) (lf 24460160028) (lf 6587436581) (lf 6587436581)) (node (lf 7754883078391948) (lf 15347297047564) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 61707947) (lf 13488094214158) (lf 61707947) (lf 61707947))) (node (node (lf 9431338016052228) (lf 22566165544) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 40815057936) (lf 8738116363905064) (lf 40815057936) (lf 40815057936)) (node (lf 32940337861) (lf 14523743364132) (lf 32940337861) (lf 32940337861)) (node (lf 127609) (lf 14315952306214) (lf 127609) (lf 127609))) (node (node (lf 47000211) (lf 6414432739015696) (lf 47000211) (lf 47000211)) (node (lf 16255315497) (lf 12531136490548) (lf 16255315497) (lf 16255315497)) (node (lf 114331) (lf 28371355696) (lf 114331) (lf 114331)) (lf 203021)) (node (node (lf 49100427) (lf 7892864646271000) (lf 49100427) (lf 49100427)) (node (lf 9816541705) (lf 27702369356) (lf 9816541705) (lf 9816541705)) (node (lf 30726757) (lf 11288262494216) (lf 30726757) (lf 30726757)) (lf 201017))) (node (node (node (lf 52252295) (lf 213919) (lf 52252295) (lf 52252295)) (node (lf 7663276553) (lf 66649116) (lf 7663276553) (lf 7663276553)) (node (lf 28105870991) (lf 15346760698894) (lf 28105870991) (lf 28105870991)) (node (lf 12885122300288046) (lf 12251944214548) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 10607664647) (lf 15419383005238) (lf 10607664647) (lf 10607664647)) (node (lf 8527424342803602) (lf 13766476468264) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111315) (lf 28363481126) (lf 111315) (lf 111315)) (node (lf 32831035) (lf 16379155080240) (lf 32831035) (lf 32831035))) (node (node (lf 28628560531) (lf 12801165253648) (lf 28628560531) (lf 28628560531)) (node (lf 65894067) (lf 34138553396) (lf 65894067) (lf 65894067)) (node (lf 32815645) (lf 16383602121778) (lf 32815645) (lf 32815645)) (lf 211229)) (node (node (lf 81559) (lf 8738526533284888) (lf 81559) (lf 81559)) (node (lf 31329723081) (lf 30120394836) (lf 31329723081) (lf 31329723081)) (node (lf 118375) (lf 7330599735944200) (lf 118375) (lf 118375)) (lf 200005)))) (node (node (node (node (lf 99973) (lf 214359) (lf 99973) (lf 99973)) (node (lf 84517) (lf 12804386476060) (lf 84517) (lf 84517)) (node (lf 10891859525) (lf 14521856968712) (lf 10891859525) (lf 10891859525)) (node (lf 12673603213496360) (lf 6907425731921932) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27022140041) (lf 11222520970264) (lf 27022140041) (lf 27022140041)) (node (lf 61699755) (lf 12528183700510) (lf 61699755) (lf 61699755)) (node (lf 30253883085) (lf 15346493835284) (lf 30253883085) (lf 30253883085)) (node (lf 16807930421) (lf 12254094320676) (lf 16807930421) (lf 16807930421))) (node (node (lf 10876100109) (lf 53577292) (lf 10876100109) (lf 10876100109)) (node (lf 15717386773) (lf 8953895522463784) (lf 15717386773) (lf 15717386773)) (node (lf 25473561) (lf 28364529706) (lf 25473561) (lf 25473561)) (node (lf 33353327) (lf 31703726136) (lf 33353327) (lf 33353327))) (node (node (lf 48049811) (lf 14175572106256) (lf 48049811) (lf 48049811)) (node (lf 38467) (lf 17479207811126) (lf 38467) (lf 38467)) (node (lf 54885) (lf 32002333756) (lf 54885) (lf 54885)) (lf 202023))) (node (node (node (lf 9705989) (lf 200035) (lf 9705989) (lf 9705989)) (node (lf 5299825684777029154) (lf 23580) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31863445133) (lf 15352396292104) (lf 31863445133) (lf 31863445133)) (node (lf 29153899) (lf 11289068849166) (lf 29153899) (lf 29153899))) (node (node (lf 44898955) (lf 99868) (lf 44898955) (lf 44898955)) (node (lf 14911036967) (lf 17475986585630) (lf 14911036967) (lf 14911036967)) (node (lf 109267) (lf 15972888006676) (lf 109267) (lf 109267)) (node (lf 126583) (lf 11704606938150) (lf 126583) (lf 126583))) (node (node (lf 38084233) (lf 10464699887632) (lf 38084233) (lf 38084233)) (node (lf 10915271776429078) (lf 54041646) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 42571) (lf 16383600024618) (lf 42571) (lf 42571)) (lf 203659)) (node (node (lf 40185481) (lf 20433614872) (lf 40185481) (lf 40185481)) (node (lf 8036632260609156) (lf 34140126266) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118467) (lf 7327988395808776) (lf 118467) (lf 118467)) (lf 208177))) (node (node (node (lf 69127) (lf 205711) (lf 69127) (lf 69127)) (node (lf 7663276583) (lf 24997032988) (lf 7663276583) (lf 7663276583)) (node (lf 8318658068973708) (lf 28356671500) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 25028547102796) (lf 16374323247118) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 9434638162336260) (lf 24470383662) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 7933291059) (lf 7893828866436136) (lf 7933291059) (lf 7933291059)) (node (lf 8600134121530564) (lf 29973575716) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271069753) (lf 16789862905894) (lf 16271069753) (lf 16271069753))) (node (node (lf 7400970914441363) (lf 6555857423192080) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255308313) (lf 26890768436) (lf 16255308313) (lf 16255308313)) (node (lf 128715) (lf 31197024304) (lf 128715) (lf 128715)) (lf 197903)) (node (node (lf 12498254349) (lf 12802238995480) (lf 12498254349) (lf 12498254349)) (node (lf 14112033289) (lf 15420575760460) (lf 14112033289) (lf 14112033289)) (node (lf 30722597) (lf 11425699351560) (lf 30722597) (lf 30722597)) (lf 212283))) (node (node (node (lf 5509489161) (lf 219519) (lf 5509489161) (lf 5509489161)) (node (lf 22726658697) (lf 6415121812836382) (lf 22726658697) (lf 22726658697)) (node (lf 7825252091006094) (lf 29967802382) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34154075366) (lf 12251945788436) (lf 34154075366) (lf 34154075366))) (node (node (lf 10611334667) (lf 51211318) (lf 10611334667) (lf 10611334667)) (node (lf 7664330261) (lf 7895478133890088) (lf 7664330261) (lf 7664330261)) (node (lf 111255) (lf 29974097958) (lf 111255) (lf 111255)) (node (lf 66975419) (lf 26324531248) (lf 66975419) (lf 66975419))) (node (node (lf 28635900549) (lf 19359882256) (lf 28635900549) (lf 28635900549)) (node (lf 8202775069) (lf 7471893155181622) (lf 8202775069) (lf 8202775069)) (node (lf 30122813644) (lf 31193878584) (lf 30122813644) (lf 30122813644)) (lf 218397)) (node (node (lf 81561) (lf 27688737816) (lf 81561) (lf 81561)) (node (lf 8177645701663940) (lf 17070916956244) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29150791) (lf 14311925774344) (lf 29150791) (lf 29150791)) (lf 209221))))) (node (node (node (node (node (lf 5637) (lf 212301) (lf 5637) (lf 5637)) (node (lf 115353) (lf 39909400) (lf 115353) (lf 115353)) (node (lf 8177645701662856) (lf 17484844955744) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61197991) (lf 7331836686534664) (lf 61197991) (lf 61197991))) (node (node (lf 4758336132710927364) (lf 26210220048) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 31182900388) (lf 22590017566) (lf 31182900388) (lf 31182900388)) (node (lf 10892384841) (lf 28357195790) (lf 10892384841) (lf 10892384841)) (node (lf 30729779) (lf 13488899520532) (lf 30729779) (lf 30729779))) (node (node (lf 27821153931) (lf 15418170064954) (lf 27821153931) (lf 27821153931)) (node (lf 7126927893) (lf 28498241576) (lf 7126927893) (lf 7126927893)) (node (lf 126687) (lf 14526159816742) (lf 126687) (lf 126687)) (node (lf 32831037) (lf 32779565104) (lf 32831037) (lf 32831037))) (node (node (lf 14592728181380) (lf 8949219376785424) (lf 14592728181380) (lf 14592728181380)) (node (lf 21732013667380) (lf 13768355516470) (lf 21732013667380) (lf 21732013667380)) (node (lf 48671) (lf 32002333752) (lf 48671) (lf 48671)) (lf 217375))) (node (node (node (lf 75403) (lf 218459) (lf 75403) (lf 75403)) (node (lf 10280715586651140) (lf 44060700) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 14651005453) (lf 15347295998984) (lf 14651005453) (lf 14651005453)) (node (lf 31333388969) (lf 12250873095180) (lf 31333388969) (lf 31333388969))) (node (node (lf 7048439726935172) (lf 13770107686936) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 62215821) (lf 26885001246) (lf 62215821) (lf 62215821)) (node (lf 28105347729) (lf 28358762516) (lf 28105347729) (lf 28105347729)) (node (lf 33484564181) (lf 14315683868708) (lf 33484564181) (lf 33484564181))) (node (node (lf 10876099081) (lf 28505339988) (lf 10876099081) (lf 10876099081)) (node (lf 32930876053) (lf 47212590) (lf 32930876053) (lf 32930876053)) (node (lf 56994505) (lf 29975146538) (lf 56994505) (lf 56994505)) (node (lf 17557085609182) (lf 16244131530812) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 78361) (lf 37812240) (lf 78361) (lf 78361)) (node (lf 11428729413) (lf 27429214266) (lf 11428729413) (lf 11428729413)) (node (lf 58987) (lf 16383609986128) (lf 58987) (lf 58987)) (lf 199979))) (node (node (node (lf 37032581) (lf 202089) (lf 37032581) (lf 37032581)) (node (lf 31052354215) (lf 15417347172380) (lf 31052354215) (lf 31052354215)) (node (lf 29717011085) (lf 16383591111688) (lf 29717011085) (lf 29717011085)) (node (lf 65919723) (lf 8385581955961870) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 13770109259806) (lf 44906123) (lf 44906123)) (node (lf 14910508559) (lf 44063784) (lf 14910508559) (lf 14910508559)) (node (lf 15726848581) (lf 16795911120916) (lf 15726848581) (lf 15726848581)) (node (lf 65400551) (lf 16240104988710) (lf 65400551) (lf 65400551))) (node (node (lf 54862477) (lf 12526286288912) (lf 54862477) (lf 54862477)) (node (lf 48058007) (lf 65073198) (lf 48058007) (lf 48058007)) (node (lf 114397) (lf 29977240624) (lf 114397) (lf 114397)) (lf 211867)) (node (node (lf 79387) (lf 21246262296) (lf 79387) (lf 79387)) (node (lf 60658375) (lf 28506630216) (lf 60658375) (lf 60658375)) (node (lf 124579) (lf 9776433994760) (lf 124579) (lf 124579)) (lf 207155))) (node (node (node (lf 39654023) (lf 205173) (lf 39654023) (lf 39654023)) (node (lf 14103629321) (lf 54041628) (lf 14103629321) (lf 14103629321)) (node (lf 6020685853485732934) (lf 16385202773004) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62245581) (lf 7329639273875476) (lf 62245581) (lf 62245581))) (node (node (lf 27552717445) (lf 12531146714164) (lf 27552717445) (lf 27552717445)) (node (lf 5516420955041973266) (lf 7260785042027560) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45639) (lf 15972892200996) (lf 45639) (lf 45639)) (node (lf 33484826856) (lf 14316489177130) (lf 33484826856) (lf 33484826856))) (node (node (lf 11422413333) (lf 7892863572529168) (lf 11422413333) (lf 11422413333)) (node (lf 8202774059) (lf 14180403944500) (lf 8202774059) (lf 8202774059)) (node (lf 32817757) (lf 28366630962) (lf 32817757) (lf 32817757)) (lf 220433)) (node (node (lf 9998691925764108) (lf 24199063576) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 31325523653) (lf 17482160601164) (lf 31325523653) (lf 31325523653)) (node (lf 61196965) (lf 11700580406280) (lf 61196965) (lf 61196965)) (lf 199997)))) (node (node (node (node (lf 9739) (lf 216399) (lf 9739) (lf 9739)) (node (lf 20003) (lf 11566088993820) (lf 20003) (lf 20003)) (node (lf 54368971) (lf 17488066181240) (lf 54368971) (lf 54368971)) (node (lf 64868007) (lf 8599298724896776) (lf 64868007) (lf 64868007))) (node (node (lf 4758337233298133508) (lf 12528860032016) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 87595) (lf 41442334) (lf 87595) (lf 87595)) (node (lf 10892382737) (lf 15971275821070) (lf 10892382737) (lf 10892382737)) (node (lf 64874163) (lf 11429459545124) (lf 64874163) (lf 64874163))) (node (node (lf 14175577117830) (lf 26221279290) (lf 14175577117830) (lf 14175577117830)) (node (lf 15719494197) (lf 8741140020903976) (lf 15719494197) (lf 15719494197)) (node (lf 8670640303869078) (lf 15972892725286) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32823869) (lf 16791473516594) (lf 32823869) (lf 32823869))) (node (node (lf 6565383) (lf 7894100523119632) (lf 6565383) (lf 6565383)) (node (lf 130747) (lf 28501911606) (lf 130747) (lf 130747)) (node (lf 114335) (lf 29981968444) (lf 114335) (lf 114335)) (lf 199973))) (node (node (node (lf 6836920372497540) (lf 213345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30783394469) (lf 24172846108) (lf 30783394469) (lf 30783394469)) (node (lf 5984586550283113484) (lf 29966233608) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33481396905) (lf 14312462645260) (lf 33481396905) (lf 33481396905))) (node (node (lf 3938827) (lf 51195928) (lf 3938827) (lf 3938827)) (node (lf 31720032396) (lf 28495620126) (lf 31720032396) (lf 31720032396)) (node (lf 7895689420968080) (lf 28358766612) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 33484548789) (lf 13491047004196) (lf 33484548789) (lf 33484548789))) (node (node (lf 9575649051678728) (lf 65111672) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16791892478100) (lf 24460160046) (lf 16791892478100) (lf 16791892478100)) (node (lf 65389273) (lf 15350794586154) (lf 65389273) (lf 65389273)) (node (lf 32830049) (lf 16383181627452) (lf 32830049) (lf 32830049))) (node (node (lf 9857674860046344) (lf 10878086297624) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 28642218693) (lf 27697650746) (lf 28642218693) (lf 28642218693)) (node (lf 118501) (lf 16386429344872) (lf 118501) (lf 118501)) (lf 208171))) (node (node (node (lf 39131781) (lf 200045) (lf 39131781) (lf 39131781)) (node (lf 8104935117636742) (lf 14592978742300) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31863442061) (lf 15346491738124) (lf 31863442061) (lf 31863442061)) (node (lf 62772939) (lf 8386131711779854) (lf 62772939) (lf 62772939))) (node (node (lf 3896777227) (lf 42810398) (lf 3896777227) (lf 3896777227)) (node (lf 20897309675536) (lf 7049266491058216) (lf 20897309675536) (lf 20897309675536)) (node (lf 6128138514200037396) (lf 14522669618212) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973415) (lf 15965226037286) (lf 66973415) (lf 66973415))) (node (node (lf 13381139) (lf 5921851526102032) (lf 13381139) (lf 13381139)) (node (lf 7664855577) (lf 34124396590) (lf 7664855577) (lf 7664855577)) (node (lf 113307) (lf 55343152) (lf 113307) (lf 113307)) (lf 208137)) (node (node (lf 15481371) (lf 6555858496933912) (lf 15481371) (lf 15481371)) (node (lf 8106588688450694) (lf 34143796296) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30724709) (lf 7328538151626760) (lf 30724709) (lf 30724709)) (lf 214327))) (node (node (node (lf 43851399) (lf 199555) (lf 43851399) (lf 43851399)) (node (lf 7661177353) (lf 30097326108) (lf 7661177353) (lf 7661177353)) (node (lf 32132931275) (lf 14521858541582) (lf 32132931275) (lf 32132931275)) (node (lf 17074789935) (lf 6274520420209684) (lf 17074789935) (lf 17074789935))) (node (node (lf 4165213707) (lf 24201984052) (lf 4165213707) (lf 4165213707)) (node (lf 8527424343074466) (lf 8949634914874408) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 36375) (lf 16385209064484) (lf 36375) (lf 36375)) (node (lf 33484296408) (lf 16790399776810) (lf 33484296408) (lf 33484296408))) (node (node (lf 4974933052512019460) (lf 8948394743058448) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 11056284680606746) (lf 8952247865622580) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 24422941) (lf 14527773581362) (lf 24422941) (lf 24422941)) (lf 211225)) (node (node (lf 19666394952718) (lf 12527378394136) (lf 19666394952718) (lf 19666394952718)) (node (lf 28104297097) (lf 54065230) (lf 28104297097) (lf 28104297097)) (node (lf 64342725) (lf 14311925768200) (lf 64342725) (lf 64342725)) (lf 209815)))) (node (node (node (node (lf 71301) (lf 214357) (lf 71301) (lf 71301)) (node (lf 85667) (lf 17475986537500) (lf 85667) (lf 85667)) (node (lf 54367883) (lf 14518904167432) (lf 54367883) (lf 54367883)) (node (lf 16267907625) (lf 6906326220285964) (lf 16267907625) (lf 16267907625))) (node (node (lf 27022135941) (lf 15419373043728) (lf 27022135941) (lf 27022135941)) (node (lf 10492233332311050) (lf 12390744746014) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 13040392721) (lf 16385203297294) (lf 13040392721) (lf 13040392721)) (node (lf 16808995413) (lf 22027460644) (lf 16808995413) (lf 16808995413))) (node (node (lf 74257) (lf 52528712) (lf 74257) (lf 74257)) (node (lf 8201194005) (lf 44103720) (lf 8201194005) (lf 8201194005)) (node (lf 23374361) (lf 16385209588774) (lf 23374361) (lf 23374361)) (node (lf 6849877879488034876) (lf 26324531256) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 40185479) (lf 26881331216) (lf 40185479) (lf 40185479)) (node (lf 66942647) (lf 47773750) (lf 66942647) (lf 66942647)) (node (lf 59093713) (lf 31730751548) (lf 59093713) (lf 59093713)) (lf 208165))) (node (node (node (lf 9703941) (lf 220075) (lf 9703941) (lf 9703941)) (node (lf 85543) (lf 27400363036) (lf 85543) (lf 85543)) (node (lf 28105348749) (lf 14311926571016) (lf 28105348749) (lf 28105348749)) (node (lf 17073763356840) (lf 8388193027661836) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 19682827) (lf 27431573532) (lf 19682827) (lf 19682827)) (node (lf 6589011471) (lf 41482270) (lf 6589011471) (lf 6589011471)) (node (lf 15421267873936) (lf 14526155098132) (lf 15421267873936) (lf 15421267873936)) (node (lf 17075377121460) (lf 16377276037156) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 19499129481) (lf 34142485628) (lf 19499129481) (lf 19499129481)) (node (lf 7664848407) (lf 52465710) (lf 7664848407) (lf 7664848407)) (node (lf 47691) (lf 15972893773866) (lf 47691) (lf 47691)) (node (lf 199555) (lf 16386939738172) (lf 199555) (lf 199555))) (node (node (lf 9857679021582344) (lf 12527360030744) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8036632798268098) (lf 15418159841338) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117411) (lf 16386969361516) (lf 117411) (lf 117411)) (lf 203057))) (node (node (node (lf 51718789) (lf 209261) (lf 51718789) (lf 51718789)) (node (lf 7661178405) (lf 17479207775260) (lf 7661178405) (lf 7661178405)) (node (lf 8317833031813260) (lf 29967278092) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 8812479994762410) (lf 14312731080718) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9434636550935556) (lf 26216520744) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 20897309675536) (lf 12392086923304) (lf 20897309675536) (lf 20897309675536)) (node (lf 32941386437) (lf 28362960932) (lf 32941386437) (lf 32941386437)) (node (lf 16271594041) (lf 15965226039334) (lf 16271594041) (lf 16271594041))) (node (node (lf 40709779) (lf 21244165136) (lf 40709779) (lf 40709779)) (node (lf 16255315481) (lf 7894105354957876) (lf 16255315481) (lf 16255315481)) (node (lf 108235) (lf 29981968432) (lf 108235) (lf 108235)) (lf 204045)) (node (node (lf 12803069781130) (lf 22588444696) (lf 12803069781130) (lf 12803069781130)) (node (lf 14114132549) (lf 28507678796) (lf 14114132549) (lf 14114132549)) (node (lf 28625477) (lf 11288263542792) (lf 28625477) (lf 28625477)) (lf 202041))) (node (node (node (lf 70153) (lf 211867) (lf 70153) (lf 70153)) (node (lf 14107828777) (lf 33318563868) (lf 14107828777) (lf 14107828777)) (node (lf 32132931215) (lf 14522663851022) (lf 32132931215) (lf 32132931215)) (node (lf 34288293583) (lf 19878928404) (lf 34288293583) (lf 34288293583))) (node (node (lf 6316368399) (lf 47737891) (lf 6316368399) (lf 6316368399)) (node (lf 92725) (lf 27424495656) (lf 92725) (lf 92725)) (node (lf 114393) (lf 29974093862) (lf 114393) (lf 114393)) (node (lf 33355323) (lf 15757360) (lf 33355323) (lf 33355323))) (node (node (lf 28635900563) (lf 15412515331088) (lf 28635900563) (lf 28635900563)) (node (lf 49108635) (lf 17066621988916) (lf 49108635) (lf 49108635)) (node (lf 59095765) (lf 55343160) (lf 59095765) (lf 59095765)) (lf 212253)) (node (node (lf 81551) (lf 12802256303128) (lf 81551) (lf 81551)) (node (lf 29180138121) (lf 33341632596) (lf 29180138121) (lf 29180138121)) (node (lf 29151847) (lf 18269368328) (lf 29151847) (lf 29151847)) (lf 202053)))) (node (node (node (node (lf 71303) (lf 221527) (lf 71303) (lf 71303)) (node (lf 10277415441155076) (lf 14041341775900) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 10891859469) (lf 15346490689544) (lf 10891859469) (lf 10891859469)) (node (lf 12674634408824872) (lf 11426239368204) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 27022144137) (lf 13421544225816) (lf 27022144137) (lf 27022144137)) (node (lf 61691531) (lf 7471889933956126) (lf 61691531) (lf 61691531)) (node (lf 28105874065) (lf 14522128550932) (lf 28105874065) (lf 28105874065)) (node (lf 6705727369736931380) (lf 7330603494040612) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 6581132809) (lf 27431598156) (lf 6581132809) (lf 6581132809)) (node (lf 5552520258781471764) (lf 17477328762920) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 31765065) (lf 29975142442) (lf 31765065) (lf 31765065)) (node (lf 13449173917031518) (lf 31972685880) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 41758343) (lf 28491950096) (lf 41758343) (lf 41758343)) (node (lf 101059) (lf 7895068232945722) (lf 101059) (lf 101059)) (node (lf 58981) (lf 32804497468) (lf 58981) (lf 58981)) (lf 204071))) (node (node (node (lf 18094597) (lf 202083) (lf 18094597) (lf 18094597)) (node (lf 5299825134215644166) (lf 32529436) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 29717011141) (lf 15971274248200) (lf 29717011141) (lf 29717011141)) (node (lf 28628555) (lf 11426504657934) (lf 28628555) (lf 28628555))) (node (node (lf 53287563) (lf 51181596) (lf 53287563) (lf 53287563)) (node (lf 14911036943) (lf 12804386479144) (lf 14911036943) (lf 14911036943)) (node (lf 108227) (lf 16246155302932) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 12254360133670) (lf 31780407) (lf 31780407))) (node (node (lf 28089589385) (lf 20438855696) (lf 28089589385) (lf 28089589385)) (node (lf 10915271776422934) (lf 27681397806) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 42523) (lf 16385210637354) (lf 42523) (lf 42523)) (lf 205711)) (node (node (lf 40184457) (lf 17475181230104) (lf 40184457) (lf 40184457)) (node (lf 8036632797480068) (lf 17067427295290) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124651) (lf 5850382196022280) (lf 124651) (lf 124651)) (lf 197939))) (node (node (node (lf 3936775) (lf 209263) (lf 3936775) (lf 3936775)) (node (lf 6587436553) (lf 52465692) (lf 6587436553) (lf 6587436553)) (node (lf 106063) (lf 29967284236) (lf 106063) (lf 106063)) (node (lf 25030561158220) (lf 8388193296097294) (lf 25030561158220) (lf 25030561158220))) (node (node (lf 38083211) (lf 26220194862) (lf 38083211) (lf 38083211)) (node (lf 15450531347) (lf 24471694376) (lf 15450531347) (lf 15450531347)) (node (lf 7755433910044820) (lf 14526159292452) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31773241) (lf 22832767018) (lf 31773241) (lf 31773241))) (node (node (lf 76309) (lf 7048438636105744) (lf 76309) (lf 76309)) (node (lf 10981448363298840) (lf 13768087081012) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 104091) (lf 31733897264) (lf 104091) (lf 104091)) (lf 206095)) (node (node (lf 9996488740972556) (lf 39869464) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 14114132489) (lf 33339535436) (lf 14114132489) (lf 14114132489)) (node (lf 26511909) (lf 11425701448712) (lf 26511909) (lf 26511909)) (lf 217403))) (node (node (node (lf 9804456457) (lf 221567) (lf 9804456457) (lf 9804456457)) (node (lf 31317118629) (lf 6555859302240286) (lf 31317118629) (lf 31317118629)) (node (lf 8389164252632206) (lf 14523737596942) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32139496654) (lf 7330601346556948) (lf 32139496654) (lf 32139496654))) (node (node (lf 10611334663) (lf 26220230710) (lf 10611334663) (lf 10611334663)) (node (lf 15718443571) (lf 27692932136) (lf 15718443571) (lf 15718443571)) (node (lf 108231) (lf 22301931558) (lf 108231) (lf 108231)) (node (lf 65922747) (lf 27938289712) (lf 65922747) (lf 65922747))) (node (node (lf 12389946041476) (lf 6556682056919056) (lf 12389946041476) (lf 12389946041476)) (node (lf 16793237045) (lf 7894105623393334) (lf 16793237045) (lf 16793237045)) (node (lf 114271) (lf 31197024312) (lf 114271) (lf 114271)) (lf 220445)) (node (node (lf 81553) (lf 28494047256) (lf 81553) (lf 81553)) (node (lf 7614145052117128) (lf 33344778336) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29150759) (lf 15961199507464) (lf 29150759) (lf 29150759)) (lf 213321))))) (node (node (node (node (node (lf 34309) (lf 216397) (lf 34309) (lf 34309)) (node (lf 115345) (lf 34131213336) (lf 115345) (lf 115345)) (node (lf 104011) (lf 65075320) (lf 104011) (lf 104011)) (node (lf 64872167) (lf 8177086256685064) (lf 64872167) (lf 64872167))) (node (node (lf 4758337232222555140) (lf 13421542128656) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15965644998792) (lf 11566111019038) (lf 15965644998792) (lf 15965644998792)) (node (lf 13040393805) (lf 19083851790) (lf 13040393805) (lf 13040393805)) (node (lf 64875251) (lf 16787446986772) (lf 64875251) (lf 64875251))) (node (node (lf 27821153927) (lf 15419384053818) (lf 27821153927) (lf 27821153927)) (node (lf 15717393957) (lf 14591110195240) (lf 15717393957) (lf 15717393957)) (node (lf 114327) (lf 14527770435622) (lf 114327) (lf 114327)) (node (lf 16809519677) (lf 23906512946) (lf 16809519677) (lf 16809519677))) (node (node (lf 77335) (lf 24465402896) (lf 77335) (lf 77335)) (node (lf 21732013664284) (lf 27428165686) (lf 21732013664284) (lf 21732013664284)) (node (lf 115423) (lf 32804497464) (lf 115423) (lf 115423)) (lf 218399))) (node (node (node (lf 99979) (lf 221531) (lf 99979) (lf 99979)) (node (lf 47534757) (lf 17065010286620) (lf 47534757) (lf 47534757)) (node (lf 14649952781) (lf 29966229512) (lf 14649952781) (lf 14649952781)) (node (lf 33481411273) (lf 18806239244) (lf 33481411273) (lf 33481411273))) (node (node (lf 7048439728771718) (lf 14044985595928) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 62212749) (lf 27421874206) (lf 62212749) (lf 62212749)) (node (lf 30253882001) (lf 29969375252) (lf 30253882001) (lf 30253882001)) (node (lf 33484564149) (lf 15964957601828) (lf 33484564149) (lf 33484564149))) (node (node (lf 10884489741) (lf 58820192) (lf 10884489741) (lf 10884489741)) (node (lf 24340154516) (lf 24191723566) (lf 24340154516) (lf 24340154516)) (node (lf 65385173) (lf 28364535850) (lf 65385173) (lf 65385173)) (node (lf 33356409) (lf 16381571008572) (lf 33356409) (lf 33356409))) (node (node (lf 7656975881) (lf 34129116176) (lf 7656975881) (lf 7656975881)) (node (lf 5840188786643076100) (lf 8739768047278138) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 54851) (lf 16385220598864) (lf 54851) (lf 54851)) (lf 203051))) (node (node (node (lf 39129733) (lf 207209) (lf 39129733) (lf 39129733)) (node (lf 12529537205382) (lf 47212572) (lf 12529537205382) (lf 12529537205382)) (node (lf 31864494733) (lf 16385201724424) (lf 31864494733) (lf 31864494733)) (node (lf 62248651) (lf 19074670606) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 14044987168798) (lf 53302923) (lf 53302923)) (node (lf 10628985224973326) (lf 22581107752) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 15727897109) (lf 16797521733652) (lf 15727897109) (lf 15727897109)) (node (lf 65400503) (lf 16377544466470) (lf 65400503) (lf 65400503))) (node (node (lf 54862473) (lf 14175560022032) (lf 54862473) (lf 54862473)) (node (lf 64843431) (lf 63534) (lf 64843431) (lf 64843431)) (node (lf 113363) (lf 55341104) (lf 113363) (lf 113363)) (lf 198921)) (node (node (lf 8141339) (lf 10878110940184) (lf 8141339) (lf 8141339)) (node (lf 52792967) (lf 30117249096) (lf 52792967) (lf 52792967)) (node (lf 8530729332999330) (lf 9776435043336) (lf 8530729332999330) (lf 8530729332999330)) (lf 219445))) (node (node (node (lf 43848327) (lf 209269) (lf 43848327) (lf 43848327)) (node (lf 7663276581) (lf 55617564) (lf 7663276581) (lf 7663276581)) (node (lf 6020121941324106766) (lf 16797519636492) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31871060172) (lf 8596276678510612) (lf 31871060172) (lf 31871060172))) (node (node (lf 53813901) (lf 14594748753972) (lf 53813901) (lf 53813901)) (node (lf 25146780339) (lf 7894103744345128) (lf 25146780339) (lf 25146780339)) (node (lf 61017) (lf 16246159497252) (lf 61017) (lf 61017)) (node (lf 33484826840) (lf 15965762910250) (lf 33484826840) (lf 33484826840))) (node (node (lf 11416119813) (lf 22586347536) (lf 11416119813) (lf 11416119813)) (node (lf 8202769947) (lf 28501387316) (lf 8202769947) (lf 8202769947)) (node (lf 25475613) (lf 29977243698) (lf 25475613) (lf 25475613)) (lf 202005)) (node (node (lf 81439) (lf 8738114216421400) (lf 81439) (lf 81439)) (node (lf 31327621831) (lf 28508203086) (lf 31327621831) (lf 31327621831)) (node (lf 64346853) (lf 7330049980126216) (lf 64346853) (lf 64346853)) (lf 203069)))) (node (node (node (node (lf 34323) (lf 221519) (lf 34323) (lf 34323)) (node (lf 22051) (lf 12528165338140) (lf 22051) (lf 22051)) (node (lf 61709003) (lf 28355640840) (lf 61709003) (lf 61709003)) (node (lf 60657319) (lf 9776971914252) (lf 60657319) (lf 60657319))) (node (node (lf 22722974343) (lf 13425300239376) (lf 22722974343) (lf 22722974343)) (node (lf 14376785419) (lf 21238930462) (lf 14376785419) (lf 14376785419)) (node (lf 13040393745) (lf 15972886433806) (lf 13040393745) (lf 13040393745)) (node (lf 8813030826419378) (lf 11429460593700) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14177456430730) (lf 17480968371258) (lf 14177456430730) (lf 14177456430730)) (node (lf 7664323093) (lf 15415743922216) (lf 7664323093) (lf 7664323093)) (node (lf 25473621) (lf 16246160021542) (lf 25473621) (lf 25473621)) (node (lf 32815677) (lf 15966836652082) (lf 32815677) (lf 32815677))) (node (node (lf 14430743) (lf 25002275856) (lf 14430743) (lf 14430743)) (node (lf 93855) (lf 30112530486) (lf 93855) (lf 93855)) (node (lf 115297) (lf 28374507580) (lf 115297) (lf 115297)) (lf 202021))) (node (node (node (lf 68101) (lf 215393) (lf 68101) (lf 68101)) (node (lf 47532677) (lf 24441805852) (lf 47532677) (lf 47532677)) (node (lf 5984586550283110412) (lf 28355622920) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17073763371208) (lf 15961736378380) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 11278859) (lf 26212366360) (lf 11278859) (lf 11278859)) (node (lf 61953164) (lf 30106239006) (lf 61953164) (lf 61953164)) (node (lf 14390073069712) (lf 29969379348) (lf 14390073069712) (lf 14390073069712)) (node (lf 32943483573) (lf 14315683870756) (lf 32943483573) (lf 32943483573))) (node (node (lf 9575653213215756) (lf 83580) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32796657812) (lf 48788526) (lf 32796657812) (lf 32796657812)) (node (lf 65385161) (lf 14527771484202) (lf 65385161) (lf 65385161)) (node (lf 51572701304) (lf 16248963387452) (lf 51572701304) (lf 51572701304))) (node (node (lf 9857679021583380) (lf 11565283686424) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 28641168005) (lf 14181209250874) (lf 28641168005) (lf 28641168005)) (node (lf 120549) (lf 16386432490600) (lf 120549) (lf 120549)) (lf 216367))) (node (node (node (lf 43326085) (lf 203117) (lf 43326085) (lf 43326085)) (node (lf 15829951136902) (lf 15417615608860) (lf 15829951136902) (lf 15829951136902)) (node (lf 31867640461) (lf 15346760174604) (lf 31867640461) (lf 31867640461)) (node (lf 62772907) (lf 19074674702) (lf 62772907) (lf 62772907))) (node (node (lf 3896777221) (lf 51199006) (lf 3896777221) (lf 3896777221)) (node (lf 40815057960) (lf 7893691427481640) (lf 40815057960) (lf 40815057960)) (node (lf 6128983214411523092) (lf 15347303339044) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973367) (lf 16789862903846) (lf 66973367) (lf 66973367))) (node (node (lf 39660179) (lf 10877016751120) (lf 39660179) (lf 39660179)) (node (lf 16255315509) (lf 6556824327711796) (lf 16255315509) (lf 16255315509)) (node (lf 114379) (lf 24934448) (lf 114379) (lf 114379)) (lf 198925)) (node (node (lf 15482395) (lf 7189177199251480) (lf 15482395) (lf 15482395)) (node (lf 102985) (lf 17069306343496) (lf 102985) (lf 102985)) (node (lf 27576901) (lf 5851894024521736) (lf 27576901) (lf 27576901)) (lf 219447))) (node (node (node (lf 52240007) (lf 201607) (lf 52240007) (lf 52240007)) (node (lf 14107824677) (lf 65073180) (lf 14107824677) (lf 14107824677)) (node (lf 28105873039) (lf 15346492262414) (lf 28105873039) (lf 28105873039)) (node (lf 12886153764588622) (lf 11702189970452) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 10607664651) (lf 14594749278262) (lf 10607664651) (lf 10607664651)) (node (lf 8527149196461202) (lf 7895065817026600) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 60951) (lf 14522670142502) (lf 60951) (lf 60951)) (node (lf 128635) (lf 23905461296) (lf 128635) (lf 128635))) (node (node (lf 4974933053048890372) (lf 12388846820368) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 49112747) (lf 33333243956) (lf 49112747) (lf 49112747)) (node (lf 32815693) (lf 15971285258290) (lf 32815693) (lf 32815693)) (lf 213273)) (node (node (lf 19666394950670) (lf 7894101596861464) (lf 19666394950670) (lf 19666394950670)) (node (lf 31329718981) (lf 34145369166) (lf 31329718981) (lf 31329718981)) (node (lf 64342693) (lf 15961199501320) (lf 64342693) (lf 64342693)) (lf 222127)))) (node (node (node (node (lf 75397) (lf 218453) (lf 75397) (lf 75397)) (node (lf 87715) (lf 22560657436) (lf 87715) (lf 87715)) (node (lf 8247326714725514) (lf 15343537888264) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12674634408839240) (lf 7328538688497676) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 22722978441) (lf 51191824) (lf 22722978441) (lf 22722978441)) (node (lf 10492234942923786) (lf 6556821374921758) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 13040390673) (lf 16797520160782) (lf 13040390673) (lf 13040390673)) (node (lf 16808995381) (lf 15964957597732) (lf 16808995381) (lf 16808995381))) (node (node (lf 2285640201) (lf 14595952257100) (lf 2285640201) (lf 2285640201)) (node (lf 15719492133) (lf 34135407656) (lf 15719492133) (lf 15719492133)) (node (lf 25473609) (lf 16795915839526) (lf 25473609) (lf 25473609)) (node (lf 130687) (lf 27938289720) (lf 130687) (lf 130687))) (node (node (lf 48050839) (lf 27418204176) (lf 48050839) (lf 48050839)) (node (lf 34140155038) (lf 34139077686) (lf 34140155038) (lf 34140155038)) (node (lf 15491736383696) (lf 31733897276) (lf 15491736383696) (lf 15491736383696)) (lf 197927))) (node (node (node (lf 18092549) (lf 221537) (lf 18092549) (lf 18092549)) (node (lf 7394316839) (lf 27669322780) (lf 7394316839) (lf 7394316839)) (node (lf 31863445189) (lf 14527762571272) (lf 31863445189) (lf 31863445189)) (node (lf 17073762832552) (lf 6273007786403854) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 37558923) (lf 30115938332) (lf 37558923) (lf 37558923)) (node (lf 14911036971) (lf 34132786206) (lf 14911036971) (lf 14911036971)) (node (lf 108115) (lf 14527765717012) (lf 108115) (lf 108115)) (node (lf 16868812368052) (lf 16789594470436) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 38084237) (lf 10464695169040) (lf 38084237) (lf 38084237)) (node (lf 10911011033336854) (lf 53516334) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 63069) (lf 16246161070122) (lf 63069) (lf 63069)) (node (lf 201607) (lf 16799526607932) (lf 201607) (lf 201607))) (node (node (lf 40185493) (lf 14588952197144) (lf 40185493) (lf 40185493)) (node (lf 7473132551373956) (lf 33334816826) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120551) (lf 16799286225004) (lf 120551) (lf 120551)) (lf 204081))) (node (node (node (lf 51726981) (lf 197999) (lf 51726981) (lf 51726981)) (node (lf 5513169417) (lf 15418152481820) (lf 5513169417) (lf 5513169417)) (node (lf 8318658068976780) (lf 15348370793484) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 121453) (lf 15962004813838) (lf 121453) (lf 121453))) (node (node (lf 9434638162336266) (lf 13424769657896) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 40815054864) (lf 8949222598010920) (lf 40815054864) (lf 40815054864)) (node (lf 32941386389) (lf 29973573668) (lf 32941386389) (lf 32941386389)) (node (lf 31779433) (lf 16240104994854) (lf 31779433) (lf 31779433))) (node (node (lf 47001235) (lf 10877037198352) (lf 47001235) (lf 47001235)) (node (lf 7664325145) (lf 25011713076) (lf 7664325145) (lf 7664325145)) (node (lf 128723) (lf 28374507568) (lf 128723) (lf 128723)) (lf 206093)) (node (node (lf 8194897421) (lf 11565305712664) (lf 8194897421) (lf 8194897421)) (node (lf 10890807817) (lf 14595942033484) (lf 10890807817) (lf 10890807817)) (node (lf 28625445) (lf 7329637663262728) (lf 28625445) (lf 28625445)) (lf 205113))) (node (node (node (lf 3359904263) (lf 213375) (lf 3359904263) (lf 3359904263)) (node (lf 14105727497) (lf 34124396572) (lf 14105727497) (lf 14105727497)) (node (lf 32132402831) (lf 15347297571854) (lf 32132402831) (lf 32132402831)) (node (lf 34288291535) (lf 19879976980) (lf 34288291535) (lf 34288291535))) (node (node (lf 10611335695) (lf 47793718) (lf 10611335695) (lf 10611335695)) (node (lf 8202250803) (lf 14041354377256) (lf 8202250803) (lf 8202250803)) (node (lf 111303) (lf 14523743888422) (lf 111303) (lf 111303)) (node (lf 66975475) (lf 31165804592) (lf 66975475) (lf 66975475))) (node (node (lf 28628560517) (lf 37772304) (lf 28628560517) (lf 28628560517)) (node (lf 65894059) (lf 7049680686969910) (lf 65894059) (lf 65894059)) (node (lf 59095757) (lf 58488888) (lf 59095757) (lf 59095757)) (lf 215325)) (node (node (lf 41760399) (lf 26883428376) (lf 41760399) (lf 41760399)) (node (lf 31327621769) (lf 55638100) (lf 31327621769) (lf 31327621769)) (node (lf 27577895) (lf 14311925772296) (lf 27577895) (lf 27577895)) (lf 204101)))) (node (node (node (node (lf 75399) (lf 210267) (lf 75399) (lf 75399)) (node (lf 10280715587439138) (lf 14178781253660) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 10354461197) (lf 14522125405192) (lf 10354461197) (lf 10354461197)) (node (lf 12674634408300584) (lf 11701117277196) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 5921439234722948) (lf 12528862129176) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16105366963338) (lf 7894102402167838) (lf 16105366963338) (lf 16105366963338)) (node (lf 30253883081) (lf 15346762271764) (lf 30253883081) (lf 30253883081)) (node (lf 6705586425683814452) (lf 8386134664569892) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 10876100105) (lf 54101582) (lf 10876100105) (lf 10876100105)) (node (lf 24340417173) (lf 12531118139438) (lf 24340417173) (lf 24340417173)) (node (lf 23368217) (lf 14523744937002) (lf 23368217) (lf 23368217)) (node (lf 66975479) (lf 32779565112) (lf 66975479) (lf 66975479))) (node (node (lf 48053911) (lf 30102568976) (lf 48053911) (lf 48053911)) (node (lf 102083) (lf 26892341306) (lf 102083) (lf 102083)) (node (lf 51747) (lf 32807643196) (lf 51747) (lf 51747)) (lf 207143))) (node (node (node (lf 9710085) (lf 209251) (lf 9710085) (lf 9710085)) (node (lf 5299825683971458054) (lf 34124356636) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31864494789) (lf 15972884860936) (lf 31864494789) (lf 31864494789)) (node (lf 28628523) (lf 11426507803662) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 11566088996382) (lf 40705675) (lf 40705675)) (node (lf 6319525391) (lf 14041341778984) (lf 6319525391) (lf 6319525391)) (node (lf 124627) (lf 16247765915668) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 22294847526) (lf 33353271) (lf 33353271))) (node (node (lf 54862479) (lf 10464720334864) (lf 54862479) (lf 54862479)) (node (lf 48064167) (lf 55617582) (lf 48064167) (lf 48064167)) (node (lf 38427) (lf 16795916888106) (lf 38427) (lf 38427)) (lf 206083)) (node (node (lf 56963733) (lf 10878090492952) (lf 56963733) (lf 56963733)) (node (lf 101959) (lf 17479744682042) (lf 101959) (lf 101959)) (node (lf 120515) (lf 5991119685426184) (lf 120515) (lf 120515)) (lf 199987))) (node (node (node (lf 10228231) (lf 218023) (lf 10228231) (lf 10228231)) (node (lf 14105727527) (lf 26876088348) (lf 14105727527) (lf 14105727527)) (node (lf 14919441935) (lf 15350786721804) (lf 14919441935) (lf 14919441935)) (node (lf 12815647313021004) (lf 11289873106964) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27552717451) (lf 83502) (lf 27552717451) (lf 27552717451)) (node (lf 5514450355327091730) (lf 12529525877800) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8600134121530516) (lf 15350793013284) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33485089513) (lf 12254899627050) (lf 33485089513) (lf 33485089513))) (node (node (lf 11416119827) (lf 7189176125509648) (lf 11416119827) (lf 11416119827)) (node (lf 10985778093516840) (lf 27427641396) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 8811378329097370) (lf 31999188016) (lf 8811378329097370) (lf 8811378329097370)) (lf 208143)) (node (node (lf 9998687764228108) (lf 17062862806040) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5911824443228325896) (lf 53540940) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62247653) (lf 11425702497288) (lf 62247653) (lf 62247653)) (lf 219451))) (node (node (node (lf 9808650761) (lf 203137) (lf 9808650761) (lf 9808650761)) (node (lf 31317118601) (lf 7259546749259806) (lf 31317118601) (lf 31317118601)) (node (lf 8389164252630158) (lf 28357193742) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34154075342) (lf 19879981076) (lf 34154075342) (lf 34154075342))) (node (node (lf 10615537167) (lf 13770116599866) (lf 10615537167) (lf 10615537167)) (node (lf 8201201189) (lf 14178793331752) (lf 8201201189) (lf 8201201189)) (node (lf 126675) (lf 28363487270) (lf 126675) (lf 126675)) (node (lf 65918651) (lf 31165806640) (lf 65918651) (lf 65918651))) (node (node (lf 14588969297028) (lf 7049263269832720) (lf 14588969297028) (lf 14588969297028)) (node (lf 16793237021) (lf 25012237366) (lf 16793237021) (lf 16793237021)) (node (lf 49759) (lf 31730751544) (lf 49759) (lf 49759)) (lf 210207)) (node (node (lf 115359) (lf 30104666136) (lf 115359) (lf 115359)) (node (lf 8177095005538440) (lf 58783840) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62771943) (lf 16236078462984) (lf 62771943) (lf 62771943)) (lf 214345))))) (node (node (node (node (node (lf 5639) (lf 210255) (lf 5639) (lf 5639)) (node (lf 30106267792) (lf 17062863892504) (lf 30106267792) (lf 30106267792)) (node (lf 20748875) (lf 34156379256) (lf 20748875) (lf 20748875)) (node (lf 62770887) (lf 8317823746088968) (lf 62770887) (lf 62770887))) (node (node (lf 4758337233296296964) (lf 11564209948176) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31182900360) (lf 8948396622106654) (lf 31182900360) (lf 31182900360)) (node (lf 10892384785) (lf 29967808526) (lf 10892384785) (lf 10892384785)) (node (lf 65923827) (lf 8388194101403668) (lf 65923827) (lf 65923827))) (node (node (lf 10877042234502) (lf 48842298) (lf 10877042234502) (lf 10877042234502)) (node (lf 8202250789) (lf 8951421621282856) (lf 8202250789) (lf 8202250789)) (node (lf 126663) (lf 15352404156454) (lf 126663) (lf 126663)) (node (lf 32828013) (lf 14317562916914) (lf 32828013) (lf 32828013))) (node (node (lf 6565395) (lf 8738250581634064) (lf 6565395) (lf 6565395)) (node (lf 95927) (lf 14043233425462) (lf 95927) (lf 95927)) (node (lf 114383) (lf 32807643192) (lf 114383) (lf 114383)) (lf 220447))) (node (node (node (lf 83603) (lf 207763) (lf 83603) (lf 83603)) (node (lf 44386949) (lf 22581104668) (lf 44386949) (lf 44386949)) (node (lf 5984022775292528652) (lf 14523736024072) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33481411241) (lf 14312462643212) (lf 33481411241) (lf 33481411241))) (node (node (lf 7048439728771716) (lf 14594741413912) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 44648588) (lf 27690310686) (lf 44648588) (lf 44648588)) (node (lf 30253879953) (lf 14523739169812) (lf 30253879953) (lf 30253879953)) (node (lf 33484557013) (lf 16377276035108) (lf 33484557013) (lf 33484557013))) (node (node (lf 10884489737) (lf 30107564128) (lf 10884489737) (lf 10884489737)) (node (lf 32796664996) (lf 12806265531438) (lf 32796664996) (lf 32796664996)) (node (lf 56994457) (lf 29975148586) (lf 56994457) (lf 56994457)) (node (lf 33356385) (lf 15970863194172) (lf 33356385) (lf 33356385))) (node (node (lf 7656974857) (lf 17061790150672) (lf 7656974857) (lf 7656974857)) (node (lf 5840189336398889988) (lf 14043770296378) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 58947) (lf 16248990390376) (lf 58947) (lf 58947)) (lf 204075))) (node (node (node (lf 43324037) (lf 209257) (lf 43324037) (lf 43324037)) (node (lf 15829951401634) (lf 24191723548) (lf 15829951401634) (lf 15829951401634)) (node (lf 31867640517) (lf 15343538936844) (lf 31867640517) (lf 31867640517)) (node (lf 62248619) (lf 16374323240974) (lf 62248619) (lf 62248619))) (node (node (lf 7118946179815563) (lf 14177439090206) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10633245968059406) (lf 17477328722984) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 15725791765) (lf 14522132745252) (lf 15725791765) (lf 15725791765)) (node (lf 66973427) (lf 12254361707558) (lf 66973427) (lf 66973427))) (node (node (lf 14313150027912) (lf 37763088) (lf 14313150027912) (lf 14313150027912)) (node (lf 16929599868054) (lf 66649134) (lf 16929599868054) (lf 16929599868054)) (node (lf 113355) (lf 58486832) (lf 113355) (lf 113355)) (lf 201993)) (node (node (lf 7616019) (lf 11565285265432) (lf 7616019) (lf 7616019)) (node (lf 60661447) (lf 33338486856) (lf 60661447) (lf 60661447)) (node (lf 117349) (lf 7328125834763272) (lf 117349) (lf 117349)) (lf 210231))) (node (node (node (lf 52236935) (lf 203659) (lf 52236935) (lf 52236935)) (node (lf 6587435529) (lf 28486707228) (lf 6587435529) (lf 6587435529)) (node (lf 6020685853485732878) (lf 14519711049742) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122479) (lf 5992770563492884) (lf 122479) (lf 122479))) (node (node (lf 14038137640068) (lf 47269428) (lf 14038137640068) (lf 14038137640068)) (node (lf 24609384083) (lf 25008567336) (lf 24609384083) (lf 24609384083)) (node (lf 45591) (lf 16247770109988) (lf 45591) (lf 45591)) (node (lf 17144231350488) (lf 16240641865770) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 11422415381) (lf 8737288508952592) (lf 11422415381) (lf 11422415381)) (node (lf 16524801579) (lf 30112006196) (lf 16524801579) (lf 16524801579)) (node (lf 24422989) (lf 28366633010) (lf 24422989) (lf 24422989)) (lf 205077)) (node (node (lf 10069194215795726) (lf 12389939439640) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 31325523593) (lf 14596210468942) (lf 31325523593) (lf 31325523593)) (node (lf 62245573) (lf 18268315656) (lf 62245573) (lf 62245573)) (lf 205117)))) (node (node (node (node (lf 4650039322884967428) (lf 211285) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 26147) (lf 41434140) (lf 26147) (lf 26147)) (node (lf 53843595) (lf 29969393172) (lf 53843595) (lf 53843595)) (node (lf 8671741968485542) (lf 5780426305054732) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022135943) (lf 13770105589776) (lf 27022135943) (lf 27022135943)) (node (lf 10488934797427722) (lf 24200636446) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 13040392777) (lf 16247764342798) (lf 13040392777) (lf 13040392777)) (node (lf 125557) (lf 8174203796737060) (lf 125557) (lf 125557))) (node (node (lf 14177456430726) (lf 14045667956808) (lf 14177456430726) (lf 14177456430726)) (node (lf 15718443557) (lf 8952246255009832) (lf 15718443557) (lf 15718443557)) (node (lf 23374409) (lf 16247770634278) (lf 23374409) (lf 23374409)) (node (lf 16807942717) (lf 16379155085362) (lf 16807942717) (lf 16807942717))) (node (node (lf 14433815) (lf 12801182561296) (lf 14433815) (lf 14433815)) (node (lf 130743) (lf 15417622970422) (lf 130743) (lf 130743)) (node (lf 12391577405141072) (lf 31193878588) (lf 12391577405141072) (lf 12391577405141072)) (lf 204069))) (node (node (node (lf 3412485) (lf 217441) (lf 3412485) (lf 3412485)) (node (lf 60123813) (lf 24979725340) (lf 60123813) (lf 60123813)) (node (lf 28105348805) (lf 29966235656) (lf 28105348805) (lf 28105348805)) (node (lf 17073763371176) (lf 16236615333900) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 19667467) (lf 26213891100) (lf 19667467) (lf 19667467)) (node (lf 61950092) (lf 15414401744926) (lf 61950092) (lf 61950092)) (node (lf 15421268400272) (lf 28358768660) (lf 15421268400272) (lf 15421268400272)) (node (lf 17075377129684) (lf 15964957603876) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9575653213215752) (lf 99964) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 93751) (lf 17067426214958) (lf 93751) (lf 93751)) (node (lf 56988313) (lf 15352405205034) (lf 56988313) (lf 56988313)) (node (lf 51572699232) (lf 16386402865212) (lf 51572699232) (lf 51572699232))) (node (node (lf 5047131659050690568) (lf 20413167640) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 30791801541) (lf 28502960186) (lf 30791801541) (lf 30791801541)) (node (lf 124645) (lf 16798746208360) (lf 124645) (lf 124645)) (lf 198961))) (node (node (node (lf 51714693) (lf 204141) (lf 51714693) (lf 51714693)) (node (lf 86569) (lf 47737884) (lf 86569) (lf 86569)) (node (lf 8318658068976836) (lf 14522663326732) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65918635) (lf 14312731078670) (lf 65918635) (lf 65918635))) (node (node (lf 10342375949) (lf 26213939230) (lf 10342375949) (lf 10342375949)) (node (lf 20897309675536) (lf 24203257896) (lf 20897309675536) (lf 20897309675536)) (node (lf 29719112389) (lf 29973569572) (lf 29719112389) (lf 29719112389)) (node (lf 64868023) (lf 13491315439654) (lf 64868023) (lf 64868023))) (node (node (lf 40708755) (lf 6344063994313744) (lf 40708755) (lf 40708755)) (node (lf 7664849433) (lf 24474840116) (lf 7664849433) (lf 7664849433)) (node (lf 128735) (lf 58488880) (lf 128735) (lf 128735)) (lf 199949)) (node (node (lf 49100435) (lf 7470652178059288) (lf 49100435) (lf 49100435)) (node (lf 10890808901) (lf 17481623730248) (lf 10890808901) (lf 10890808901)) (node (lf 27576869) (lf 11288260397064) (lf 27576869) (lf 27576869)) (lf 198969))) (node (node (node (lf 43855495) (lf 212349) (lf 43855495) (lf 43855495)) (node (lf 14103628297) (lf 63516) (lf 14103628297) (lf 14103628297)) (node (lf 32132931271) (lf 14522126978062) (lf 32132931271) (lf 32132931271)) (node (lf 12886153764588590) (lf 11702191019028) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 6312697351) (lf 15417633194038) (lf 6312697351) (lf 6312697351)) (node (lf 8527424074368146) (lf 26887622696) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 6165082517612825622) (lf 15347303863334) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33356411) (lf 23906509872) (lf 33356411) (lf 33356411))) (node (node (lf 4974933053049678340) (lf 12526286298128) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 49112731) (lf 47249460) (lf 49112731) (lf 49112731)) (node (lf 24418845) (lf 16246163167282) (lf 24418845) (lf 24418845)) (lf 214297)) (node (node (lf 41760399) (lf 25004373016) (lf 41760399) (lf 41760399)) (node (lf 31325522569) (lf 17070111649870) (lf 31325522569) (lf 31325522569)) (node (lf 60132005) (lf 12250336224264) (lf 60132005) (lf 60132005)) (lf 198981)))) (node (node (node (node (lf 83589) (lf 221525) (lf 83589) (lf 83589)) (node (lf 91811) (lf 12529507520540) (lf 91811) (lf 91811)) (node (lf 105037) (lf 14519709476872) (lf 105037) (lf 105037)) (node (lf 12674634408839208) (lf 11288800413708) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27017945737) (lf 26210269200) (lf 27017945737) (lf 27017945737)) (node (lf 49108619) (lf 24469072926) (lf 49108619) (lf 49108619)) (node (lf 28105874121) (lf 14521860114452) (lf 28105874121) (lf 28105874121)) (node (lf 16271059509) (lf 12254093272100) (lf 16271059509) (lf 16271059509))) (node (node (lf 6581132813) (lf 14595960645708) (lf 6581132813) (lf 6581132813)) (node (lf 15719492117) (lf 17065011376168) (lf 15719492117) (lf 15719492117)) (node (lf 31769177) (lf 16797526452262) (lf 31769177) (lf 31769177)) (node (lf 33355375) (lf 31165806648) (lf 33355375) (lf 33355375))) (node (node (lf 41758355) (lf 27686640656) (lf 41758355) (lf 41758355)) (node (lf 35395) (lf 17066890424374) (lf 35395) (lf 35395)) (node (lf 52837) (lf 31999188028) (lf 52837) (lf 52837)) (lf 200999))) (node (node (node (lf 5511685) (lf 197987) (lf 5511685) (lf 5511685)) (node (lf 5298136284355380230) (lf 28476202012) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 27567950477) (lf 14311929716744) (lf 27567950477) (lf 27567950477)) (node (lf 120427) (lf 10189557213198) (lf 120427) (lf 120427))) (node (node (lf 40704651) (lf 83484) (lf 40704651) (lf 40704651)) (node (lf 6589009423) (lf 17063669198878) (lf 6589009423) (lf 6589009423)) (node (lf 43603) (lf 15971277393940) (lf 43603) (lf 43603)) (node (lf 17075373451444) (lf 11704603792422) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 28089589389) (lf 5921439209238544) (lf 28089589389) (lf 28089589389)) (node (lf 10915271776429094) (lf 27412961326) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 47643) (lf 16247771682858) (lf 47643) (lf 47643)) (node (lf 201987) (lf 8601369972890704) (lf 201987) (lf 201987))) (node (node (lf 20574972553) (lf 39860248) (lf 20574972553) (lf 20574972553)) (node (lf 8036082504795268) (lf 48822330) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124647) (lf 9638996088840) (lf 124647) (lf 124647)) (lf 207153))) (node (node (node (lf 6907426824589445) (lf 201071) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14103629349) (lf 48788508) (lf 14103629349) (lf 14103629349)) (node (lf 8318657665534092) (lf 29967282188) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 25030561158244) (lf 16236883769358) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 9434638161548292) (lf 13770111881256) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 91699) (lf 6556822717099048) (lf 91699) (lf 91699)) (node (lf 32939281045) (lf 28362962980) (lf 32939281045) (lf 32939281045)) (node (lf 31779385) (lf 16377544472614) (lf 31779385) (lf 31779385))) (node (node (lf 47003283) (lf 11564211523600) (lf 47003283) (lf 47003283)) (node (lf 16255314457) (lf 12806014399540) (lf 16255314457) (lf 16255314457)) (node (lf 108187) (lf 29985120304) (lf 108187) (lf 108187)) (lf 208141)) (node (node (lf 8194894349) (lf 8948395816800280) (lf 8194894349) (lf 8194894349)) (node (lf 11964549641) (lf 30118297676) (lf 11964549641) (lf 11964549641)) (node (lf 30722629) (lf 8174062599686152) (lf 30722629) (lf 30722629)) (lf 208185))) (node (node (node (lf 3359904261) (lf 215423) (lf 3359904261) (lf 3359904261)) (node (lf 14107824649) (lf 11566090571806) (lf 14107824649) (lf 14107824649)) (node (lf 8389164252632262) (lf 28357189646) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17486886587598) (lf 15962810114068) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10615529999) (lf 47744566) (lf 10615529999) (lf 10615529999)) (node (lf 7664330277) (lf 8950871865464872) (lf 7664330277) (lf 7664330277)) (node (lf 126681) (lf 28363485222) (lf 126681) (lf 126681)) (node (lf 66975467) (lf 31703724080) (lf 66975467) (lf 66975467))) (node (node (lf 28635902613) (lf 17061789064208) (lf 28635902613) (lf 28635902613)) (node (lf 17205014647962) (lf 7190418176373814) (lf 17205014647962) (lf 17205014647962)) (node (lf 58043085) (lf 28371355704) (lf 58043085) (lf 58043085)) (lf 217373)) (node (node (lf 41758351) (lf 27420301336) (lf 41758351) (lf 41758351)) (node (lf 31329718921) (lf 34146942036) (lf 31329718921) (lf 31329718921)) (node (lf 31252071) (lf 13487288907784) (lf 31252071) (lf 31252071)) (lf 206149)))) (node (node (node (node (lf 83591) (lf 212315) (lf 83591) (lf 83591)) (node (lf 10280713976038404) (lf 14591099686940) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 14651005509) (lf 15346759126024) (lf 14651005509) (lf 14651005509)) (node (lf 33481412297) (lf 18806235148) (lf 33481412297) (lf 33481412297))) (node (node (lf 7047339141565572) (lf 13424765463576) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 44911245) (lf 25005945886) (lf 44911245) (lf 44911245)) (node (lf 28105872017) (lf 14522665423892) (lf 28105872017) (lf 28105872017)) (node (lf 6705727163172169780) (lf 8597240898675748) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 10884489743) (lf 15421668114516) (lf 10884489743) (lf 10884489743)) (node (lf 32930883237) (lf 12805997094958) (lf 32930883237) (lf 32930883237)) (node (lf 31765017) (lf 15348378657834) (lf 31765017) (lf 31765017)) (node (lf 66975471) (lf 14319978842172) (lf 66975471) (lf 66975471))) (node (node (lf 48049799) (lf 15412522696720) (lf 48049799) (lf 48049799)) (node (lf 104131) (lf 13768892387386) (lf 104131) (lf 104131)) (node (lf 54887) (lf 16247778498628) (lf 54887) (lf 54887)) (lf 208167))) (node (node (node (lf 18098693) (lf 199017) (lf 18098693) (lf 18098693)) (node (lf 5299825684776764422) (lf 12531118139420) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 28105345677) (lf 16246152157192) (lf 28105345677) (lf 28105345677)) (node (lf 29152811) (lf 8385307078052878) (lf 29152811) (lf 29152811))) (node (node (lf 44899979) (lf 21918931998) (lf 44899979) (lf 44899979)) (node (lf 14910510631) (lf 14178781256744) (lf 14910510631) (lf 14910510631)) (node (lf 108179) (lf 16383594257428) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 22295896102) (lf 65400563) (lf 65400563))) (node (node (lf 38083209) (lf 11564209944592) (lf 38083209) (lf 38083209)) (node (lf 48064151) (lf 58769454) (lf 48064151) (lf 48064151)) (node (lf 63003) (lf 16797527500842) (lf 63003) (lf 63003)) (lf 208131)) (node (node (lf 56963721) (lf 6555171302161432) (lf 56963721) (lf 56963721)) (node (lf 20746823) (lf 27432884296) (lf 20746823) (lf 20746823)) (node (lf 120483) (lf 9776431897608) (lf 120483) (lf 120483)) (lf 202035))) (node (node (node (lf 10231303) (lf 200053) (lf 10231303) (lf 10231303)) (node (lf 7661178377) (lf 53516316) (lf 7661178377) (lf 7661178377)) (node (lf 14918915599) (lf 15352397340684) (lf 14918915599) (lf 14918915599)) (node (lf 25030561155148) (lf 11289874155540) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 53811851) (lf 99886) (lf 53811851) (lf 53811851)) (node (lf 5516420955310679586) (lf 8949360036965416) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8599858840176788) (lf 15352403632164) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484559065) (lf 22832771114) (lf 33484559065) (lf 33484559065))) (node (node (lf 7121154581) (lf 7259544870211600) (lf 7121154581) (lf 7121154581)) (node (lf 10985778092986392) (lf 14042964990004) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 25475669) (lf 32002333744) (lf 25475669) (lf 25475669)) (lf 211217)) (node (node (lf 9998691925767188) (lf 20433624088) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 5912387943877872648) (lf 34144844876) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64344805) (lf 7329775102217224) (lf 64344805) (lf 64344805)) (lf 220475))) (node (node (node (lf 9808654857) (lf 205185) (lf 9808654857) (lf 9808654857)) (node (lf 31317117577) (lf 7470652983365662) (lf 31317117577) (lf 31317117577)) (node (lf 8389164117101710) (lf 29967806478) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34154073294) (lf 14313536385044) (lf 34154073294) (lf 34154073294))) (node (node (lf 4865508142411944966) (lf 14044994508858) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8201201173) (lf 8951009304419368) (lf 8201201173) (lf 8201201173)) (node (lf 108183) (lf 22305077286) (lf 108183) (lf 108183)) (node (lf 17488499299514) (lf 31703726128) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14592728181394) (lf 24196966416) (lf 14592728181394) (lf 14592728181394)) (node (lf 16793233949) (lf 12806282834998) (lf 16793233949) (lf 16793233949)) (node (lf 48719) (lf 31733897272) (lf 48719) (lf 48719)) (lf 213279)) (node (node (lf 78481) (lf 15413596438552) (lf 78481) (lf 78481)) (node (lf 8177644761352328) (lf 34150087776) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64869095) (lf 16373517940744) (lf 64869095) (lf 64869095)) (lf 206155))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b39f7e6fc94827059c0e3878ba20059b7279e9f2a6f8863a6e583ae1c2986e3f35f2b6fc94827059c0e3878ba279e8d067ca909a39c90c26195f2b5209c166fc9c0e3878ba232f46cf6fc94827059c0e3878ba20059b72701884a1b3986f39d909e32f50c72fe8c611b3dc060059b7270394827058ba26fc8e1e5909e7a1b39b9610880a2118863a6f88d06431986736b8d353a1cbfa317498b3fa90b243146cf21280761cb8e1e2e883ae263870a1d49f223f240176fc94827059e7a108809a14f854a6f29f9a703841a387964211880166e5863a6f886cb1b19f2a7d540176f59bf2026854a5209c167038e1e5908ba214f9bca31e841a7e6819261b98660058982263898a70187361dd882e32e90924258e6639a8f423d89f5614986ca1b381660588a8240e8e863af825616840176fc854a5209c167038e1e2e8853e6f28c7a1069f9a79e9fba32b90924268e6639c8f423b290c21498d4200180161ac82d57eed4827059bf27038e1e2e88c7a6f59fa732b9f9f1669f937ec9095590de7a6f58bc61179c0a139959d520dbf27e7854214f9b725209f925909e7a6f5864618f9b966fa9be20eb806e10782921c08fc23f18fca3998e6a39c8f763d88eca16e859a1a782d17e4c6c25209f9e150853e6f584227ee817e33f853a7048b6a7ef9bbe1058bf6590863e6fa9be212c9fa67e456436dc9c0e79e9f7e70188a621296417efc0d61245fbb6dc9e7a6f59b8e0a3822e05592da1919b960eb806e06885a27edce9e7ecd0da3d854837e79bd610894821b09fae6ef9faa12480360358cfe6e385767045faf6f5842215c856e7049b8e05f8cfd7eadbd61088b6a304853a704817e15d9b8d7e9c65e1989bbe7e8c48a12380362da8539520df9e14f9b722f6854279e84225208462191863e6e59bea6f883ae01b841e0a487023f08fc63f28e6639a8e723dd90823b285ba17182d219786622cd8b421a786a66ef8c2e1238c0670254836dc9c0e79e80aa11680a270188a66e5884a0eb94817e7df9a6f2841a2f69e7a6f584227e79c0e31e9bf21569fa20269f561188f423d2864618f8e6639c9b966fa9be23d790923df829216885ba171859a089865e1988b361399bbe32c9c0a20b8c0607380361255fa36f28bda10886c61569be2026863e1185f9f6f28bda1089bf27e786c21b19be218f9f1e00a84617e7c54a6dc9bf27e69bca1069e7a7e786467d19b957e6dbca6f58c6a1599f9a0359b8d7e7c54a6dc9bf26f2841a2f69e7a108846200880a26e59f467e6dbca6f5842231a856a1248c127045f671b19bf17d8cb767d7c71e33c5e7b6fc9e7a7dc50a73a090a579ede7a0a89f5d79edf6279e86c217984227d95f937e485997e5d0d63ca5f631798422106841e6f29be26fa9bf218486166e59c160a886da7c75f5f7d89b9579ede7a7d75f7f10880aa2f784617d7df7e17984222f684620289f5e6e55f933d984723ccce723cc5f7b3d5907b2d48e8241e5e7b79e9f736f89bea17a9bf1303c73a03688ea303879579edbea7d79b9617984227dc9e7a3449f7a7055f8f3d08e663d785997e2ccca7e1cc863228ab97dcdf726f29f767d58f423998f5e7e0c49e1669bd57dfdc166fa9f7b1859bf17ddc67a31a5f737d79b960a885e61089bf21b69f677c79f657dbc59a7dacf2a4358f5d7d9dc161859be97d8c6126fa5f5f7d79be97d5df561489b7231e854a7035f5f1849bf17d6c49e6f58c6a1665f57056851d7d4cf2e7d3d0da3d15f4b3018c5d16ec29216e4f8339d8f817d1c3ae05687021479f363f05f437cd8e997cfc73602a8bde1db5f3b1cd80aa2f787717cdd0d63d04f7b4368f797ccc41e00480b2170865e1255f2f7c388b33ca8e6641f8c2d229c8b22a388a53aad04e3aa5f2b3d08e663f087057c9cea27c8d0ce3f95f1f34485dd7c6d09a7c5d0ce3c6507739c90762d45f133d090d64245f0f10680be15e84757c2cebe7c1d0e63be5f032f08c59087c9de3c090d240c421b0868036087532f7c19f024ca89064cb5f074c9977e24397817c0c92224597a17becdaa7be5eff02e8bea11d5efb38398097bdc50e1408bc63165ef33448bbe3575eef05f8c8e14e5eeb3049ee73208d0131adbbe6f585626f24c6731a8b563195ee32c289722908a156ebc4ba1289bad7adcb0e7ad5edf1f687c62855edb3268cf56a8daa66a88a157b5c6da1788b7614e4dfb3248ced201cdfa37d8b891fec80627a87f97b4c73626b8bd61dd4c933258c922ae4c3b438902130dcc3a2cb8c357b3cad626583ba40990d23ba5ecb2b283ba2c79ec73b990e24155ec3203884d7afc2ee0e05ebb2c38782205892e23c5eb71e088f97acc7827abcb0a24e88f17aacb0a2508aea2ca4cff326853933eccfe2da8cf97a9c3627a8cefa4398ed57a7cf0a41990f17a6c3961bc86d17a5cc7a32b5e932ef8c597a3cb060e29e817a2c5b219c5e8728389ee04d87fd7a0c31e0f45e7f05b81762ae5e7b0a885d979dc41210f5e7302581cd) (ReplayFast.packedGroup 6 0x3325fb30358e6614484897d9dbea0059baa6f584ca08b87763c6859561adbea0059baa6f584ca7b487753c6dfb23c54e673018e651dddbf26fa80166ea9bd6132860e1dd4e6b1b09bea0059baa6f584ca10486da1b886de6f29bf218387763c490d63d08e6a704856a31f852139adbea0059baa6fc860e6f59bca13287763c690ce3f287063c490d63d0986a61c8e6a31b8c7a7039f667ddc89a1534e6b0059baa6f2842e104852a148816231a9f7639a5fff36c8c2d7fecdb630b5ff70618ab9701c42e7015ff32968a157fbca620e05c173458dc96e5dbea0059baa186861e6e586427055feb2128cb1190c42e1905fe72f58d6137dcc7e37d5fe331f858205885251ddc0166ea84121dd5fdf02f857a1049fde11d8b2e2cf843a7eb9fd57f7c4123ca8f2e43590da3c48f4610e8b327f5477710e9e7a10d8baa70587767035fdb08380d22854fcf42c8fcd7c7cbfa33c46430a886427c74fa31048b9e36d843a1ae8f164368fa17f5c16215e852537dc57e2fd8df57f4ce161c15fcf2b989b97f2c72e21287517f0c3e60835faf7cd8f117e0c0220834fef4138fed7d9ccca2f28e127055f637e58f11226c8722268ab97d6c78a0155f571cb898e1d35f2b10b8b6a2dd849a00e85e17b4cf167ec8599432c42e4329c0700d80461268b6e17850cb10b9c06126803a03585e26e38b7615990c9701cb6a304853a704856a6f247772f280166ea805a020807a01c9c066e59b721cd89ae1dd5e7b1048bb218a84396f8cc7232b563b055822e06850cb14e9bc9421ca462854e832ef8c610e8c0a67b440170e880161129e7a59143a37ca9bca0e89f766f89f66005844a79e96aa1c383a139cce824324dd71668f6639c8db64218c2d371cdc627b8dd5520cc2e3d9851b43390850e8c51a7ca9bca6f58422520439f0e8839e015548315a85667048e6b6e38c12399c0d6126451b7ca8c6a6ef9bca10680161279bea7f0851a6f8866211c8f2e39a8f467e04df71068f2a3d084760038525146dfc27ca8c6a6ef9bca1068016127851a7048c7e37d84760039f5a1494df7005849e7db9bd5146c0161129fc21439f2a31a9bbe6f2841a1278bfa146865e11c8f2a3cb8e6639a8f5e3d19f561b08df66e381621498c7a703854a5204df71978016112842258e803a7d8451b7ca8c6a6f2841a7d69f5637d851a7f24df710880161129f2a31a9bca1069f5a7d586c217482a26e5850e2fe849e6f5852631e9c0e1529bf26dc806e0eb8df61659fb60684e9f4368e9d37dcdf66f58422089822e7eb9b8d7f0dbea7ca8c6a6ef8b3e7f0865e1989be27f29f5b3d08e663d79f597f2c0161129f2a6f2841a79e84227d585261b0815a1759b72344854a7059bf27038e1e5925f5b0059f2a7d65faf7eb803a08387221c48cf22dd85d57ebdfae1745fc30059bbe7ca8c6a6f2841a1279bd67f080161129bbe2cf9f2a31a9bca106849e1498f423d18e6639a8f5e3cb846e02c80be6e3963b37d9f2a31a80161279e7a6f5963a16582267f1c71a0835fc30039f6e11b5f837ca9bca1069f667d5563f3d28f327c34df76fa80161129f2a31a9bbe6f29e7a37d9be2198963a6fc86c61c3963d37dc01611281520119f2a31a9bbe6f2841a12784227e08df617485de1978b6e11c8f2e39a8f467f0852631f9c1137ddbf2005844a114815201180267ca8c6a6ef9bca106849e79e842261a98721b083a21478f4639a8f2e11c9f0e1979b8e176816a0608b7637d9b721568aba7d18cca6e58aee0c05f830549f2a31a9bca1068b3e1498f423998f5e7e080157f0c0461089fc21749f637d885dd7f0c0461c39faf1c585da7eacb7633c4e63398801d7e6c22e1655f2b79e80161129bf21509c0e38596dd61bc41619885bd520db7279e9bd66e3828e08b856e4b643ef0fb820d42fcc9e2ae4f7743390993a9df6a1694e771cd8777225877534fc72e2eb898e1d44b3b223886a2ae46cf4358f75005c0166fa46cb2ac88a9005dbf25209c160059b721b38d3e2cc8b3a2eb9c067df85426f29f9a05685263d08e663f08e766e5863a38486c939ddb726fc9c1679e83ae384870934fdbf25209c1638486ce2f480166dc9bf25209c1679e84221b290be118854218e9bca7e69b96106815a0eb806e1c28fc23f28fce3998e7239d8f424308ea614981ae2d1882e34f89822639c06590c7361dd50bf0059b726fc94827059e7a02a80a27019b960eb898e1c28fca39c90c236b8d411b2dbe210786ce6fc9e7a1509bca7e686c91b3c0166dc9bf25209c1679e842261a98727038ba238796421b3873602a9f7e42f855a61b882e1dd9f3e2608a467ca863a6f88d0634f90c239c8fca1c186c27eb9bbe7ea9fa2124868a1a19fbb0388a1542fc6ce7df80aa1cd9bd66fc94827059c0e38796422e880166dc9e7a61b882e1dd89827ca863a6f88d0634f90be4308e6a39c8f623f2870a06785a17cac9827058e1e2e89b960eb806e1c2944e3f28e723b290c20b786b2350586f)) (q (ReplayFast.packedGroup 6 0x10a9fa1423cb926f850731059fd541bcba67f2506712d9bad16ec41e16e4fdb1319efd0f5cb060f5446f105846d170c41e17045bf10785bd171c41e1714477105847511fc41611f44731058471149c41a149451f106851d14ac41a14a452310685211d2c72e1d2474f1cb874d1d4c72e1d4443b1048439111c41211148cb2bf88c9266c96e266499325b89910f3cb060f343db2c183d938dcb0238d48d32bf88d1231cafe23148cf2bf88cd110c412110443710484353efcfda3ef503741990353bcd0663bc4e6f4338e6d3b2d0ce3b24e8f4338e8d3e9d0ce3e9503f436903d3f8d0da3f84fc74368fc53c5d0da3c5504f4369095402d0ba4024ec342e8ec139fd0d239f4fff4388ffd401d0e2401503343990313f5cfd642d504b3f5908d3fccfd63fc481341388113add04e3ad4e934138e91411d0b243f4fab42c8fa93b3d0b23b34b534358b51398d0d6398504343590a93acd0d63ac4b5341b8b5140fd0722d44a834128a8140ed0422a050374118a8140cd03a2a04fff40f8a81277d0362774e7f40c89dd204cffe204401f39f801d39bce6e00761032fa847b10584790f4cb060f460ff28c8b1f2be8b1d26cca462bb89b1365cb1236560fb298a0c134fc07e34f4e671098e657f8c41a7f85fbf1099fbd7bbc42a7bb60f73049ed933fc42a33f446310884611d9c7361d947731cd8771346c97a34642b325f82b1125c426125449b10984992cacb0a2ca44931098491123c426123448b1098489270c97227049b725c89b526fc97226f482b1cf88291dac7361da476f1cd876d23ccb0e23c47971ce879514ec42a14e48f72c388f523bcb0e23b48fb2c388f923fcb0e23f4e472c48e45177c42e17745e310b85e1176c42e17645d310b85d1175c42e1756037363a0357aaca527aa47871e18a15810c3ce29e88c961ac31a28c8afa0d8a04261a60f320588a96fac28a05246770c68675365cd966fa60ef2c387822854633188863275060eb3ec8efd839c7ce28560e31a7831a7044fe732c8f773dd8fe5837cae20e586fa0ef60d334ca0d1836cbc631860d70ca8381834cae21bfa0ad833e0260d460cb2c183120f460c711a9d7d3fed0d23fe4ef73f68ef53dfd0ce3df60c33628dd182fcde67a641c70718055265c96e26560bb06783c182dcad673bc2c27045c4373b9c420eb9df9820cade8205c0b2b59c0982cca6237260af0b39c0982acd8237260a70b383bd828cf023e5867539ec01e4138e79827cbba2e2609b03c83617a0c96e0ad899940acb067a0500f41990293b1cfda3b14367439900d0d4c366273835129fca7e29a83bd825c9ce272867526cc97226c50cb25c90c927cc9f22848dc9816ca26816609376a884670d608f11a86753d6d0ba3d6608b80883590b9c2f20b98055821c3961bc82be0ef608306783b981fc2e2015607b0b38ad634b9c093d1cad60b083127044c6b31a8f4581dcae228f8d268026073239821981bc67281ac6d23e4cf923ecd0e23ec4f8f4398f8d819cd8e3658b89818c5ae19c501742e9015817c0f60d8605b0b083597a2cd761a69e897a6c5b27a6605725e8ab9814cc06318604f3628dc9812c0f60d5604728a892a2c75fcf25c9fcd3c3cfda3c34f974348f95810d05a3b7d0d23b7603f3618d7e2e250c343390c1801c31a80f60032be839a2c7905243983128004efb8018ef980fca322be839a7d983d180ecdee37a8b8980dc97a37a8d1980cc58278049bb25c8aee26e602f25c89b926cc75626c602b25c89b1418d06641860270efa0233b98ed9807c38a0c49bbe0f45f677a88359053c3127d9414b0528022053601b2fea0172ee8c61804c0f61ee600f3528d522e2600b0b09c0b25b9c093c2c5b23c29e9a4198fb9801d0e641460033be83d17f0cd723745c13289896e7045fb308a83b97dcc39a3788b060c785b21b48fb24388efe0f450df43890dd7d9cb060e683d118dc5b218d50274349025704c99a0d6902340890e23b65c0f40890e23bf5c0b26690264348eea0ef5beb2fe8e456f5c9723538c922e25bcb4198f093b9d0e23b95bbf0ef9bab3be90e63b85b973609b8f3559b732928dc961cc77e1ee586b28c8b1d10fc08210f50cb2bb875626d4f433068c162854f2b3268cf12dfcb9636a8c2d0abcb762df82ae1774e6b1dd9f7137dcbba3174c6b4368f6216747773d09bbe1dd8f124359bea0059baa6f584ca39a9bca37d9c121408c6a4698f2a10b84121548c8243284762f88bea33c9c0a3908bba2e28c5e3188d122968dc9432d0ca6e39bea0059baa6f584ca3d08e6a31a8776153816a3c590da3d8859608980b27f04e6b4329b8e3d09bbe39a9bd610b817e33f9c1215c9869432cf426ef8e6a6e587763c490d63ca9bea0059baa6f584ca10b841215b9fde02f9bca11d8bf67048cfe05c9f666dc4f4339a87763c490d63d09bd610b80166ea841261c867a4329f2a7019fb214e9b8e6f281627f885267048c7a3049c0e126848e038851233d8bba23c8816) (ReplayFast.packedGroup 6 0x731c5ee17c9cc55e0c90a24797818d4cc82332634f23b88fe09d89658d2c7de2f080921dc634329882ee26ea34226f61172eea1158d1c53a05c855d61bcd0661b6343362832a37383828cfc0922f087de1db631309f828a2285b9f47c91561a9924247c915673b91716e6db9e13484ba13a9b996e7db9e13784ae6ec5b9f8c49b9d7e0df82073633b19682a2178633700980460be6333008803a0be43df12b84ba749417b0f7817a083632f222895d8cac37604e403f00f80428195c2701e808201c9c258c9d1da480a1864646193286a1918c8cdb6712626b286a2698c7c6f243f426306782618c6c9322ca627b89e8efd8c5c5b21a593e1822ca2e1ab8312822618f3b9a18d8c4c4c6744621b2b2a21a871630f0c68a32822607b0118301288ca2281e61ab02583010f1cc1286a43b70ed8a6e0f1630b2338a662c76307027a30305a81cd8bfc17207356c733a96c52e1c0a202a89b52d9cb6600b8b860bd8d6280b62fb244a00929ccf064058f022c181ea1df8e7e29c88c985ee17a3bf62f73bf819e2b7a1798bcca3e0d662ef2908ae68bae02a80b80a60bd62e720980558b8ca4643262df025809e26d62db30ca2d74128f258b4d05a802420b1e4820a23c5f731bd9f718b3e0ea1b461eb87a87498b2ca1a2b28efe7c18ee630e90520ee89962108b1d422ce92422608b0af8aca822a0858b1c8e625762c305ca2bf02181cd8aac80e23343378aa8f9a861432f0cd832d7d9c2c2289838a7d9606b16ca06a8aa541b0c6831250662bb4d28e4a4d162b71bc96fd73bcad60c69ced8acc38a83262af28f80f684862ab0c79e89704c2c67045bcb20a8ab93e6dbca3e6624389083cd7d9c31e7d990291f8c77e1f84f8b7c58ea118dcf8a18d62a70a683418a8c3127d9a0c985bc0a659047e303da16d1f2c7e21f28a158a7cc022ff8a158a6cabe266629736a8c358a4cb162c487298a3d352394933d704cad2704628b0588566147500f14c8b893e2d00e3e246371bd86353e4c31a16c8d7a82f8f9219c62877d38f618a0c39689fcae21be83c188ec2be88e627b3b983c189dc3120538f0236b8ede8166273809835589bc2c22b58e124394ef33bc8fb989acefa889430703c83510bfc30600a82fd899c92606790cd704c31a34c9c11898ce120ef625f3018499896c02604f6257295a04d7ecc3120e28a260b08ad6408899a407902e7c18ef67ec83cd703c3d27038999894cd1e82a624f3b983bd892dea27a3621b8868ee1891cff2007624385088d1704c696704623f2a38b2988ec6960d6609b1aca09988dcf8e3b562331cf8ab988bcbda357622b03e825d889cabe2c762237c1905242a621f3138dc5886df0686162172fe8bbe2e2621307983d9883e03a3914c473118c522e2620b7c1814d881cbca880cc822e2618307aa18223361ff3158dd187eca7a21561f707a83cd87cc7d278a61ef7c8874987acff23c9586b03c8ac661a4ceb33a8ce62e2501b3918cce40688d1879c38a0f447971e58a15406d01a3c383d5878cd6634c82ce1bf9d09877cee27c18366862e18a0f361db7c183d5875cbbe7a4a1d32db8d611d9cbd61d961cf3438d61872c78223b61c70e283bd870c11a0c99fed86fc09e1da61bb2ad88a986dcbd61dc61b3082805586bc7722f388a986ac0d6126611f1e98c221eca11d869cefa2c761a33608e45867cc4e2e24bdf2f79641866c9262c75ef31929ef21966197405905d864c99a30ea18f4158b1d862c9d623248c724288c5861c39a40a618329e83cd85fc0ca141617b3b983b984fc19e84f61770c686a68166173027876d85bc31207a835685acede40461671df81ea8599011408d02226661673fe87bd858c2c6408a15f2b482c634c899984aca3a34789c21d087c284a87b9856ce7a3db61573158c4e1db6153030813d853c13e852c03a0bd61473918cce0f688ce850d0163c15e833479e8184fcade3b990060ee8a7a213613b31c8b9230c8cb284dd04e420613330e899184bc08a04f5baf01182f50cccb6e35742b30cc82b1404cf024049bad84ac9d636c8361849c78223c481f20788a1848c31a1a98361847c016144611b0248769845cbca37361132068ab96f8c33e6f8610f2958b29173c3120e283cd0cbc32e01542b317382b1842cbd61db4faf3478caa3894e7334d86ba39c8fad35bc81623b4d6735b8b5e359610779da0ff3c685a982bca7a23247771dd801619360472f0876d408d0220d560432b98a422ca48c720388c5807c63a13d868d802caca83f5fd72928dc680aa02e3139fd5800ca0e3745fd7029876d7f2cd563715fa32ba8b291fecc561fe5f4739b8ea17ccc7821fc586b1a798697bfc08a02489b57b5c33e7b3c0ce2855ecb1d7a0296f8c3320155bd73519bd56ebcafe81050ff2b5a0ad439cb0680750e32b5a0093e8c4da3e850db1099f31435c41a7d150d325b9ecd433cafa7b250bb35ea08d42dca3280050b310b9ed518cc62e18c50ab2bea04510fcbb610f5097))) (q (q (ReplayFast.packedGroup 6 0x1e6882e25552b32c38b124ac54f72c38b1653d95be63654f766499c6667856e8c085064af52b332690c92a1c8ba2a1517b2c38b123268bfa340511309f85012a1c28666f41d711281d614fa3922a186c24448b122c395fe2c5950e56381fa623817e8df8cfe6268572631511311281d614f8a8657a86c22c58b0a5408b0e57c8b12587958233581fa631988e3fac17e33f4a87075853e1128b0e2808b122c28b162798a8658795f254095ca14c958233581fa631988e340821a2fe827209e98c2608880262f87b65764a87075853e150844a4448b0e2a68b122c58a8657a95fe56381fa623821a09e98be22a890a57b41f3086988d075c44a2a88a9e2c581d6628917a03998b63fa82b618e83761bb98aa07c86c653d93960c48a320d58eda3b994320e28aca0ee4feb075917a6288b0e2c48b0a2c58fea103822609c98a6156988e05885668d685962cf8c7e3d998c63cc9f0e7ba98993fac44a075917a2a198921798b0e2a68b0a0d183fe4ac98be3fa895e25887d622b4feb62b8b0e2c2895e258882e21e879a1fa98ba630807e2e6874a3fa8faa4b4cdb61af52b34b28b0e2c2961224695f545ec1d6628844a2a88a9e62d917a4ac863a1bb98aa1b195d14acd8ae6088a0a27998920e094f945ed17a6328e1262d517b62d98226288aa22a78a0a279863e191838262b86ee62a98920d386c64e541f362d98a22a88a9e2c286ee4b498a9075c44a2a88a9e2c2854a07581f26a7917a4ac9a6e1bb9a864b4c6c657252b32c58b0a5408b0e57c827e4b181ea63c816a8e8517b15281f26ad9a9e075844a2c38b1668f917a18f9a6e6b0827e387950a4b481ea57e517b6a78b0e2a88a9e1bb9a861b1917a57192b20a181ca6ab890a5705a6f6129ab66a78a0a279863a18f994a6b09a8e0e08e1e53e5a3f07c8b0e2c598f256fc26a08654fb0d393a90aed05253f41f307c82ba56f94f956ecaa22a795b956fc44a56f9b6669b8b0e2c29a3e8e7895e2c38b1608699116d9cb0e57d5a6f07281e168fc28609a991224295e556fcb0e2c495fe4b58286072826a57b890a64454fb1128b0a58442bb07c844a0ae94fa0e695be0f58efe3b995ea2c2961a89f944157ace4e58955bf0e68b0e2c48b0a58795fe2469a3e56f95ea876905157acb122c2961e53f960e57a8a2e28c96324eb8d568d05a3f2c48b0a5878b0e57f891a28289e68618f067c18ec2414825603994fe5839a3e28c9ebe4eb5a3f2c48b0a5878b0e57f891a57acb1e2b1963553fca1a88954fb1128b0e2a88a9e2c48b0a2a189e653f961e57f95d624686ee172863a18f95be80b831e53e960d53fc44a2a88a9e2818b0a27994fe57286ee18f961a3928dca58554ff11294fd56ec5ca1bb54ff53f8e4e57454ff2c38aa22a78a8627986ee172863a18fa02e39395fa56e960a246831e53eca1a8898efa0f642bb112911107cc1d611282ba09f81f24b0d2c2444cb162c295022c4911254352c32c38b122c281ea44395fd4afcb0e2c594ee07a957d45ecb0e2c594f607a95c5444ce4e542510f57c8e4e57e42bb0758162159854a2c38b120ae82268d6859631b8b3e31e8c7e3d99b663cc9f0e68790cb3048d010aec1d60588566152844a07c82366208c7a7e3852507cc5664ab41e339392d1075c54a112a39657a81d661181e263a82366939a6e28289e60ff83821919a7e38792d1078da4e69b8b0e2818a0a2c589e609a816a08480d66779a460e0864618e9a7e68f868e38781db19895b9075d5ea0d1844a11685e62c38b1609f8376691917a06f81d68e898e9075cb0e2c581e2075929607c92bd075cb0e2c581d607694f9078cb0e2c281e205080ca677856e0ae823e2589a5d0aecb122c292d64b185963d98fa639486bd078d9422c38b1627990ca078929644492be49f910e4b081fa07d82ba0b2a15a16541e32c38b1608f9a5e1f59a561cb807e07895f545ec27e5e898ea45e9a5e08fa39d45ecb0a2c3895d078c1ea07881ee45e941653f859a0aea15957ad5ea8e699418e8c0c2084639f2c38b0a4b192be24292b98e6cb0a2c5840e089827e0a181ca09a984669798ea02d806216a8f663a3810a1e687aa7cf9a5557ada4e1529a6e1128b0e2c28b16191840e69f82860728e1e697961a57e890a57a639768da39314f98a58e3c1628e2c5668d663873049fbd8e0c07210d637f2c38b1605f80d608849db2769af66a384d266a637b2988dd136ac6121869d69276c9da6ac84da66749db13284e6671466f36a9ab119ac66e27686698ddca5a29881450dbc36e8a9637319389ae192636f0199e758dac0e203588f18d9df1a32c6363056a35f31f856a8d6c59e8a185258c0c0be8c063577ed81a58c0cbea15b9f6b1679f6a11d5e0f2cb8b3e32c5d470429d373fc8e9548bc15a15885253e4c6963e4522b48b922a0155cff2848e4630486861265cc77319cfe751860678357a302182668c057835e0977e24497a173dcbbe2fe8c9a7a48d462e25cc77319cf61869d35) (ReplayFast.packedGroup 6 0x179844a157854e2809952647a3823c98f164128f62077992663f98f2432991a463859615c8b5213e98e1463cb0e2c28226090824a60a95da64450cb2e78be67fe4b5363c982a09085a9077d91e8e08f163d881de16dc22e16a41df4328156647a3823c88e923aa8f1e3f38f127e580720648b0e2c28b166af9a9e62f99e6077984a08a80b604281a6040879a20b834610389520a341df6af815601c84122c38b122c584fa6ac95d22e78be61c081a21b081e607b81de8a49552463867a3348e626a185b62d450cb647a3823c58f623c88e923aa8f1e3f38f127e5807257c9f9a62f9a8e6a799e643284fa6ac95d21c086c28a4865e3e855d30eb994a0dd95d1432df9a612822a02d81020d190c9647d99e67598da15d991d654e37e05f99c6140591f6678b0e2c281567e6822e3d98f5e3d88e8e3ac8e9e647983601780b604281a6080879a20b890625499bd647d9d62c396724ba88ba0a299bd57cd5f26af58eb08a80b604058a3393958958cc3ae510561f2c48b0a587963258dce5658d588f7a78e355e0c63e1919951514ce1236b962d510cb122c294525108e4e51355d72c48b0a57295d6393870557cd9d6649a3823c69f9957bc66250b55d30558b0e2c28b1657481a620b840e04c828a6ab978222e97d1574cb0a2c595bf089840d432d0ca63c982a0908595432cb0a2c5840e05581922c38b0a089828e16581a6612882e02d810a1e68951280d5d257c49573418d3507cc4920108b89075c0ba57041b72c38b1207c999a07581b628081f225585e601984363c49f963c58f624328f1e3f38b0e2c5854605c95be0898236086991e649990e6288cfd56fca0225585e606d806683f8435432c412154854e56f90ca57b95d2623859e08d991a3f698e1623c59e089824e2c58b0e05a821202c8c822c48b0a33b8be211d9a0e222a2c557bcb0e2c28596089824e68550cb2c38b1657b90ca64995eb08d859556fcb0e2c595be63a495707c8a0206d81d61798b0e2c58956154854e57a98ea05a988e0889846035856260f58eb2c38b126319eea67398ea15898e1673c56615b99dd631da76159992557ad8c669d988a09f988e6499fde689808667395ea6d65a178cb9b49673c0ca13e81421fa9b4a08f92c9623cb0e2c5988d631cb0e2c595d257a9a6661e98c66239919631d5d27f790ca685588f05a99cd57acb9e7b48439432cc822c38b12432495707c8a0206d85e62558546631982257498c22e7843a3c49f9657a988e4ac9899623cb0e2c58bea11d80b202f988e05f822157acb0e2c48b167ba989a15b988e05f95e9255c1f228081b607585e615781722558f163d8859a540988a67199262c38b1616a81e607b954d671cb0e2c595eb0308221255c43a2558baa6ca55db1fa89612e3d2b21a34957104843e10d843a79e807a2e78baa57a41f306d8a0207c85e62e399c6151895616685e615c8576695991e576990d695cb0e2c5821a8df826660f495715185e62e38b0e2c59a5615d8956086822616a495701984363c990a664789566435a571798b8e16659c717981b628099c607c5a3f31f8525671cb8e67159cf099a3a1671d89216658cb2e78be68b6843962ecbe630c58932c38b1615a857215d99de63a95ef035816a0884b8f1048f663d79f167cd843e10d843a001806601e8b8e2cc8b9e2ec8baa57a854657b856a14955ef695994269f889626ba16d57ad5ee6d441f328081b617999c657a84363c58f6207c55eb2ec98ca2e798c22ed98ba019807a60895ea62441f32c38b1607c59c71798b0e2c5843a3c58f6207cc59a16a857608981f1666ccfa63158bf02f858657049572ea8c7225558ab6779fe26384a0306d81d61798b0e2c598a66a798aa1549a362808f127e59f365409abe7f898f205a822203580b2679857e57058ab62981b6075854662a58b70328055006c5c6006907962ac5e66ad8baa10e8f1e3f39a9e62885e66ad8baa10e8f264299a9e8d18c6e25558a31b09fd1625cffe41555f34ac8505280c4122808a0628289e610f843679e9aa201e9ac222583a265255ef620997a6da9b3e57ac9ae8d255db2ea8c7210e8f2642989573858cad06dc1d6625895606d55d32fe8b0e2c49ee5571df6e11c41b76668b0e2c28b16667855254099d631f856a06d821a63681628d6823e8cb99bd06dc56a31f8b0e2c5822606da35a165800e0588f666368f3208880d666495c32fd8475540cb0e2c48cf953dc27e14452bf3308b89255c1d625598954abce525fe4a872fd92ad255d99e05c8b0e2c5895645e99d62a1999215c8bf64ab98da086822208980b27da52af02f9f6e11d4a8745e99d66678b0e8df98da15d94f64af957e2a192ad53dd17a675999e8df98da15d84fa60d82364ba917a675999e15d8b0e0a199be22e9671255d99e15199ce66c99c653da37e63692b2675857625582261678f624138e16423495767199d62f9999e15d99ce31c92ea2e48b0e2c2823e66f859a3d98f62146904e30c8cb2)) (q (ReplayFast.packedGroup 6 0x2a8e28e4d343b36d684e66c142b306d81e244389560638b0e2818b1627983fe0ac8646372866e164933207e92a90acc3fe06d81e2077910e2d489561168422063849e1798aa228289e60ac838203284922dc8c063048056054908e14f83b2432508f42384e66d698c265c857608b83ae4a0508f65698ae01b83ae08b9439255c9da06d470b304848d19bcb122c296965a08e525a4447f2c48b0a5cb971e3949731078da9e078818e06d849e179847e63c89da6a392c26af92d66ac84ee61280ca12292c668da3961509ab64238b92426909e4308fce1c283ae652863a1919a866b0866e25552d74b09abe06d89da07898f211f818e12785e6301848e12480ca61292c68e58156017822a4b5943b1c281a2505ceaa3f452d74b09abe6a381b6276818e2c38a062c489e60eb994a1919ac23728dae605969233597dd4b1dfe23d38fce1c186c619e9a854b0c1e263c847e06381b61278b0e2c592b23049a3612395ba19e9a861b1975a59881fa550518f16090c945ece2e622447f07881b663c9a8e67984c26ac847e161857a6af917a68d447f2c38b1211f8cfa6af447f07898f267980be06d89da06385e62fd847e7f8a396463994a0eb9475463d9e66a38a06282863a6a1868e198965511fcf4a3d38f323f3847e1c1865e1b0a291078c1b62c38b16074918d063c1b62c38b1606381e263c918f086910e6799a8e12f918d078c1b64b081e227652c307781b507dc0d612241e306d818e4438aa22a78a062c48a0a2c581f638491a218f868e07851a36c384b268b510f1278b0e2c5910e63c821a7ef8c066ac9a8e13b918f09c9849443c49e2d4910e6468c0612480ca63f84e260a510f13998fd2d4c49e2c38b160869fbe30182724438b5261e510f13a84e26bd50cb2c38b164ba951607a96713f1cc7232c4b5313984ea6154af766c9a9e1289a0107ccc0607c49db2768b523f18af66a34b53276849e432999d063c1b6127818e2d489da3f190cb66a84b2138999238b98353f1c49e12884ca13399f238b98552d4c18e6a3999e06d8af712984d612789da6798e2e6124a9b032849122fc0ca12243b362498c5078c6ee1ca418f06d818e077daea6a78fc612c9a01063c1f654085e622f854a06381e268d9abe629863e19185826a1994a1b190d5063ce1207d85e60639b0662b81de6919b0e15d90d618f86c66b2418f07d8aa20748a9a063845a06d849e12c84e21398af60ec9a2662698aa673822e28043b303283b12bdd822622984608b85767f88a038a185a10ecc4222a8848a1248b7230180560ec86460ac48bf07d81b62a88a9e2818a0a280863e1bba29222f868d07dc1b61508b5207d8fc622fc8be2bd849e13884e643280ca1248c063859b51432ce166204fc71279a9e6ba84e2139985e6c88e2f0328b8f3018491280ca026ce8e0e6ca4b532d49a9e12c9ae92d4c8be12c8af73859afd280ce163849b6922fce166ad43b36c88e126d841f76808e1668741e33849ac1077d95a38486466c341b71798b0a06d81de280910e4b090ca2d481f60789a9e6ba85aa4b58f661918fa665892c60ec8da23558e4e1af82c258043b32c38b160ec41e30778a0207886464b543b356295fa07e9509078c1b60778a0244392c243281e207d83ae1798a06282994a4b585aa18f97823d88fc646387061b086c68a48b8e65041f72c38b1650541e306d81de280910e07883fe50e81b60778a024b0910e4328b520558b0e2c5944238b92d618f86460ec99626a79ad201b829216a85761078f6e53b91a255f81f639e43b32c38af62c283b20eb83aa607994a15d958255f938e22f88ba625a0094b5ca0627992d550ec1b60778a0228189e66cc94420eb94526605417505942a07e94394b0c1b60778a0244381e209c950e4b08fce3da81b60778a024438a0627994420eb945216a9949543c1b60778a024439a9e61785aa3d995523e9950d554c1de4b1550f6ba85e628189e63688dca1af86460d399614b0c1de5108a020778a0627992c2514c6464b5cdca4b1cb0a58792c63938e4a58552c758b8e5258652c306d83ae0778a06279995a4b08dca51499894b0c1b60eb8a0207785e62818a0a18f978246387061b086c68a499428df868d463caa22a78e161be997a57585421bb41e32c292c62c481e24b5510f2c38b1608992c208690cb64390ca191963263450cb63f990e28189e664a8dca5144a0306d81922c38b16157854e280821a7bb817e08899c608986c21b690ca16a80b208985e63d98f627c58e8e3f1a38266c98361c0805e040810a0eb834664c827a8cc864e66f89ae1ea99b9432c0b208985e66679a9e61280728e08f1e3c88fce3a48702040810a0eb8346652827a8cc864e6ab89ae1ea9aa5280c1b607785e62c38b1228090ca33e99d66afa38208ba0fd432ca022d48b0a43298a256050cb2c38b0a335910d2d4cb0e2c48b1654395fe07e958d280d8da63ca3823c98f164128f6216a918e646950264990ca63f41df06d8192) (ReplayFast.packedGroup 6 0x23360ff2b0a199815cb8a201a05583ac80e07aa18982ecf067c19016414a309828e29e317609b0b08999823c02e01382f581acbce59060470288301807cbaa10e52b302992b1804c50e80785013cfcfd63cf5ffb26da10a80b50af41390ad0bac91255440af29782ea02b5fe70e282be8a85fe312d81d57f7c1d27ae5fd30c7a08d7f3cbce2f2a0297dac31e40a846a8285f6702582f97d6c90a07ea2a97a9c3127a983cd7c4c9461d588a17c2c14e7bae0ea1b55ee703080557b1c3120c793d57afe1ae2285b5321fa1bd40ddb520f54fbb40d8fb97a5cb9e1115e7b24e971178fc44a4d65e13035820d1d6e2de07340af1d69efe8b78b8602b475f1d7981d4fcd3ea4fc891649d5ddb26d9fe680b506707a880e87783c1367d06651147873678785753cf323a85b232949b2120acca220a5d3b2439ec173fde3e2129c55703c9fa3915ab72909fcd34adab634a96dd6f6ca521e0893a1fd5bc31ce9f596e6cebe0975b6b248a0116d9c2b64b15b63290a2de6895b5b2f38bba1fc5b537c282596cfccea39148cb2c1880e07a890e23283ce2749b3b3ff8efd6c8c93a2ca5b0f0b19d096c1c1326bfcbba3165af71968bca60a5aeb6a58ab96b4c5161535acb03f83616b0cb56874462778e86267545abf2d88b823585ab734a8d2e5fa5ab3126878e30488fd673cb56673575b2e08b7a1cf97596abe29e3165aa71408e6614456332dc873a2de873e58c5aa305a9a8f030820d2f7c0aa2f75a87323853940ece7e40e5a7f1ab86a65a85a77028846169bc7ea3195a671128659695e33a1935a4705a820d68dd95a047851168bc48a12380de3d05a272909fce84292c51dbc7d67bf876d311c18a14e4a67108842a153485b1448c4668748532148a6621645ff77985fe7765a1f14485023019e91685c6da1545a0f112855d67cc7d281159e72f38c8a33259df2f48461675cc8e33259cf2da8cc9671cb5a2dd8d6166fcd0e37f8b5a87359bb030813966acb5a2dd8d5d667c67a178599b2f5809e590597b2d79979664c31287d598b34499412d7cb5e2dd8cc9081c20686c59832f6846165ecbca35759731e488fd421cb0e1e09085656d95a144596353a844a656e17e04f595347a91f201548271e08825652c0ca05059432f68d6164ed2ca03d95dd34acd2634a96c964cc422192592b07983d5649d9261a986ae5a759274f1869a4f4591f008802608348cb20381ea0f3a142232591b112850163fc73a25d8a1563cc42e109868d638ddf278198db2639ce9634ddf277d883e77f58cb20087f62f09641045c96e2b38ffd044c1120008115631c65a1928d1217841f310981f1630c4d263258af12ea30162ac69a8c558a70e6a069628cade82e589b289a161625c31a88e589328fa099622c08a8ca4dab2afa191188c62236a58830c7a21161eca3e84848132b2a1c51ccc73220452b32f592b1615cbfa37d584b2baa319611c0de73f436f031836d60fca5682a5837289a15d10fc41210f506f01d906d4b1ca424b148fb23e88f61e4a2e5421c972421582b196864a3448d5d608de32712884a789523f28c8a2648f581f2908ae680a57df360a3795e0c7362e08b6229389b680a82ee358575b37f8ab959dcde63779215595c53a153563333c88fd57cccd646f50676e695f24199d1e1339bc158bc7361ce8a5e1ff561f882901d585c6e62ae55ff8d18551543cad654355bb36695b957eddf2728856677055f36e69bda74a84aa76055db0e590e1575ca4a26d55d329889761ce8d8a56ec32a285557f8029ec6821555389a83d1543c2ce0e29c0d53ac44a1445453296a1fd510ca6282a543b1c5871e17853bf4ef943a75385fa78d543b17b85ea75953bf74e9e121839e1d4ccc44a1934827081882623c52d78d48cca3218e454b1cae626d52b326b8771468e2a60a680220bd517b310a19d438ca264384e770278bce39d510f5a3908f59f8e525a14fdb5fd8b536028e4e6034aa33298b89282c4163f64a070328139279e2d630b4957301848d19bcf223a48101125c7ea431447f1fa81410ecdf127a542b31a79f65078cc0612541df0e5a07506dcc7a149418f06d81e20ec818e282910d063c2b206d81e207783b2255818e19b859228189e64688dca11f8aa211a83fe67c8dae1a7940d19bc1b616486462d494de4d183fe42343b306396890acc1e206381b60ac866e4438a0a54083b22c38b0a2c5870e59d968254693be598947622e839a432e0ca3bea009282c49e15d85660ec92b23049a4612484e203298450ecc49e6c183b2138917919bc9560638a06282868e18f90ca28189e6372866d423cb0a2c583ae423840d432c1b607889562828a061a3863a2d4863e063859243252c353894d239494d9432c1de2818b122c289e63728aa242383ae53994ea39494d5423d08e67c98ae12d827e615508f12c84e2626827e60f4b5365684b264e4aa32c48b0a2a842b325581e206381b62818b122c28a0a27982b21a3863e0ff8dca19b8592)))) (q (q (q (ReplayFast.packedGroup 6 0x4158ee634787125bea42674f970a26c970203da12a5c8a1960ada3f984ae12a0ad83520d58db21ef5d3f527a33a4f48a3274f9725909e33a4f48a325278aee5c99d3e5c264235c289b25c0641f7c1a1e5903e40e24a97018cec0ae8ce641b8a09725903c9268569eba5c263ff8ff949d902c2b682040af02ba40e5ca40af1c880ad419c38a067890e419639304b8ee18dfdeaa5c240af02ba33b10197198c7d92a6eaa28102bd52e90280ae5c948cf64a892686940af2c680ae510a37d02bcb1a8df80ae8c791ea47ca3ea352a1a233a8cce5c488ce0ff93098c7ca922aa8dda2ac8df237b97265bea33a8c78e56286972235597158ced726510a3918c7d49e1be838a2c491ea47c8d1e395a31e5c8a1e629897de803830a8a740af527838a2c491ea47ca33a02b8e462a48dda2ac8dea37b972639597225f7944245e8c4a347970228aa31e8fa8c62879830a2aa8a628a7631f5278aca3bf9f063b990de41483c23898b1e0648caa211890222a970902bcb1a02ba1bf8c7972102be33a5a7949e0e291ea47c97de510a3ea2fe8d1e80e80ae5c58a1a43f40af333949e0e291ea47c8d4633a971286f88ce0f5930a271891202b633b8ce972502bc90a5c080ae5c2640b360a40a5c85b3f2968d8282a8dd23548d4a3129b3d905ca5a37464133939729903ce4e5c9640b3959725901d6fa1c59729900ccd63798e358ffcee68fee0de5c963f71c496f98fcca5a20060a32f1a0a169dcbda69d622f2e6a22d6f0cbf631f857e6f05f0f7e59f367c38b3e41c48b322c84758fbc38a07a9ea587ecbba3325ff32bb875622750cf067a1fa4335d4b1649d497f0c22a0d5416f05b81cd7b3d51e54f85b254b5d337c981ad56ecb1256e43270c99ecd34acd2a60296da34c97e574bcd8a6e35cbb29c8c227f0550f3188c5e3629ff118cca260c4838a0b3a28e8a88616543462b36da3ed189dcba18c8625182c62a74b460318085f917dc60a17d861e74c460b750860a78263ef36b9e61890c77e24581ea89063eb8de8bbe51060a72b5a0a58f9c8ea08663e3298a1fd8f7c57233863db0e586fa8a086d66b4c1926b44faf1568fae19463d70c083811b4cde21be83961b461138448b898f4c0e2124435b0c686a60d663cf39e8f518f2cae67bf9a258f1cbba371563f58f90718f0cc067ef4aa325d897a2a98aaa2a8498b2eb89898efcbc21dc63bb20f87aa1d2498b2639f562628d418edcc7a14a63b30e29f698ebce5239593518eac036009813983addf275584a27675d0783a807a0209d0583adcbe01f9d550b5c2920b5605f00d8491110c4a61105bc311d800e149481f8c197a21fd42e328ea05d04bc3667c1838a83a40af04b8a5e2bb87568b8894602b87f60b89bc206e881d0b4c2920b44bd72f5a1718e9ca5a2958965358cbbe36e8d618e8e396584639f0a783a58e6d9ce37d63975888e5658963932c6a37f8c697218d0c42210985015eccade2b897b18ced49e1bf969d8cbce56537632b05f85398c7d7268c6ce565c65637588961239496358c5c51214180ca1265d372e687b20449d361d263031479f5211c62e73958e4a5ff62db67785598b5c08e89dcbc6118618f5b38e565b75e2325f89720c05e176bc8dae6d75d6b1be9d7d754cd121755d3f2b6819e863a28169dc64669d47bf28e89d60d287bd587ca262b5a276587a09917ec5fa74f9e221839e1517ec5fa75a85ee78e45fb17a85fa75462ab2409551752c46a163479323b88f61e4820d730cd6a5758d61068c06e0eb81a170cc1560695c2702f856e11d5c1f7099cc2707807e70c5cc301b80767305d237489d4a12e9d158a6cf421e5628f0af90e57ccc92e7cc62870a782f589fc97289f508783b908689fc97a35a626b249a1a6620623b35d86a27f44d9b1c98d9a14e8c9e391623337c8e4588bc7b21d262271b68cfd882c5d2175803a2db849972edcfa740862a72e61df0e5a31d85fc2c28a8615f85f8651842c2c243960bb0ca8d8a63c4c4b3128c3e80e5f2b0d99f0684249c73c1a0ba40589c62345ecb3538a4a7b259e7286a299328ca1a857486b21a99e5311cca23115c0719e86da7019f2a14e401b10780192d9c04e2d95cf710a9cf529cc91629c50232899021800c91a53f4a7b18f8d1235a43db27aa0010aec91a0f682b9233c1ea24688ce27389c68518a7a89061db42a96b10f6c91a0f661af86b941136ac2c636a4e6b24a80f639a61d38b89799873cd8637461c730f8dd186fd71207e965186cd6e239396dd86bce4e50150bb1a790b9867d40639394095f6d7da39397d565cc81665c619b45e8511864c0f2864619729289b9864c69e0d860af010804a1ce820e23c43db0d99f0607a83da0f589d682b618b0c483d9209c93e209618325da23185fe22e192593310b993185bc81623d616303981d20a3615f2af8991856c91a5c461231d889b53f8cfe2420610b07aa18227588d164ac39a64a4a6f205892e87248cf3918cce82e83d629b8a7a2c7a196) (ReplayFast.packedGroup 6 0x24681ee0978ebe3b08366417a309398cad68424da72b7906530ac38a8a84c27272a06d2e6c0b61ec810a4228c352c9cb9a1e9874a3f88c29270c792086499721f99f1234cdb630d48532f0a171213cbea1309f2d018c34e018810d1f0cbf622e82023388fd63ae41070d181051efc07e7d547bb3a2810d1d8cff23a5810d1d4cbea22c438f3f88c350cbc51a3d24317294893a88fa1c90c3ca5a362a1fd0b9c32e285429b3628a6283e8e82372419b1df891623441972aaa1a103bc2c226540eb292a0a9007d7260659716527a33a4f482c2007971a39380ee5ca96fa03aa0dd007c40a0074197007840a5c981965c6a31a39397226e59729065d7265a7a33a4f4949e5c68ae2393972a1c596fa82180eb3b89f068ce93d2053872254b401f47a91f24c28196240801e810971a903892a249a15a03a97025c288161e08a6e1d58a468b88aee7fc9f321fd88a22f28c822fe9efe030816a2e299520b98d0a0a69085007c01e527a33a4f497162b582c2289899a40b8ef6066971a5c98e4e837a405096cad6826419b06589020c34197065949e8ce93d24c2819a5be8396096838e0c597127aa830e5c080f60fe8b2654b831287d8a72859a3ee35c8c223698dd25c8431724c830f007930a8ce93d2527a0425c583fa7ec952d096d49e06696fa0e581968ce93d24c2970a0968ee27c183fa832952d096d49e067a419066c196007949e8ce93d24c2871254b838a7ec97160c3970a067a0ca5948efe3c181e63b98ec2096a08209585920ad82be0d380e603d95b64b1969e5c094ea06687d2727430f065949e4c2a33a4f4801e1c4952e7ec97160c4838e0c5830e3c08ffa3b783560d882b60af9ab64b1a2e25a787425c08d561f08db65c843174c2a33a4f480f60c5438f8ce93d228e83177aa97010c3d49e4c2a33a4f4838a0c490cd066d30a527970a0678ade8ce93d20079fb25c5838a0c4819607483ce3bf8f063b990063b0a08209582b60d392c61d0a3067b09e7a7134197527a33a4f4971a2b281965a7957e0e34197007a33a4f4949e5c68aca28ca00a4158c3a8269716213970a2bb905a3fe930a06689b206597020ad80f63fd89c25c887421d887c23088c2665895b5066c01e8ce93d2527971a2b28a32802905630ea09a2149715065ceee007a33a4f4949e5c68aca28ca00a4158c3a8269716213970a4168ede3fe8ee64c291ee47989b25c080f60d58352275830e0c587be1ee8b9a06583ba0e5a3f5065c19a0658e623f787513fdcd568654eef8ce93d2527971a80290527c1a2b254b4853355a1bd213d71a213885254b4edb021813e3b1c03607348535c9a33a4f4949e80290564c28ee6527819e8a0a3f5213d0ca527477b80290527c1a2b1007d49e8ce93d24c28d1e007952e0c4838a3b1877a03d9702213971a2b2a00a41490567c18ee6401a1f60f39712074822a7ae89820ee83c25c297160ad8a4626f87425c98e1e214484f4c2a33a4f4877a03d97020398ec6007952e347a37e527838a8ce93d2067884e5c582c228990d226087423b89bda04b9711213d49e0678ade0e2a33a4f483126079ab61d082b684fa0823bf8eee61c83ce4029712074884e2029eb11decec6527801e54b838a8ce93d20c48d1e4c2906a5c59a665c28ade0679d3a6079ab61d082b684fa0823bf8ff63b68eee61c83ce0d5900a5c481d228e884e1de97022029ead74ed49e3b1801e54b90cb0e2a33a4f490ca5c65a674c2801e54b8ec641a97168ce93d20c48d1e52789b25c08a3a69983560ad9ab674e971a3fea2d1699d30a007952e527838a8ce93d20c48ed67c190cf0f381e6594506b527838a8ce93d20c48ad60b08a260d58ed63b68ede7c18ee630e905a87d898282089968029712064970a1d0971a2058aea24c88a13b1d49e007952e0e2a33a4f48312347930a3b1906a5c582c228983563b58eda7c18ee60f38232260506b4c28d1e24080ea81097193b1d49e0e2a33a4f4831203d824608e97020f38efe3b989825c580ea26c971a5c2a40a6ad49832b582c20ee474f315a3f1007c74e00797164c297263478d265c883fa5c6892a39397025ca8a5a82a474f1d383fa5c6474f00797168fe838f5be972603bc716904401f74f81d2347930a0fe971a594801e03ac92a249a421007e33a4f48a322608d1e52791ee479a00a415905a41a8ffa3b78ec6007970a067825a095859203b80f603a95b60e382b60af9a665a7438f4018ee62b290ce84fa0822e8874e0e38392891401f2608d1e527a33a4f491ee479882e26c9d3a5c082b603d82560d483560668196275830e0c587be00787ba2e58ff21d45d3b347a33a4f489b22bba1965c0972203da1296daccd638d477b8ce93d21de87825c08a3a6da58733bb900a3ba8ffa8ce93d25279d3a5c289b25c08a3a03d891661c5d3b2b7819e74e5d3f0fe930a5c69d3e90397168fda3fb527a33a4f482c22b28a322c7a3fe4155d3f5c6930a903949e8ce93d22b28a322c7905a3b78ffa)) (q (ReplayFast.packedGroup 6 0xf5c38a0f54acf35e988e7a349c7045871248443670d992491ddcc5604e436749581160d992110f3c1fa0f543cb2bb95d50d9cb7a2dc8afe37c8cf6868433b2b2838a24681ea2719f2a0f3411704592560ba923a1cd924a1019172455839649786fa39292621c8919a81d92424b182b6102a0de44a8ee27c183c90bace56497421728f86b23a54117045833a45541171b081160ce82ea44b8ace4418d020858d822c498fe292822600c804204f923a2468b721c7849a25887220d98776474910239a8abe42d91851ddc22600c804204f9eae1dd436736f850d085c22600c804204f923a01291360858b7201084922de804a14e891a2e080521c785e244f81ee6de9b866dd9b82198857e0d991a944fd1c2469986a46d513703d80f246b4d030ce8d0244b510744b8d822c4833a2969105340c052010871e1c883410f2c39a66442eb340926245c833a449871e0e5923a045833a49283ca453872244f8d822c491ee44d8a5a0c782ea45143cb045833a48e924a1b083ca0b087223608b1247ba3262969f0648890528be43cb04583ca48e912a014924a48f86c22e085e20e591760fd918a0ef8ee27c1918e8c9518b0fd8b7a00c833a01482fa3408da21b0804a01086fa3969ce24118f6a168853a0889cd61599c6945dc6c245d918a8379245462cee27c187228c95177045833a0f2923a00c80520be924a48f86c22de804a462853a0e5918e1be86c645d91f5463dc0a0ef8d1e3b9a0aa4158a5a8028912489518b2dc804212651777338662736515f1a585b273c51273608b1229291071c89105440d1da49191927dc91c9340d1be4408e2a2dc8b7a34086c2012853a48e8cd601083f6088872a4499c8672c9c8e1b18562725867a71f51272de86c2012853a07e915e4499dd21be919d449c57a1599d8a19e9e021b19de1440c11644091250cec33a045924a1c88afd0cec33a44bc116442d24a2bfcafe4985103393912d0cecb720ce83fe045923a2de8cf68688dda46691728619f064148efe3ec9e9a4749b9644a924a8009241182c5fa440860a17d510317e861617d433b0ff8a6204586c248e8b7a25d873a0128b72010910244295ba574833a084853a340918a258917649289122469325462c136315962d45ddb4a644918e697510b02b91e1440c11649286c202b8b820148b72010832a5748d8a124868e06385dd40ce1a68794aff393925d2b3c11649243cb0f2916a2b892510f2cac62b29175045c40604591f2440923a04583ca455880e20b803247c80520be8b0a1b08afe012896e2b383fa102915e073910a0e582c2243819e8209c2a3b88b2240c8dda3fe51030fe91910f2c1161b083ca0fe92290f2c3fa462411748e910247c83ca459975a4998116456575b378811645551672958b0a4594117203839a2bf814e3bf811649048cb0c488c9440c3ca1b0923a440922b2ba8a562c28976014804a0e9975a459cd82441c71e47b5103440839a00c8052012804245292360c4a1f647c91663bf922a1be8ae20b0a24d440d1222ba83ca2958b0a1b08976014804a10283a647c9106440912e4cd975a1bea2525c851231029121499cde637892654c2c73600c80522928aee4c2a0297b0deaa4895eaf03d922547cc73600c80524b191f2607501335590115e0cae65e05013293901179ec4fe8b5433b3628b160ce98fd77aca1e34c90fd765c38a8bda1e52a7caaa2a78a15763cc722ea8cae7c6a36d55fcaca55f4b872e1a27561cc31261c47c331c87c129ecbda29e5d7709c9d6f0f99a8d74fc24a16a5d3b1c883fa41ed07a59f4a7f1bc9e9a0b38a7d518de72153545751894661d1946d18bc3ae18b9455727ce4a5a3507b5a28e4e5a344171058bf641e5c4f6e984b67465bb7140a25e1445ba31269ef56e6ded67bf8139419c4a677a50130bb89bd3fdc2ee3fd42e303d8a360c4a16636d82e129dc0f607aa1664048c223748d7229c8e7e29da1f5400c38a8e4a0812b6ca3a81242e307a89161df831285a82e1215cada203890e04b819e41990022155a671c7801d654e286009a39d61cca3a03da16560dc42610885055cac3e608657277eea299215ce1621557230e290e15c6e0426078bc21f48c615c5c38a2049baa0f4571313e8e2d5c2dd161819d8d266cad22665703808835542ec31a42e56fb6f39bb61289ba15a7c6968c35653022a14d56ddf1a10f552f2b0a269527caca0e2a1a640a53d301aa22d4c2c9b647ccd560bd51ef01080520d098fd18dcd320b198361a5863547ac69e75e51e72928dd1434cd822968c4a37450cf76584d275e499b28789992c7c65e11a869216c819676343cf0f390522738b1d432dd7e722857a76d41972c4870a0659a2d422dd6e75f86c675d50870e28a2685f506b28c9895417c31a8644f9b0c690ba3e6a21140bcae21bfa28d402dfd23e69881401cd7a8ec4ffb01280520e9a1813f8c38a8344eef03ca0cd3afdea20534ebb07a9f2a6e64e9703c8e830e69ea50d9ca3203c8592) (ReplayFast.packedGroup 6 0x132810e10d843a0208baa69a409310c8552024808325c808201c9a5239d989d024c0a66768bb261080ca68c84ca0439a622e7843a3c9904a4298f223aa842625d897225f8bce024860e1f5a06a39d8056696882e627815209281a52f3cbb26109a6210c9a5215380a667680ca68c84ca0438b9e10e8f1e3ea808609f918664f8bce1e6813e0d192d12f3da32132810e2e7843a3c88fee02999da109897a25d98c21ef9a7269e8c128814bb36989a3210c897203985122ec854e1ec8e7669447b71e687b21ed9a526d49a592ecc06604384ca10d8f223a480a667698c21da9a728e198e51dac0b608d8109183c09225ca1b6846877269e882e2f38db269a9e0e30b444369889fa2789a7a3738db256840a7029810f1839a49029c4a625c84423c88e920298bb62ea8bb22e79a5269a9a7a6988e768d2989e610807202e8c2604281021e6834e4ac993d029c4a61108f223a480a66948082043989e1da866268e842e459918a61080ba30c816a119843268c850245185520f9888a7e0516712984426398f163d89a3215b8599451d84269489f62789a5a1fd87aa09392b530cc22609b810a1ea9a591dac10e62784423c78faa3c49f9612986b60d18efa64f91660d3984246298e602f846e15b9a3119bc08a788410f064843215340a73c88e92043989e0298f2641284a625c876a19b98428d287d6698a1b62fa8b7e69e466f01c84a625c897e02e8c2619b810264f83460be40a702480a6610993e02e866e309c24268c476b043989e01c84a6696876a02480a6610993e02e824619b476b696989e3c9904a3c88e922a989722a28c266988bea30c879a7af8769309c9728d2a3be610879a02e9145043cf264128f223a484a625c809e4649a628d2a3be610879a01980ba0438c260d1919f3be993d464c9720278bea30c8c2e1e68db286d9a79110c44212989722ed8baa6949a6a39da3826274443110805a019807a610918664f518f8d29841462c08625d897e05a9ee5461c97225f91770dd82f9459c9fa27f842e109993263c9a3a67686624714efb25c897e7d94e83657834e616466f12a8066186834e19b84411f0c2321f04ce32fd98be3cf8ce1283cb562d68cf1189de1636d9b09188c042012820d187cefa64a461703d8e81180ca0e39088ed17ec626185862272f861e74245f718085f617e460b00e804608346031808609185c626188860e1859cc9458cf32426452315f8521456c43e2bf9e45453cc7e15f914d455cc7e15f815a453c1d67d48525452c6ea585514709181091f0c0be16181561f051430a882f9262c07e26246332b5863144fc06a74d4b630208b6144dc05e63a435b28f835944bc17e75b40ef28980ed44aca428f251232e9a3b9447cd828fa511b0999aa1096ca2609647bf2eb87bd358cd0a35851072b297b1419c73e419482b58c8115062c18a20a51032bb9ec9216e19a21650cf0089a35419e0ae04550332bb9f11400cae66d84e978a4849a0379fb939fcd86301a37939ccb562db8d863108e6b4798d69340caca40c4cbb2e88e0e36b8e71309c34e0434b8331e815a3f78fee3fc9f364288eae14a8cba1be81ad2d8cbb687a843d2cadd3a1ca4b1f31f856a31a85212bfcbaa79d4163159816206d4a6b5a2964659e93b628ddc1200749c72bba12112bc9c612b9d2212c84c274a49c727190ce13284da76049c77459d121399d1d12bc4a212b9065243cbaa8db490756695a639395a9232c44a31847e336c96211ddc01e11a96250bac6f216c839a0c786968a38c2a29a8c2504bd6822c79619045c11604b82ea49243671129ef1045c40a2e08b6204b8da21f8873635792c60ad81165e08ae629087162ca836604b923a23289428ae91564898a361dd48cb24091720d9812e48ea2ba40092311f8d25e04b87e21cd981e34988ca1019b9d232c70e04547f30c78e7e3c09e8d1f8c73660792411ddc9161f8462f2ba8ab9045c11648443670d9811604b919a1c8921a39292150d9c71246642131cd803201482f66af89bd04bc9c6466812e2328716498412f0d989c6495923a00c8b7a014804a2dc8b620108e2a04b8ae62ba87f21dd890608481ce1018b220be8cee18b890e3188dc63479172490912a7ec9155243cb622de8cca683462f2e08b6235a95f272d9c667439e5679b81fa18b490710283651ddc366102836604b9256295873600c873a01084062c887751fcca561cd80321ce8042240840a10189061ddc7f21dd87f5241c906448891648749072438906447412f495836610191f249091720d9840a44a838a0d992561018a562ca890248e8afe340812e0678ee226088564564d032b5838a45283120b09fb287d8efe3b9a26248d4aff48e83664558a260b087e27b048cb49583662958b0a271811648e91620e28afe486840645091f24808a262b582c2340840a3fe8b2a4468dda24088ca1f891fe7aa91f9340d16210191f24808ad6450838a2ba967647f88ca10291192bfc36649589c61019165))) (q (q (ReplayFast.packedGroup 6 0x51b48030568eae3b48f5658e82de27d99221adc34619b452301d815a34f8fde3fc9f363ab89f606b83ae6cb444334780766a583ae1109d3234f444327e89e221085226aa441710881da04384fe2eb872e020815a106844220b88421059aba6a599466aa8c7e18e87ea6a0a0161b18d062f89f7a14a441734786b613f808e105863a65a87b71fa99ce8054417020815a38b89f63d28f323d58c7e15a841a1058b423419ac667a9ad612c87ea8d6847608980b2050441741d84162f89a0a1faa0151adc42204384fe27e89e26d185233729a6d110c422076810e13f808e2eb80761d0808205681921798aa62a28442200863a1ad88a21faa01630187b63a88e9a3df9f3614889f66c09ae268886c661b49f715a9a3d148daba6a099e231f86c614847b71ed81a5200c076056997e651856a31f85263d28f527c88eaa1d281a61e687ff089822e05080c263346b710881da04384fe2eb8076020815a2ab8aaa18e86ee1ad86c66a09ae215a8c7e1498f4a3d49f223aa874a069879a1edc2260dd81491adc9725d08d1e27e89e2372974e3499749110c4220438bae1cb8bc6106995e6a59b2e18e856a31f9ace1498d063d29f2241d874a2f8879a31841db13f874206480822a989fa27f8a8a22b84421ad884a1ed9ae6657863a6b381da1a399fa1988e0e5c347b72128bae347807627e89e22e0874a1e68dca31946b70648a8a1d08aa622b80822ab8aaa25c89fa27f9b2665d9afa18e86ee0769ade1a39a1a1b186625bc96ee1d188425ba87ea6d044432a281921d08aa622b897226384426c983ae38494cd110c98e25c884a38397a9076c4fe38b40a7212913d020da3202099961089a4a11085e61ed86b6191863a69e9a3a6908d06152844a1179a6a38781da1ff984202984e26988c062a8870a1978cb91ffc7b602099961ad809a461470720b8bdd029d84268c80826658c2213a80a61ff95e11add93e0209996110880218f9a7a69089f62ec86b6694898e25c97e91adc082665844218f9a7a1ed85e66929a3225e897225f8bde39d882e69a8ba232f909a4278fa63f387061b085e219786b613984e24639a612ecda7a69087b668c8082665842225c89fa278834e610918a09f98e62ec9a527cea34a1f59a623739a5a36c823e4d34bb31ed834e610827e0d19a7a0209996026844268c8972263844a04e960a03284b267649f769e8e1269248031ed9a4a0209996200854a3859a69200c80264f9a421109a3225e897227e89fe278a15e37481da5c498420e084e253e41db68e9a4268c89fa27f99da1a384b207647b71ed9a3269089f62ec84b25c499d92ecc7b625c89f68d29a5269088026278442692808266589fa27f8bce64f83ae50f898e69e863e2ec9a392f3c08266587b602391852ecd712676868e57b49f702099961ed808e25c897e45d9a326909a6213988026279a4a27e89e264f83ae3748db65124803110808211299951edc4420209996112989e610805e68c82421108082665897225f89fa278855a1169a4213889f6191863a69e9a3a1ed9a623738db24b383fe0be47b768c84e2020999611785e61088802368810e69c87b66768c0668c84e22008da23418c621e68bb23a28f9e04286ba02c865e0784bb31b390da0428e923db85a927dd84268c9a421389a4a6278442020999627f89e264f83820eb834e78f47b768c87b67e585951edc0ba68c84e217980826658e8a3e781021ae834e19887b664f480368c98567d29a72676859615c8ea519bc27266e444325f897a2aa8aae11086ee1c385d9177c97225f89fe278a3d5110c97a25f85de19b8442690989e68e9a4a020999627e89fe17a868e309984202384f28b6444368e9a4a020999627e89fe0268c32690868e17a844213da275110c082665809a200844119bc97a25f85de68e9a4a2ec897a25f85de68e866e6279a4230c984202099960269a3213889f689d8bcd27dda4a30c8082665854a69a880213d99da1988e165a848036108082665854a69a9a6202987fe114a27e5ad8e1e69e47ff25c89f627887fe200887e2f74c3368c9a4a0209996026842279e918a69898e62ec9a42139844213c99da2fa856e19895c5110da3269884e60209996660844119bc97a25f85de68e9a4a02099960648c32610808e8b684f26769a4219885ea692866e64f83ae51f4c3325e897e1779a3a6928bb2309c0e6692808266589fe2789a42309993e0e083ae0d39361309c97225fa0452f3da62039808266589f62789f7e69487fe1ec95952ecc5ea69047b718e9a39183cbea709459715c9fe1043cbfa2f340a725c87b5024d48a0b096c9020da4210c80a667684260439a32132809230180823c78f163ea8f6218385962ec98e615d9a721548bcf25e89762eea2012eccc063999fbe19784fa1ad98420d1834e64f8efa153460f68c8bb263980d61834bb3089822e08d823e6279842696808603284fa11f460f301849212684fa19798421ad82420d1834e467989d020da32) (ReplayFast.packedGroup 6 0x89822e63d81070f9a071004c106028815a0049ae267a856a27d9f363d79ac612c8599004dad2041815a14585e625c863e112845a0cb80126559b0267b9b0a01b83ae27d8f4a3d48f323aa859606881ae614824a20b87be2f79aed004c1066b4832e112801265f9a220eb856212c9429004c1066b4832e18f815a145897215a89f63d49f363aa8f5e078829664d9a2a684806e0eb801218e81ad0a5c1066b4832e15a815a27d9f363d781e23d28f32116844a14585e625e897e2fd84b216584728d795c2197822609280b217886c2435996e0a5847e65a432f18f815a145897267e9b2e6cd9ae612c832e4539b1e61680128d29b110eadb0a2639aed041c0a20419ace17983aa105815a6cb9ae666b89f67eb81d9105c63e6cd43ab0418426145897a25d89720ea84166c78c062f180122a88b8a6c48cc22f7441734786590eac15a0cbcb966cb9ae627d832e2f98415041c0a2056810630183aa65f996e15a89f67cd8f5e07899550eac15a0ea86c216f856a27d85ba7cd9ada3d781e26b145bf25e897e17043ab0eb806e05685161798aae2aa87020ea90d63f28fc23f486ee172856a1599f167cd8eaa648852a06881f62cc8242111988613c99d1041caae02885161798aaa04185be1b086ee17290d615a856612680d664845c36679ae116fc15a145819216e9ae227d8f523aa81a2090984e200854d16ec97a25f999d041c0a2056897a25f994e65f856a27d9f363d7999e028994e172849a12380d61279f9a63340a305685161798aae2aa85ae04186c61bb83aa655864a16e997e15a89f63d29f363cc8f5e17181e264d996e30184f620080a116ec1061b18aae0648aaa14585ae1bb83aa6559932194815a16e8be22fe8c1265b99361398562198a30116ec2d6156445711789690eac15a145819217983ae153844a50c90d616481a25058701041c10610c85ae19242d725e897688141071799ae60ea992e0a48106663856219887b63e085c22d18b4248b9f5216f41070ea992e01b9ae616b8656041815a179897211599d227d8f4a3d48e8e3b28eaa16e983209084e20d3811206982d61e6882e1d1876666d45bb056829206486c214585e625e89721558bca3578da216e971267045bb27d8f4a1468f7e15a84e616e8be630b8e2a2cd8b2a19785c1115c42614581921b38986032855632a8c82115498767084e664b89fe27898320e085120d3a3864e3856663546cf04385550eac5ae145819225e897610883aa1b386526cb8bda304896b2e2883b3208559200c4f22a646cf1b3856267e46cf6b983aa1b399f91edcf363d385be2cf922d1b3c6ce14580191b3c66210885e625e89762f49b2e3208b8a2f885be3cb8f7a7d3922e2d185c20a4995d0eadae6056856a27d8f4a3cc83aa17199f918ec70668145c712c86622fd847116fc4b219884710eac15a27d8f52333844a117845a16f8c060ea45bf108815a145841a25e897625c8b8a2a88cc281a995e6c4806e0a4872e39e80b212445bb31f89f62f98f563f58cdd147caaa703444312e99c1041dae616b815a10685e604184423c481da657806e0a4851e17185ba2d38b46197866214a8f4a39b80b267e85233048499147c41a3e18f823d3a3b614a851e31b8b4a1588e7a02c99fa115c97a25d842630484922e284561958bca67244437cd86ce14a851e8a28b4615885be171865e0a498ce0f19935041c1066cb44171399ffd041c15a15a89f63d29f363d783aa041995d076c0721328435041cf7e7c5815a10685e601b829216e85c619786622cd8b4e1118e6e02c81da1278105076df9a07698d6399998d0eac56a05689f67cd8f5e6c781e31398599076c44a041c1e267e40a327f89e20e080a2621982e15a90d5028c24213893962c7834e65f4013004801b0648559004c44a108810e02081da2eb80761cb815a1798bc6106897225f841600698526559ae66c08242028863a31f89f66b18f4a1b18d063df8e8e41d85c62f88012318879a04182f9006c1da02084220438416056801a0a582420ea863a8d7997d0eac1da108810e020841600682960908bae1cb815a2ab8aaa1bb8bc6108897a25d89fa27fa35e6cb9ae21b18d060ea8c6e2e28c061a39a2219895ad0eae35e106852a8d6a38a3d2856264890766888be27ef42970208aae2aa988660b985a15a863a1bb984e1b19575006c4220438bae01d815a1798bc625a84e212c981a621982e60e985a31f89f618e8c063d28f563d3984e3178f7e7c890c23f386c63418c623688d361c085c60068d3a1e68e2238283aa0a58bf22fb89861d2883a40e4417347898e27889fe0ad8382056897219484160eb943e4da84426149b0209089f67d081a1110c97213884b21a7983a19e9495105c9e227f838225c9ae66168e82138939d076c08205685e6108808e13f81da0438416110852220b88421ef87b66c647bf2638076020815a25c83ae2008ff21ef879a2e081a23a88e9a3b29f360b789f60d19bea6d14b8350f8592)) (q (ReplayFast.packedGroup 6 0x36c9b35078c19211c8432028801a110844607883ae1129445111c01a028847211081922a28aa610c88ae11184ae0eb847a60b44430648a8a2a9843222b9b266c4844221284fe57944af13f808e0648a8a11c8aa610c88ae028801a11183ae65f99766598ba60cb807642690a27c88eaa1d2879a1ff92ba069827205598cd11ec1922a284722a9843222b80a200684460eb997e65d847a6598ba60cb447b017824242490a27e58eaa16581a664d815613d8c067ef98cd111c44a50d44436c9985a6579b2e6c482420178ba6212832e42690a27c88e8e3aa906e06981b200382c204040a30048082110854202884a212c99a5110c0a212884b266980a212e84b200681922a98a8a11099566c09afa6bc83ae15c843222b84466bb444302884b26b940a311080a20648aa625c8a8a11e84ae2f79f3a10c88aa68487d613a983912bc0a211e9a1a110993601b801a688849e1799a062e9884a0cb909a4289f223b28eaa34f99fa68a83ae18f963a06c99ea637824211682d21ad983911ec44211cc0121508081110c0a266384ca67b432f31c9fe902cce0e32b40a710a897a25d80a5028c0b20cb8c0611080a2670444313284d26bc432f02c849e2a6832d0eadc06192432f0cb983213899a50cbc4ca13398510b5d9ae1329ae502cc2d620080b261680b21389ae502cc01202082d60cb80b2127801a10a81922a98a8a0eb83aa8178442621987e61484e661da3c210c982622b986215d84472129465110c97625f808e62d441f6d38e1e6d743ab0cb849e13884ea0ea83ae01b819218f9ac66bc841e0a4a3c210c98fa1109aed0eac3aa6c2444305580b658e872e7d143ab2a281922a989726bc843222b9aee6be83aa387884a5ea44332a989722a28bde7ce87d222a432f10a897a25d8c8e2f48b890b5cc060b584e213a9af10b5cc060b5987613998510b5c012020808e25d897e10a80ca015817e30182d664584e663e42d730180b2006832e6d582d66c7432f02c801a1399b026b982d715d83ae51c40b302c8c0665b84e665540b3179801202080b2200982e138995502cc49e10a897a25d8972068992e13484ce65b982e8f08c068d298ce659815608b8bb61118f223aa81a607880a7323a09d006c0a60069955029c01a6b980b20eb80a6004808210a81923fa855e043801a06886c20b5832e11085e61c084323f2444312884410cbc5e60cb998e10d8f1e3f387010b5cc120b586590cbc49e8e1847902cc0b20eb832e11c80a60048082064855e10a810e19682d6304847b66384d2684447302981a200685e663e963a3a884337c5a382669432f00680a60688012020842a10c84a217984363c58f620cb98f910cc192635963a3a88f3210c99c2115c4ba1834433043855d0cbc22e15b859d02cc01a6b940a7004808210a8c9a029801a6bc995625e89766b983ae112845e2e28c1267b84ba51140a725e89762fe8bc62e2401b00680120208c9a10a897a25d80a630480b1029c01a0048082326842a25e897602980b31178b89029c01a004808210a85e625d897e2fe845611c86c202999fa64d84320eb806e3f48fce3aa8f6a58e98de05f845a01580c216a824260e40a711c8bfa2f8801a1158012020842a179897625f8542112845a14b805602c832e03084ae029996e65d982e2e4824201785aa3d9851a3cc8e8e30b847a1a98101029c9e227f83820648aa625c8a8a0eb9b1e6c9985a3a08242029926e6c4827a22a8bdd12bc9e227f838227e935a1b6868e50b8662653834e613432f1b085560cb81da0eb8fca3cc847a19786da12b44732fe8456006801202089fa27f8fea1128472155832e0eb942a15b99160a5863e1a384ad0cbd9060cb9b1d155d8ce0cb996d12bd42e50a866215b98f511cc45667e9936637806e0eb963a7ed85b5115c4b21399a11006c01a19280121b6808110cd9fa64d81db0eb8701006c012020842a326865a006819215782d630484ae1418be206885e625f8fea631865e10c81da3c48f227e58eaa1159c2658e99fa0eb9935115cfa2645443366b992e635998e0eb856e50a441700d8cfd0cbc22e62b41e365d884a659401b25e89768854013064851615380120788c12006842e145819225e897611541e306481e2006842e004851627e89e26b4863e112855a0438dce0cb8472139843251183ae10544736c79a120eb84b2511443313987e10cbc9e227e8dce661993665b84ba1f8429727889fa37384e65128db218941e3006801214581e2655842e0649ae666983ae25e8976112845e1568c820438b8a5119af230484ba67b41e310c9ad106bc19232a8555068c07201b992d028c4e6669401b00480a20568516064897a25d994e6b381ae6b5824a0688eaa3db801a320854e11784222e2810e3049ada67a856212e859d06bc0a265380126b383ae01b815a145819206b81a23a8855a14581e26b6810e108854d078df1617981e27a599a1078cc8225e89761088bd21128b8a30499ea15884ba50a41af) (ReplayFast.packedGroup 3 0x8b84450a5c1e20a581921574297078801a64b801202099ae0eb8295107d9d215c94290a5d9d20298c06663857251c41e3112829607880a200680120208542107844265b83ae511444300680a207882960048082150841e51183ae65f99761108be62e4832e84d8c2d110c97265f99766598be62f79f3a20b879a84e441f25c9b266cb9b1e31c8be62e48c2e420904e0cb8cb21c19b110a5c0a2112845e00480821508da2078897a25c8d5e0a5996e6618db26554297368897225e8d5e11083ae50f944e349841e0a59b0911cc57215d98dd111c57658e9fb616744436c79ae6))))) (q (q (ReplayFast.packedGroup 2 0x44b9859006c5e6004808202881e2068829610d8f163d89eee16d81e206885e6028829610d8f163d8801a0048082648859a0ea84710a5c1e200699d20a5992e06880a20048082064855e66b83ae11098d6117841e66381f612bc70e7bb447b1f5a119117c64a7018505111c5761674443) (ReplayFast.packedGroup 1 0x3d88012020801a16a85b60898242633912e60b401b17980a207881a20a584363c58f623c78fce004808200686c216d81da64185aa0898242)) (ReplayFast.packedGroup 0 0x13078819215785e602881e2068829610d8f16)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,14524141822477),(5,14315832778760),(7,93238),(15,17556679805063),(24,4758338403678032390),(32,55399466),(36,14592701903381),(41,16317849118379),(43,24467784246),(44,25029621634148),(58,34290919637),(59,11969020128410137),(65,32132898959),(67,16455825729186),(68,9293627408785417),(69,105667),(75,316277814881493060632754023989),(82,13766483845257),(83,38401752601),(88,20493046666767),(91,14039614823044),(94,20841569926),(98,27702433451),(99,114357),(101,8989155071185063),(102,11759150042456590),(107,22860061197),(109,20493045880330),(113,1894291770786889143430),(117,10351839440555529),(119,2256062971932064281),(124,8530729735639207),(125,24471752335),(129,3735817411837107844),(130,14321487258247),(132,8740596324591768),(133,2181820919266419214),(134,27690344591),(135,5174290599591316502),(150,23380213643801),(152,4902736442195976712),(166,8776741021372569),(171,16174088808091),(172,2994456709839385),(174,6677218475537),(180,4973807084423358980),(181,14521837052457),(184,2182562408059122193),(185,595841864647958121852769412),(186,1064788298824954388),(191,28501422229),(193,9855477985060881),(195,33472999081),(197,32002907849),(201,4439367835569164935),(203,12814753958234637),(204,17075374246100),(205,8322989976095),(206,3876957330356753),(212,19248976242696),(214,19257708261908),(217,8741764417802900),(219,12528190827145),(227,22349963628584),(231,6838640511356036),(232,32936921749),(236,20563795167275),(237,19524392069132),(241,32125832847),(242,17139791923348),(243,19664385883674),(244,38394410006),(245,38394411534),(246,65392839),(247,11284102795815),(251,10396005897350),(261,32126883463),(268,8319551822711436),(270,20079522631717),(271,39209685029),(273,10703683564085263),(277,20217631886863),(280,15692244011652),(283,10347922430381574),(285,10351220965264902),(286,14596634151561),(287,4204719950711295108),(290,24471752326),(291,30917873831),(292,30914203270),(293,8425107223826569),(294,30917873286),(299,31857661583),(326,203625),(327,66968787),(328,32125832838),(329,20492643227146),(330,20492646372874),(334,31455794826),(357,20218437193225),(365,20897308089869),(371,19657938711054),(372,12806297577106),(373,16655125670067),(374,16654588274322),(375,14524008960132),(381,32795871285),(382,32792193077),(383,12239596970005),(384,17556672978634),(386,21245010063),(389,812973870064823706126),(391,24265906470417),(392,26213949583),(394,16798722586681),(395,4511531395053884570),(396,5848277203481),(397,4403895599917593),(400,32932193941),(410,21310568424486),(411,11565310743172),(413,10915271776422937),(434,8847524773337740),(436,21594708403229),(450,32125833383),(460,14256965449455114),(466,11406618723912196),(467,8775229331034760),(468,2165429058339360262),(470,3970782161124006538),(471,16798347274957),(472,5857215542374697988),(474,4758337853920645636),(475,2106899606564699736713),(476,15696547383940),(477,12529525874215),(478,6676534802969),(481,4169151857939541654),(484,4294759446736347274),(485,1163827537165161588665478),(494,6992122648472062980),(496,3912966606691853),(498,4439755275993715350),(508,1090054355677905436189),(510,8775229330510472),(512,30913940105),(513,8847113526539938),(516,9999035523676692),(519,1996002546301737705101),(521,27835835019),(522,66684558),(526,32139728012),(531,2165429059816541711),(532,16039071025805),(533,4403485692672529),(534,2264093879966087857288),(538,62232261),(550,4511953607518925965),(553,16245767637132),(556,1108699751950153960966),(559,24471752329),(561,11759152459979334),(562,8213794830510757),(563,896327513761860304401),(564,24753123389992),(571,16383207118022),(572,14321487285390),(573,16383207117966),(574,2198916836179791387780),(575,16383071587470),(577,8952247876610088),(579,20080727443977),(597,31320527015),(608,9998206727893516),(610,2238015589686994965),(612,11970670340647492),(613,16039741299332),(614,11971292036370964),(620,32805067465),(621,15147331848340),(622,16796599294612),(623,16796599290004),(624,4294759097229713034),(625,14872049166469),(630,58542121),(631,7786378383466204182),(633,10317281478887464),(636,65398935),(640,40143969296),(641,5922471102452356),(642,20217631100425),(643,66707173),(648,4263158245243418),(653,12523744291353),(665,83596),(666,14593003958318),(667,31998188233),(668,2649236575264828042257),(669,158090122471261836142235707780113),(670,32939009701),(671,5666519342739384861),(672,7786519121491432474),(673,3908838740741647),(678,30914203273),(679,17281662946454),(680,4295746193206367394),(691,4476813809827357),(694,9856644067895313),(701,15346766477353),(703,20080727443972),(713,2165429200485386756),(718,4511953607518947994),(724,34156376161),(727,63822540),(728,5232362016805),(729,4475326264253695640),(735,24754742676520),(737,4205110286611468453),(739,31316856454),(742,1108698586738673324548),(757,16863704746637),(759,28507736741),(771,32130567823),(778,3100077202878996),(781,24755145314344),(782,213845),(785,53310635),(786,4602520039787431074),(793,33347178664),(794,20553712291856),(804,8425243860378778),(808,23380216818244),(824,2003333144297623055),(826,4602202692574348450),(830,66707150),(831,32126883466),(832,3418942152129046),(838,17212950832818),(842,33341663349),(856,33216123572),(857,33350330548),(859,16383207119558),(869,34291176167),(870,17555458446986),(871,8174341519904796),(873,2784864855931409),(874,4088064381053465),(881,65399016),(885,1895107529059621928),(893,17074301029544),(894,2347050046295766572186),(907,31316856457),(909,26267917806702),(913,34291182830),(920,5849216727577),(921,31320526479),(922,4494257453208291508),(924,17144093698217),(927,33480855193),(929,17074569463976),(931,203529),(932,207625),(933,4439649310554549415),(935,201485),(937,20278834384912),(940,199439),(941,207631),(942,1984404021099373064),(943,37730663961),(944,217873),(945,14038137638532),(947,204565),(950,7191376240384649),(951,215833),(953,213789),(955,435012128997090793891857),(956,161565),(957,221981),(958,28359862925),(962,10106306498947613),(963,221983),(965,201509),(966,156453),(970,34154073259),(972,203559),(975,188199),(976,8142874722520726),(977,4087235842161177),(982,217903),(989,187205),(994,150285),(995,211767),(996,4472477100292633),(997,215863),(998,2289766986495570449),(1001,203577),(1002,204601),(1003,919640016068404809927538748),(1004,213819),(1006,5678834495882040346),(1007,222011),(1009,25028816324684),(1014,34156429432),(1016,4404105247473181),(1017,22348487510092),(1018,32126883471),(1019,207685),(1021,17139791915673),(1022,8811378325157022),(1023,7516303143849202714),(1024,7931148401453197),(1025,2289802721431404061),(1026,2127673134846066193),(1027,4367592539003115170),(1028,17139789556377),(1029,217935),(1030,1206513730503194565161998),(1032,2092913033848825864),(1033,215893),(1034,38400704026),(1035,8597056272921),(1036,7508385912398476),(1037,1442842864416726028),(1039,7083676930625537058),(1040,199535),(1041,204673),(1042,208745),(1043,201581),(1047,9857678891561489),(1048,220001),(1049,27968486544),(1050,9858297369999897),(1052,20492642438671),(1054,66699310),(1057,5848679856665),(1058,6274522838491174),(1059,33344781870),(1061,12806295212199),(1065,208749),(1066,24202299085329),(1067,188269),(1068,12531014640778),(1069,3419217037377049),(1070,10915890115400217),(1071,4241209726855632538),(1072,203637),(1073,16455287541928),(1074,5992769762910255),(1075,8174409967804551),(1076,8989296944317602),(1079,213885),(1080,4087236378506265),(1081,3241089569141268),(1087,2092772301066222106),(1088,33480354509),(1089,30118296093),(1090,66699459),(1091,34156429358),(1092,11635914777229),(1094,21243959945),(1095,34290911897),(1096,11407237869474308),(1097,17556942718616),(1098,7931148401453193),(1101,9291426235685385),(1103,1894190602793263113),(1104,14592593963652),(1106,7826077127374507),(1109,3908425618299401),(1110,5268521353662712324),(1111,3211774283601949204),(1112,187175),(1118,4494115958587740834),(1128,6415946472304277),(1146,5844391791184921),(1148,17141404632728),(1195,30098126969),(1196,32935873173),(1199,4367838971614823586),(1200,34156429340),(1201,30254925972),(1205,17556546373836),(1218,17139791922840),(1227,14183645126737),(1228,32796665001),(1263,16379169266741),(1268,22279223282185),(1276,7261744984531480),(1286,12528158519831),(1294,34289051282),(1296,34290919577),(1300,33484804777),(1301,7473132517743644),(1304,7189316268007562),(1312,10739493943953448),(1319,3418942158421533),(1338,31186047624),(1341,15965644464781),(1343,47270111824),(1344,122591),(1347,1102436881185352412123286),(1355,1750498178957590033),(1364,3418735993697302),(1375,3418389583510041),(1389,49007579173),(1391,30106267665),(1392,10351839440555526),(1396,17140997254809),(1397,17140733544596),(1398,4087236386372121),(1402,10699422553873929),(1406,6907838317230127),(1407,31736820900),(1415,4263158105258521),(1421,17488091893800),(1423,3736558609911311),(1424,15696548432516),(1428,7049264363806857),(1429,16105365117066),(1447,3416945937627673),(1457,617697189192353161162038324),(1470,5851894029242888),(1472,10033596720490504),(1474,3212414817978829845),(1476,61165193),(1477,3417011429583892),(1478,8601029356923560),(1480,4087236379032089),(1481,2272956331818542517910),(1482,54075535),(1512,27417975433),(1526,34145354318),(1527,34290913433),(1543,32808217284),(1544,8316999641102392),(1546,8741420820416660),(1549,60904099),(1551,34290919649),(1553,34291142295),(1554,30255718093),(1557,17074570515112),(1561,6705727163172155956),(1564,1876317633397928465),(1566,19257708261896),(1568,19661164658193),(1570,11564908352134),(1572,9859944751049745),(1573,9857678894709273),(1574,4403894786731016),(1576,9997661133616145),(1577,2202018058281445919),(1578,4474125576585374259),(1582,12674015933009960),(1583,20218434833935),(1585,6556824489765010),(1586,1996074744839839223940),(1588,8317831791015984),(1590,5215338674550832),(1592,8598475693652016),(1606,24337796232),(1607,21244223109),(1609,12531143864889),(1610,19661701529105),(1612,47531668),(1614,7048438627709449),(1616,17075377105061),(1618,7048441742037636),(1620,6556683961446549),(1622,4186388964260782212),(1624,4186389789565591684),(1628,16383072345223),(1630,17075375810764),(1632,16860475116164),(1634,17075360851621),(1638,16864779537037),(1642,33350342356),(1647,8954112449541300),(1649,33350342324),(1651,62246604),(1653,31869474987),(1655,16310719302276),(1657,23380216818196),(1660,16039743163012),(1667,31722918540),(1669,31724496548),(1671,8742587437762696),(1673,7931148401453188),(1675,7825802244214951),(1681,10877042236038),(1685,8601641915345572),(1689,130614),(1691,17073757835401),(1693,32927468181),(1695,6415941900726809),(1697,31858448010),(1699,10877042234505),(1705,12529670626952),(1707,2291601657314299973782),(1708,7297070828166278),(1709,32808217236),(1712,33350340276),(1714,5047132831447527958),(1722,4511425703411480624),(1725,8742039295707284),(1727,17074301029576),(1729,4475925569089118857),(1731,4400728506266315289),(1736,30256766665),(1742,5174431337616544794),(1743,4602446780528421538),(1750,8354461990884038),(1753,30254925845),(1754,13449173917015599),(1756,33484826837),(1763,33484810933),(1765,34290903733),(1766,305071053644831502460243746953),(1768,4475677004299309190),(1770,147229),(1771,12389946037892),(1773,12529670623366),(1775,10104245042033684),(1776,10505161318092839),(1778,1182753896725525078029450),(1781,603204246493442935081223322),(1782,15489718126728),(1784,6838365632402564),(1786,14389258301577),(1793,47011495),(1796,8601357543961),(1797,17143962644659),(1799,13491068016645),(1801,10351221367918095),(1804,9434636551461380),(1808,8172963624935453),(1811,2996169743511343652),(1831,34124132910),(1838,695101283856005155455249425),(1840,4422057950488651924),(1841,7330603511881781),(1851,4087235848452633),(1853,4421952740031300779),(1855,3753900662279150140),(1857,13491067975685),(1867,33476144821),(1870,81454),(1871,20901605429261),(1873,5857215541300956164),(1874,5444222416683541006),(1875,151309),(1876,16861284100275),(1882,5849203632786461),(1883,19364910217),(1885,37557385),(1891,4370504641169929),(1893,2711330852710417),(1910,4476100595728869524),(1914,2254795509901572634),(1923,48883879500),(1924,11497396838026),(1928,28367202948),(1948,14038809516682),(1950,31320001161),(1951,8811378329066123),(1952,11979542804607061),(1953,8706509853774489),(1954,10915478337514006),(1955,38400704029),(1956,17075374771400),(1959,196383),(1960,147225),(1961,1587239527471389704),(1962,59087561),(1964,15489718391438),(1965,16383207117454),(1966,27836912270),(1967,2032968233056112547972),(1969,12527378382359),(1971,6556824353924638),(1972,39338662952),(1973,4439367835577029255),(1974,32138435755),(1975,4439755275991616150),(1976,16935246204054),(1978,10106306634208282),(1979,31858448015),(1981,8741556645612680),(1982,33316723305),(1983,15147331818117),(1984,17073763356869),(1985,211743),(1986,2199871740576543769),(1987,26737658318351),(1989,203557),(1991,34154075369),(1992,203589),(1993,166669),(1996,8177645568496324),(1997,199467),(1998,28506688165),(1999,27432946341),(2006,6020686059509407263),(2007,32139496631),(2008,151333),(2009,14588969297037),(2010,2127673134846066202),(2011,39607098408),(2012,8597867883039),(2013,2310120247049694300314),(2015,26488164517),(2016,7188488948357770),(2017,8354875116201114),(2018,4277449768890374298),(2019,40143969320),(2020,187185),(2021,199463),(2023,49002339368),(2024,30255718605),(2025,2237627809432624168),(2026,34155126502),(2028,4087232486191633),(2031,30914203279),(2032,2584130318511991168525),(2033,12595029152902),(2034,33481140917),(2035,16317309628629),(2037,4494185362577526953),(2038,1163753641890538370178698),(2039,27836912143),(2041,3100080156195353),(2043,17131724417160),(2045,4511425704497862283),(2046,3970782161138690180),(2049,1749476389053805076),(2050,24202295917081),(2051,4494221511301360290),(2052,2272252536000769239688),(2053,16317849112744),(2054,16455825723560),(2055,20080730591269),(2056,146201),(2057,9893138809500692),(2058,16797136956100),(2059,16797136956052),(2060,8378010180539919),(2061,34289608370),(2062,8989294401258658),(2063,8777913827689634),(2064,59091664),(2067,33484288183),(2068,16042292236455),(2069,566865534806481813436712090),(2070,9857472864203286),(2071,30914203275),(2072,10919471986273814),(2073,8989020060222626),(2076,16452047937679),(2078,14592727389828),(2079,1968078747563299769476),(2081,9998691797842457),(2082,2183159165310745113),(2083,24201998485),(2084,4257248285623089190),(2085,21314997874214),(2088,2291601445794934246038),(2089,9998210895723034),(2090,34290919640),(2092,33484826777),(2093,4087235841634838),(2094,33468270233),(2095,11056628142729757),(2096,33481142455),(2097,5844736329932329),(2098,38394410009),(2099,849633063622406318088),(2100,4404105247472154),(2101,14868009003144),(2102,16042560671909),(2103,19533124090388),(2104,2092913037880341012),(2105,2273154701721233337481),(2106,6907566392113193),(2107,8670227180917398),(2108,8318658069502604),(2109,32132126375),(2110,33481125529),(2111,24202298038801),(2112,10351428197436934),(2113,3521809841659908),(2115,33479309520),(2116,310071218169265385156247110810),(2117,17144229513944),(2119,7329981267219013),(2121,14321487286926),(2123,7047339814490758),(2124,14679866991487556),(2128,171807),(2129,1206513730503195102030862),(2130,12389946035844),(2132,7047339143139972),(2133,8776947720344196),(2136,14313149439497),(2139,16383207119502),(2141,9859950664497689),(2142,10104240880494604),(2145,38401764895),(2146,38394409486),(2147,30112018996),(2149,17143954774676),(2150,2300987368113506960520),(2151,34131198488),(2152,34291184366),(2154,14592727393421),(2155,17475180741144),(2156,34138538548),(2157,16864778488452),(2158,8318658068952716),(2160,17133872687239),(2161,17144227934409),(2162,16383207118025),(2163,33481150168),(2164,4475079208995975240),(2165,17075374756020),(2166,6348117532304500753),(2167,4087445900257821),(2168,2291221660998252653085),(2169,38394411542),(2171,13975077886396932),(2172,8211797773416504),(2174,31871062732),(2178,12806297577127),(2179,4602343361617167522),(2180,19660086717457),(2182,1749511779584326164),(2183,33484294825),(2184,19735533097489),(2185,32125048458),(2186,4902736167321215502),(2188,34290130107),(2189,159513),(2190,10915477798539807),(2192,1984368422127414289),(2194,37729615389),(2197,33484292791),(2198,7047339142091398),(2201,1750498175462418449),(2203,4406098106530329),(2204,435270455049298007042056),(2205,16035841395332),(2206,10104245042033676),(2207,32943220404),(2208,19533124090380),(2209,12390349482628),(2211,3241092522457625),(2213,24754742661160),(2215,8213862748890262),(2217,6414433838246534),(2218,7360210972455958),(2219,9859949053882897),(2220,38394411545),(2221,3357090207900396061),(2222,34129113616),(2223,14038137640073),(2224,14041762306697),(2225,8424486197076111),(2226,5173551107811849236),(2227,10106306634212378),(2231,15147331820165),(2232,28642218644),(2233,34150087289),(2234,4403268670215762066),(2235,8600477307580562),(2236,9859946764315668),(2239,14041762306692),(2241,14045251968653),(2244,7754676515709577),(2245,15973836477092),(2247,2253878925622256140),(2248,9636994643980),(2250,31455794831),(2251,31769116),(2252,28494080647),(2253,28494080651),(2255,31326309001),(2256,44385928),(2257,16249252304548),(2258,31328406153),(2259,2199205067248520760457),(2260,32140282060),(2261,10736458318222340),(2264,3908838338076685),(2265,20149464254540),(2266,14321487269511),(2268,14663736976548),(2269,8775843361131652),(2270,33484820633),(2273,32122162831),(2275,3732916477632527),(2277,33330086440),(2278,17074301016232),(2279,12803069782666),(2280,33344802856),(2281,17140329846928),(2282,11565311006345),(2283,17474106212880),(2287,16040144767620),(2288,31316856463),(2289,33484298981),(2291,5388629661773728772),(2292,30922330279),(2294,5666524780453983773),(2295,6597182617747481127),(2296,17144220045977),(2297,16450705760399),(2304,13449173369910831),(2309,33484820681),(2311,55440062998)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30529,get4 s30529 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30529 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fd975e5e1871e0078dda7a8a2ad1ffe1863bf8ee68a0819243786fa3788b1e1458ae282a8d1e1ff8e2502bc82e02b97e12d0c2be2b640af02b94c922cca922ac88a102bcb4234d8d3a071871e1c895563768efe3ec944234797ea22c80ad376c01e8619555373c31a6244b432d08dc31c781c52d0cd365e9801e07193f65a796ca5fa8b421c88b1a1034b431be8de20c68aca07283f6555a1862c78b425c58efe14585ae0ad90de3eb4db31c8840d1d3c1361d34d5f23f8115345c716071cd165fb41bb06e81c534fc87e1574d3b5fa8e565f94d3734597ee1c5975d345ce4e5fa4cbb378a3d90b8c9160b84cab892987931ade8a88d85b930cc55e1539fce6754c2706291492fcc6861a297252fbc09a89d4be377485767204b9b01a8b992f3c59675c4bc31ce873e23b8115184c28a14345ff0c4825a907901d013ca3e7f9402f00b804e0be993117cc91e34045eb17c85ea73945f317f85eb17a861217c9ddd17adcea17a9ce12ecc56e75c42eb0af82e92e5ca6280f8dc92e0caca8a34b4f3209f1d2d2c13631585112d1cde62d0c39a8b3814d2cdc02681e4b2b8a18ab92c7c39a7baa1850cccb560cc49438108ae629089722c29efe04f89426c887d64b1830a8a19bc92abcd829054aab8e596192a9de9e88449ff2db9fa925dd62a25d962527ec7e258949f7393958d273d93a4e9496b584896a58949872ac8e3e23f497f2bb8a4a80a49773929621241c7221f8d506584a39600795ce51187e2241961225ace4e58a49075108d1e8618efe3ec88b3378838a1be86d61458ae28618efe3b990de8a08e2606487ff32a85591f8c6fa1ff87e21be8de20e28ae20c7a18610d97163bf82b63b98fb230e90de8a086d206485ae22c93926e586524e78d1e5548e26328890232a88461d088a64e648b31be8e625819b9656747ff1be8de20c7961286184365c58e4e3bf89060ad93ae3ec8e621b4960e16b8d5619447e34e8902e398959a6e596011efc5d67548d1682c47b729598491dcc2fe450864d1d9c9fa324a03d1c1d17a37147032e980761d246c72f09ede2858c5a2928771183ca4a28545c32bba0f10fbc0d20fb429729687f5078c2361598c6a05841df1be81dd06bcd5a80b409339593f900cc71e02491ce0a5809282385c200c81e206b86fa2b8860e44e87227dc9131183c42e0af860e45791de1c8840a4608656445460f0af91b20ba872245f41af03a9151024c1ae1c880920a585c20788dda1c79386172c43600741af1c785c202482be078803200785b211c40eb5a7801d024c72254785c20a58a923768dea00c81e21c7860e38e86fa0e58ae237b801e4f191d286190e63bf80923ec80ea17286d63478b8a14581ae39c8441183c6fa0e5951e2b896da18386c64f182f60ad90e51b3c69e00746c734a93c643896c90f0cee2273a41d06bc6fa0e58ae20538efe3b990de0f081ae38946b7008a149085c1e608546af0af86aa3bb461f1878579195c3966ef992918edf72699429700c85c207884061c88ae20ff871e38f82965b391ce54791d24bf801e8618e567c196da41490d2876429737c8dea17586fa37b801e7dc85b20a59515189ce565b6460f39596cd110da76110430b0099bad078c5c200c8df2183863a5d881e21c8953d078cdf248392121bf8dea37b8aaa2a48b12395976a40b93de51097de298911e0788c4a45e81f2318a29e35a965a1c795ce0c28b86007846a1a4862518ecdf218385c200c8722101953e40b93dd172ca4a17246275c29715183cdf25aa45cb1718d4e37041e337a8df207885d5028c69602845c337c94ae1c7803252287225079f7200743e305394ad04bc3e28134033537872200c96de1708dea37b8df2376871e10185d6172971e5d9925249397de298917a04b42977879dde15a85760a545c31709565171cbc22efa029170c0325b7871e02b8df237684365db441f1bca28d00cc0321c8860e5b78a322b282be37c871e1078c2a43986968ad441f550969e54c40331c896de18382be37c80325d9955e0ba871e5c740331c896de18382be37c871e10280321bc95425bf931e1a58312171403338f871e1c896de18382be37c841e00c9cfa1a585c25bf441f1c782be37c862628f86ae37b8df230a9e36779841e54646270af977655b82ea5cb460f5b7860e1c89389183cdf24f98dda1c784364f545cb5d9955e60085ca5c745e3877976d172c6f262945c77658c2a5d38a3a7aa973d170c2be559871e0ba801d16fc1ca40c45bb1aba2f115ecaca42a455702f8bea15b88b10f8cbbe37440333608dea37b8aaa2a48b120bfa08e29280326dc8d4e2e28dd28a783e246844c72f6a03911ce0de117cef21b442f72909dd900cc05200c87360bd95d5110df7e2f69cc110dcf0a7a3441f15a857676fa32a72643ab15e858276b429b75f85867804297724a32a76e41e337a8dee2aa8b120ca8a6283e90d245ea29e0a641db6f484c677e41a3298a04d028c5b2782401b37883963ee86d5) (ReplayFast.packedGroup 6 0x3a48f860429e4a1e688510b4c59615c8f2e7e58f163d7859e0939d5a2439e5102dc55e0b785520b49d2677f9d7e0199e0277d81722439d8e3c78f223838faa3fb8e927818f862ef9df2027885259083a21e6a04273a876a72280b608e81091dace661978d9a779a2e618686b90b4c55e0b78bb645482d2799876a75942d315782de154913a0b4876a2149e5272b9eb6428513b71c857651c4f3f0938236729476b157855201982d22ea890e2148f221e68e921da9ca6093a1052edc55e0b78bb67999e567598baa09391412edc55e0b79446039855205c85020358e6636694e244e8bb63cf9e5144edd5a3cfc24e09a928d2edc0662ea9d8e39394d284183fa089820d0b7cbb60b74f1b31c8f3d2edc9961548bb67499e02019915a3c49f9662f826e7224bb72ed917644e9cb2759856e57a80663c6915944ec5963cb9f963c58f5e243844671c4bb77999d6216580667d8915917bc59615c9f6d0b7d17645489961548172453899605c80664568f1e3c88f263b38e9242982d277c9c8a77f9e027798bb602d8c720a18cb2073809673a861a0d380621d182dd0b4c0664568f1e3b3817244e8bb64519c9a701a106724822617b82d279c9c6d0b4c34e0b4517709b8551459c1720359fc6399515f7289cb272b8bb63f1515375f9d1a76a9dae71e890e3c6844502cddfe7809e0631c80b109bc26e05c83e67e0514f7499d567599d4271c823601a844602d8f663a381020d39cbe0258286073514708d914544ec0667919df27288baa44e51472ed9143019a10544ec2368414277030827544cc7ea42f512f3048c9a57f849a1c98cf144ac4a22ea8fc615c90924269f967c595c20008afd11fc0ca13e847d448cfe64f451171f49f3d11fc0860a0847d2d8c83e2d850db01a9d463e14f3f1658f3e3e7444708d8445435c07621287027c981b109dc27605050bf2fe84fe83650a322e94c5427c7163ca40f74a394b603d936d41dc8e67b6506f105852107ed06e4a281fa4a0506f07981ea51a503b3238c4640cdff614e42af0ab8ab934dcd828e98d3518ec63a522501f0e69b39406c55257f901331190bd37fcc9e37f50030219959376c9da3764ff36ef85cd3f5c5925844f5725c8f553f4c2b60b0a19602b4fcf1aa869656c420b33596c106ec81624d820a06e4fcb6f49df61ea9df13f0dbd208a9c893eecd667814c7f31f80ba2fd857e337c4763cf8cdd3e8d65244a4ac32908ae68b781ce0c29001233cac22334f9f2fda3dd23ecbc223e412f362812d1c0c84a1c0463f18f998903bcad603b4f8701a9121265c09e2654f8305f9d752a1c56e2a14f7f1bf9de93dec91661c4f6f2b98a42157855205c87593d5de7e1d64d5b22e8586338475f356875d171c5c63164f4f0bc89c506ec1ba0a3419b33581993cdd0aa8744f0b1ce873e3574ef36549bd5120c33e120868d3b2cd563b248136ea88113bbcdca3718d863184ecb27c8ec93b8c9726e64ed37b581393b2cd563fd82ee4049fee8cf8dc53b1c9724408aee201a1113aac9727f39f8911cc4725b34e9b23c811511cc5b20af84713a0c81a80f4e7b330965535bcd6e1934e772f4a315248c84a767426324880fa0984e6f6369df138ec5321564e272879789388c46a6a29a2e75e4e1f0b382c24f14e0b0d582462604d6f7a0864924cc93235b4ddb2858f428f447f335e8b021fc4cc733192bd117c45e8a04dc37ae8cc9345dc8a80c9db50a6c29a722479700e83221e54b272f98b25308e03a86849d71f89619252c7e2542485b2529fa107bc80e07e901a275a145066c1ee06647ff153853221641c71289d5902bd4ca02b87fe0714a8f1129a0e215e2fe15447ff10187fd02bc1c60fc80ae21593365d797a6067955630897e9215c3fe071c1c6532481f6ed852f0088ec5071cd161c493f634581c602b97a6376933637097ea55597862158a525f2878224e9b220c58a8e23c881e64798ca6a3852e1569b5a8d44dc302b97a63769336067892203d955659e81e637085cd376c40a0714dc33c18ec20954d1707183fa5fa81c602b97a6345975e4fd95561be814e3bf8ee6628840a4cd4d3b3608d3784592d5345c38a0e59535308e31e59e43071aa8305071c1c61ffcd165f8477f35e9f69071d4ca5d793f65f8877e1c881c51dfd7e21df81c637080ae5e98dda5559f06414a00a24797865fa801e29687fd29dd05e88d90b91dfcd3a5f840af1df840602b477f1df80ae7aa978529ccdc635f8d691dfc77e29c80ae1ed871634d97e91dfc0ae0fe955602b8aea29da10e2408a5610293365f2877e4fd4a7702b83fa55593f602b8a72102933629d871634d4a7730897cd1dfc31228e8b061df8a7537cc1ea1df89164064c230b897f129cc0ae10293360fe8c225fa9eaa34d87b6555975e4fd97865fb97ca0c48a3a0538a7238c839a8904d375f98e4a5fb4c2302b83fa34d97e655593f62baa10e24087b67aa840a4cd97863608a563748c2261c97c934dc0ae10293360fe9eaa)) (q (ReplayFast.packedGroup 6 0x2e780020c8855a1d18bde7df87da10c8d220638d9a6e58e2f53894d2375ce4e5374d9b8288d5e2bf928d357c17e0fb4747215879a2e7832232b87462f884e249f4bd72df9b6e6fe9bfe6fb9bba31c8ba63e790ae0cb48570009f3e2e78bc60c8874631892ca30188551d1cafe8f08745215c8561388bd51d1cafe5ca88b62df87466db9bfa6ff9bee6ee884a15c9579356ddb2767898e7344d232f787d28104caf6db9bfa6ff9bee1c08c722128ba63f94be37129e324359e252f5dd9260884b64ae4bb76db9bfa2129bed005db6e09280152e7c00213d83224a38afe5ca88b651c8b7e6ff85726ee4b7f0909c627178f1a70d4aff2bf9b6e08b9b892bfc2360909c19236cb0e236914a8ca49175a1967e3959689243cdc68688d8237a8e690e8cc4a0c9c1420528a620c9432300083a214f832122ec412511432309a832113ac4ea12d9da51d1c746215dbba214c4b26f9474712d859f1389d91136d33a8eb9341133cfda8b992ae604447f4d1933a3959341111dbc66ff9bba158859a3d98f5e3cc9f366f044131049bf61389e2d104c4ea1399be50e8c002026853e073816a0c8c26e51c42df6f19bfa0589b8909bcbe215a856672c409f7729bf679681e272a4003000809e749826e0b79d7e1299de509bc26e09f855d0b7c26e03282de15780860279a966a78002127855205c842a04e81422978a6e04580560c88f422a642df09b855e09f855e104826d0a0ddfa1369de509bc09e74980026f484d6779409f000855e02781ca01e40b712c9d41027c002154855e05c809e0a09d6202d9d1a0f79d5e8cf9d5609b82da75640b7027828200080b675784e675042830008552157817213484a20a09da676aa33e767826e76882db20f94bd0a0c00213284d278b80b7000849e38b40b302c9ba613a9d5d02cc4d21339bf5027c0020279ba61389d41027c00213384ca6f9407b4a380671649471002dc4e13384a26ee40030009dfe7809d262ea8c720199bd2157800a77d807a20b81ca32c909a7c5843e77c886e22484461579a966a7855205c82d901eddfe7808c72749855e5e89c8a3569d7e01e9dfa8cf84fa77c883e579407b77f9e022ea8be602d9df201e90822df98ba781879a2f5407b77f8baa3c5904e2bf80b201e83a273a400b15780660009bd20219dfe7808c72749855205c82820738baa20b887e32c95b677c40031578552019809e002847e072928e0009d5a08f8f8271c4003027800a15781ca4a38552019847e0009e5608f8f8272c4003027800a15781ca4a39446154806611f882e0b7a16e53187a62ea8fc6424909a7e59f162bf80021d1859e71e823e768459f13e859d1e9de5208f9cad167cbaa3f1909a146859e08f891662e9ca9167dca67938d5e78a42db45282d911fc82e05c9ba66fc9bfa6ff912a6ee81ca4a3823e0fa9b89002c06615785520029ba609fa2c1002c00a157843b09f855e104c086215400b02780666fc9bfa6ff800a6e2857608f88ba1678f663d79f163ac8afe0008006080400b157826a019809e6fc9bfa6ff800a6ee855e15491666fd80b68c19bed0b4d2ea249967d02dc7a62d8400b2ea8c721048bf615c912a7b4883e2bf843a6fb8002002807a5709b923cb83a2413903e7008d2232b409f019855e027882e21f82d27999d666ff9e4a2ea843e3c990a64129e0e0b79cb202d9e5e30b8db678d42df3e085510b4c55e0278886219887e20b8066154817207282d266c99ae7589ba67558c722e98cb24298f7245282da71c857616642db0b79a8d0b4c09e157887e20b806615482da3e082d22149cae2439da90b4c47e0b49cae7969e3215d8b9e2ed42d32ea82d24269f1610f9ca27909e26357c5762ed48530b490924269f967c5843e2bf9d9e000874715c95c10b6dbfa6fb95b60b4409f019855215781720279bfe09bc0860a081cd02dc99611f9e4a76b843e15b9ed1027c55e0a18066154855e05c81ce0168096021809e6e99bfa6e49bee4568baa3c78f263c58ece429904a3d882d202d9bba7019bde18182920b6874662e9bf609b88512efc57215d9c792edcbe6375490f79198be7d8843d214c99611f9bee6e2843e15d9ed102dc572166406702d80662144447722a16e428406701980b61578446795824e072928d111c55e02d806620b81ca4a3824e7568446794406701980b6214de0220b9d2677f844731c84451dac73a35744472eaa366243406702d855e221886621f882e154817207280667999d662ea890e3c990a632c8c6e6cb9b3245285390fac3e67844067154855e05c806666c99ae7589d5631c8ba632c90924299f963dc85961119d1a0fa9c71019c5521578172019915a3c48f263c59f964298f62165844645782d26c99b2a76a83eb784914a0b7c3ea40642d32ea8fc502dc0b6039851251140b715782de02d80ba15782d277d9d2677f9e022439d8e3c88e0e3fb8e927818f8677c88520e8879a73a806277942d302e82d27999e56759824e019890e3c88fee) (ReplayFast.packedGroup 6 0x777866275f84f20f19bd272287b22e696660799545018c06273a504b77e94da36d9de5410dde61989d7d40fdefa781503313d90c9400c4aa6f44fc33f09c3d3fbddfa3f6c4c27794fc77799d7e3eac6627774f9f3839e0508ec23a72246071819ce93dec1361034f176f185626ee4bef0df83722854827108842a154478b3269eda209853918ecfea14f8afd019c78a5378f7a18e80662fb840a5344bef1c594ae37897de4db8d822b18bee15681ca1c894be50790b6247a41652d4bef52b85161c8941e0e69f091e2c0022fe8f7a18e80661c58aa62f18f163d090c61568a5a2fb81ca51ca0aa355999a0a187893c5c0023de80661c58aa61088bfa3608b1218e84f613f87221c783fe51c8f161568c9a7b68fea14e828e1128036011804a23785d20d0917a80d897a36f8a153dec63a3c6c40a38b463b18e8f1a51c4f432f190c62fe84221c58c9a7b6853a009804a6cfa2752a9c55232695fd18ecaa61c580021c8863a3754aa751c8aa63c6d28e16494452a9d4720008cfa0198e2e1ed8a563338f1e10183fa3c68dd2537928e538936e5078d723628dde5068aa638d4f1b2fe84f63ca8f1a1564f1f1548f1e3cfcbfa3ca4f2f00d802605145c37cf85c27ce4c273519b71062c18a30990313c8c71a83e840d3c7c55232695fe1c382e13c6c09a14f81ce05a8b25019cf1a5118856019840a4a34f1b3a188563b483fa1c5863b53794ae507844a18e4f1714f826a2c9401724c80151e2c53e09f826a1fd8b261e284913b4ce863b3c002375cdd61544e8753694de39294e139cdd6e14344d313484a212e9d5d134dd1a1349da539ac08e1088e6a371a00e6604e6b023842289d90be1fba00e82a4dd7326871657f4cdb71e84a271c495f11f895e0c84be725a907a16487d92eccbc63a14b1739c8dc50b9cb160b9480330488012c9cb26720856271e4b271598bb1254db8a1599bc524cc24e0909c551badc72724860671b43233cf9bf208f9b890b8c506304a31507cc43e8079e4507ad00214440030c881f21ba89325319eaa00082e2295885a4a384060fe80f65079bd207a808e8549c890b8c9325319eaa52d94da10182e24db46eb07c800221594d253791721088e4e53887228688d821c787165078a922ac8032434801e52b831e0e69b8e7ce94ca8aa889d16ccd0e1ba8dfd07cc32277f800216c94de07c8e0e78186471919a7673a94462959a966a79de6101840a4db8b261a786aa0d39dfa007948a6f48dba1168ed1191ca561129de65228406102936e1a5801e0c38d8a03d8dd213f9bd107cde0253491725378e0e3939e0653894721c88bda868871e1c58dee37a895200787e2191846a07c9d7d2c9c4ee1309bd275f8a070238a05191ddfa8688ab23609e021089de64348dd219184ee27aa34e6f4495337a8dee38a8da231c8422127917a77e8b922f98c2e41f904233688b6191ddfa37a8d82368842243486467cf895273a9df277d807e20f8b2516cc32277f800253694de3838e4a78194e218f871e1c59dde00794ae16c948a1129de61a89445337d7b65eb8e565ee468f6f8868d32bc84a2119df24459df52fdc5867224bb72fd8cdd0c8c3222ed8cae7aa87b6101840a29583fa52d94c64db928e50781ea28e83123de9cba8624caf00083222ed94d232b944653791721088e4e51c94e2164a1a2360928e2a48ab200c90d26e381ca7ce88ad32bc0022ed94d232b91721088bc63108dd52edc322536a32e5349eaa10194b64db893253182e310283fa4a382e2507493324c89ea61241b31f8944d06add3a0f9826d001cf623a781aa00181b11dac6221da49235fa97e239397ed1f6d34a4d18e4e4ce47474bb92f239592e50c8c0020c8874624887da2ed928e51194be02383fe102936e534a32e5368dc66608d565378bde3939822538869e6994bb7248806651149230c887da1568f8200087da13c892122edf725d847db1d188ba1d1832215680021f6850e2ed840a5348caf3718bda5378e4e538890f112890d2edd28e2bf83eb05f83e91f6cbb6536840a1f6410b01781092f8dc6215c9c352edc7460c8855a4a394da2bf94de05f8e4a5388722784850d191cdd23718a4a2f6864635a4b9f307a20d1d1c32215687463e09712248cd9a51c413b031837204e47470008bc60c8855a10887460898b9e45c94be2488bb62f79f7e3559b960fd8e692edd4462f884e22ed492300083222f18b9e52f94463198c5e536879a301892234887d9248ccae12d9c362489da939adb7274ba03e14c8729399e05e1248956008803a1c3a2760e9853a0638c9e2ae801300498b12f8dc4a6f99e3678c9822789805e06c8ba63ab90a60cb4b9f1d182260c88b9e1e68c5652f8e667129e322f8884687c4b9f00084f61d182262f183221089f3e2e7840a3998c4245c94d2375cc2237594e1399c3fe10294d24db94da39486a669994e1366cbbe76b856e72c4b9f6f99c4a78d9822764805e1659d4e06c485753687db8cb94d11d1c856))) (q (q (ReplayFast.packedGroup 6 0x1f0c50e02d475314180b51c0dbd26fe9bc6158859a3d98f5e3d88f327cd904e0b781b605a800e073847620b9e0d08ec23a77d46077778606749463b14080b50e3c7b20e393d1167c5861d444e72fe9075132c2368e344bb2c990c90a6cd9a0a644972fd9e01106ddfe75f9dfa7799c8a76d8b9210643b36a79a962fb432f1c8871681c863a2c940b702d832725a96261c5871e24142670d390e502dc0b675f82660b2dda61399d91099c4b62cd826602d9d7e76a80020c9855a70d8f8271e815608b82ca76c8e0e5fe93462b283fe0fd828a501956676890e62118fd25ee42cb79e9a763559cd28d280ae0b29d9e2e9884a0698ea23ab9f2242987020cb879a42f9dad0c9c08e75f9a0267e853e09f9d7204e8b220c99c7a76c81623838ba20ec426702d9daa12d8c661f79d9e2e9879a68099fa75f9d921329d1a0238bc62ec859e76b9c360cb8f761c040b702d8fee080c4ba12c9e2d02dc4b602d849612c8bde78c82661569c4a3e09c9a02f856e055822e1688f5e3ac820222d92ea0a29e2a1f090a278d42676b98da279e818e1798bc6023853e0999dbe158813a74e83261039e3a2988eca0dd8e0e3bba34a73e879a2629e252f7de7a0638bc60238bb269b9ae678c859e78d9e2a1569c4a3e087c2726449777f84b602d80022f7855a70f8c1e3e09c8a317828a77d87c27808f421254c5f6a59e7a063808e04e8c5e0c98f9d317d34606782325ee827677d4c1f2ec9a6e3e09e0277d87c27224bdf77f9a9612d80b679e818e2f1808e14f859e09f8da276d8c7a6a5818e179813a0c99e063838ba22c89c8a432907274e8f4a10390c23b28376350a34a39b4b230f991190c9cdba36f8325167cc6631787ee8a7827e04e44bf2c89d250c9e0e60c944b712f859d076c1da12e84b66fd459f75f859e6ee4853557971e0ac93fd099c22614f826676f8b267268a0205844bf12f84b621444bf6f484be7794b3702d9d7e74684ca76440b72c880b67494b2312984a27794a970029002749410b02e810927dcd825f7872509dc08e44c87ea258814209d9971160ce2e160819e1f6494f25392c206784d9279c8fe258494f5ed97ae39497bd22aca4a2969f391b2ca921b2485b88c8e463118a9222a43a32a5a1b9019cd822c48f0a019a1a214791ba0e84497283849612a484f56089f6562483f037950d1cbc96265c8965191cc121c2864612447273748a5a052464700d872633f460f82a8dc62968bc643145835eb97ba39397bd024d4020249405142ce4e4fe44c786c96cd130c71e1c242d30b4966912acbfa33e8cf22838c9684990c50b9c2e67f6448f205a3690b6dbc60b69bfd100c422100448b75084aa76440630189da1106cdb621342937189c3615f9c3901fc07e79482927174403360a1a237183da30784c500fd096122848e14ca2322d5803d0eadab21268ab23058e450b6c57e6ee42c725c860d0a4c842791407f73f884620f9c51019c06676b9d721609c79019c0660ea857e72c4067774858672040637958586729400313080660008cce018807e2959fa2216984a24094c64a39eaa10183fa03d8eba507407f13080627aa806677f80024128bfa367406314284c20199dfe5378e0e7818646019904a0199dfe130850a20980022f180620a4807e0b682c643142db348894e0b69df10b1c44a0a184020b14293142806677f9c3e32b94bd01fcbc62fe9a966a7809a14f81ce76d8036012815205a81761068c7a72289e680e9e7e2b98bde77c872e2c88b36315983e29e9a767779cea124807e0a49d7e02fa3ce41c4b232f79df22f19eb2515903243149e702681ce05a853e05d816e2fe9a966a789e637e8ae62f79df22c882db0b69df52cdc95a4cb9df5279cbc67ac90c613d90ca51c40631428bc60008bfa01984c23a18c5a2ec879a348849e13d84fe113844a6f69de675f9bd200c89e61028061279cbfa7b68559018c0ba6a59a9e14f81ce76d816a79f9c8a2b99f0e2cd8e8a018450b130806677f8002154855e7498baa1428dae77e8ed23688a567e8984a21fa0f677c9d7e0f78bea279843d36bdeaa3268bfa3678a566128cf5367de927818e0e5398dae77942c781082c6532450b3b3855e154817213080023cf850a10281cd142c55e008808644b850a3674f3f0008f3e15450a33268bfa33d480351390a251d44d713584a66f48a9a75f44c3019880277e8e2e21580021c58aa642684c2511480338b806651c8802511871e255a0c6007480351c885638b8d820199a966a78002315880213d872242b855a432816a09a8c0e0fb840e2988a1542bc00238b880238f871e215871601984fe6f484f675f9de63158bfa3609a966a788263269eda14f8cfe3118fea70f8026011804a061844a72285d245e8aba08a9dde80d8c262bc866286d88a624d9285200c0023758e2d0b1d48a4db82fe0b19ce9130dde613084ee75f88026f450a311a94a1426ddfa3608da212794527798dc637487221c78a4a0079f3a29e9df2) (ReplayFast.packedGroup 6 0x8a84ce2458e0e21685723589e6908dccde245884615c9e5508accb62cc8cbd083c49e77f9bd27799c3e0449df62118cde1b284ce0248d960d3875673a9a0e0bf41d702d8056156801a0a3820e0758d9a24541d777f9bd272281d6780420f2fe9ef624f9ed9075c0ba127858631c908e2ed406b6e285ee72c401b02d801a015855e156849e01a84fe3e08f2237181be155801e075822e72686626839c921b69d51075c0b6015855a006806a157808e13f8f8206f81d606d840e5f787d906ddd3a06d8d99075c0b6015801a01a855e13f8aae1f641b70fc8712105813d01ac0b60068056157855a20980021438c42313806a074817e5ca8d5e0f988b62c3840e6478622083860a2989fee03682b606d81d600590763088b7e41e85726ff41d74ce92a620483d506dc17e6a59de60b98d8a00790b23ea406b1568516041806a4ba93461f6856e1c787161c89cae007931a4a98e022c7406b041855a1459dfe4d187da380871e1c58722007931a2c792a5006c056156801a3e081b5006c06a015855a145800202d849e075882e11f81be155822e72a9cae64299027268bea36d8b925fd8c2e2b290824138cbe32c8c76133801a1c5976906fc49e77f9de677e9c8a06f8db62e480be1679e01075c00211f81d6155822e0679caa7268db65ed41d77799dfa70f8db606797b506fc55a1279dfe7799dfa7228bea36d8b9202f8c2e41f9f96840865e1989dde88986da0119a0e17441b701a87c105ddd3a4a6406b015855e156800202d84fe01a847e041972a35783e622d840e647817600584e624b8bd67bd843221d8b6a23641772c3855e2f184fe6a59bd270f824677d892e6839aae293837a02ba1d68ef98e1041cafe3f0406b157847e01a972a0f988b60418016445a2c62f54107157847e77f9bd270f8cae25382465ed97ae552871e28b949e007406b2bf9dfe6f49c3e7228cae08a9329015c0b6041827e01584fe01a811b05a8e7101ac0b6041805613f853e12781b5015c10602180b601a827e1548172141817620b8c563108f82209849e06f8736265a34a21b889225c8a4a07581f274e859a4ba840e3d98f621e9811a0dd8f3241380568659e0e36e9cf670988f66438795075c9721549a9e7229df645281d61618aa678041d7315832d06fc10602d806a09f8552141817620b8c423e08da2000849e06f81f274e859a075840e3d983767c583ca74180ae45682ce72f41f33668dd63c741d774e859a1038f660d19f163e981f21af9d4106fc49e77f9d267229df22ea843e3c48f267e590a662f8cb27808c6e3758cf1041c1d60728105044c2366f44107075882e01a80b61438c56140809a209849e14f81be112870204483e610385de04189968ef843a115856269183ee6939dc603682c60938d821f6445702e92ea166824e3d98f627948f324139e0e11d443b0f99a9e7799a460fb860a03682c63628d7e00785da3ea432f4ba966624a967d041c82e315849e0cb896204188e62f7432f0f9840e298882e315849e1d88c0e6919502419860a0b9a1c236e897e86a411312e811277f9db62f89c89044c0ba1668f663d88f3241384762cf9e0e04441d702d806a140809a143a15614f8da2000849e07582260ff828609a84ba11284561688f663d78f6a3cc9f3641182de02e846e41e8e2a1c58e5e59193b65a7965908dc0ba2fd41d702d806a140809a143a15614f8c5612781ce259816a11584ba0c892e901ac0b6127806a07582361d4827e14f81be39c81b508dc06a02d84fe1548f8213389161c58aa63668495075c06a02d849e05d8b3602d806a141817713f843901ac06a18e826a14f82d1044ddce1329cad01ac0b614380b6127863a026853e05d899601a882e1c0810617b8bb2133847e0cb8915041ddfe76d81d62f88106722406b0738966054816a1e684ba74e840e0d1870202e806a1668f663d78f323a39f3611d81122cf82361499c8101ac0ba76d9df2722806a7c387b905dc17602d863a026849e11287021f18bfa23e847e0938b2e24548fb20b8b621d58d2a3ee47c71f185ee795824e11f47c776d9e0231f8e2a133476302e8b6206a85ee1039e667929e560d1806a3e187aa1d842d312e891505dc0b618e809a0008826127853e073804605a817612e9d3a23e8bfa7bd8c1e1f188f225782d277d4c1f115832211f48fb23e96724ba966a36995151d5c7567c04bf777f9df677c8fca4364be331e9f0e58f90927834bdf17b8bb37999e4a7748ba61588c7a1669f9232c41d777f9df276d9e022e98c7a15f81d64588cb12d8ddfe77d9df276d8ba63e18c7a3f945f328a85f1061caba452818633f4b3714f97a206d4b2f1589dc5165cbe23a99b6e1659c61155dc5a7179c1a8c88b92155498b11d8b2e2cf9fa5115ddfe6f49c8a76d9df677c9f0e3f78f85106ddfe7499bd277d9df21ea8b6106dc4ba106859a3d98f5e3cc9f361159f0e72b9caa06d8bea0038475115ddca1159c81241ddfe76d9dfa77c8b9231e9121)) (q (ReplayFast.packedGroup 6 0x269a37217da18e5b641b709f80b100fcd82868a23237b95fd006c00e006855a157803e05f84f613c83ea1c8810610397de11f417f1c5871e425403f006855e156800e00f84f20fa81061f6409b4ce92fe28690fe877838a4c687124a9403f003801a133832615787da00f80ca5c48056281403f15781d20558105008c0220238b8e074401b003801a127803e304817e06d853e02684f613c81e21c88e421c5871e10385225f7852e112882e24585de3a58a5e2939f3a34a8d6657e9e627009e3a18a838d06dc17e375803d05fc00e00f8c12006849e01a855213d84f233c8cfa0788c961338da20f68f2223c852214b882e21f907a57e817e06d809d01acc123ca403f0648002003806a1c5871e007803e14f81e21c881fe59f965a5458aca0e5a27a861403f01a871e1c5851e2c4801a127800e109855257f81722d68b6a2de8c22126872200e80d6032852e0e9847e4068886224803d01ac00e01a853e078822b41e81ff09b8d1501ac01a00385521339c061f6806a08881fe3c8a315088c5f619384c507fc01a3138c5600384fa0788f0a1549c0605c819200084263478dba36f80aa89f81fe6ed871a1c3840e8d1a0d62dd8d6a025a07d07fc0e2037872e28583226a740ab6e3864a02b82b62b583b63ba902635b99e6389406b3018c1639f945207a403f0c88419006c00e00f870a1c7800e00f8c12124852e01a887e20b80aa2a6a3860068be605f403f00f853e00381e207f821e1c7872236089568de840d087cbe6345907907fc1fe1c7895622f820f074a3a107fd10e58d84da1648d15078c0d60f99a45074c41277e9de613b9bd100fc00e15481d200f800e07883263c881f322f80b100fc71e00f41e344396361368592075c28274941d30038c060c989561c78be607440b302c9d266f484de77e41d374984d677941bf6348b61020db266b999066a5808213881e106dc38e254417f2419bd1058c00e13d8c068178b8e255802200e870e1a2a2760e9853a6e3818e3278af28cc8e666ba415713da3c1046cdda0b59a95044dbd27229de677c9dfa36d8b99036c9526f440d30c8823a6f440bf6f489526f48a020b740b73018b8e038883d02acc121918f2901fe376374406b3048492130848e33e405783e8e7e126401b2838cfa7ae90c5003c0b6127801a76a9d7e02a8da20039da6143850601a855a70d8f8271e805616d406b141850e127807d003c0aa02d801a76a9d7e000849e315800e06480d202684fe6ee80be074816a09a83e6073853e20b9d7231e80da0939da2265896276788e62e99dae01a8cb1036d33a4a98aca0e2a27a0f540bf12780bd034c0b6006800e02a8c567648da275f849e1549d1a14080863e0827e07c81b6166840e3d983460dd8fa61af861a73440572e4805502ac01a76a9d7e02d849e02a855a1579c360039da62e480d27648f8236d9c7a16d80573d98f62146904e30d8c2e1e6805678340d300680b602a850e003ddaa75f9c3615799f667f800212784fe6ee9d9209085aa3d98f623a38e9e413800e824884a0159da21f49d9d003c05e069822a00383920578ae238081022a0834e3bd83bd02ac01a76a80b612780aa03480da01fc27e14f811a01f40db1d480d302a801a75f80b613f855205c8f8213389161c58cfe36640ab02d850e0069bba76a80b6127850202a826a02fc53e01f40ab0269daa75f853e75c807e31e816a0f981ce20b847e0939da22659d9e2e98cb24298f72166856a81c9dad01fdd7e75c9c7a12e9f8e058406b15a9f9d015c82e2129f3e767401b209800202d8056157801a07583fe0fd806a13f81320a28dc62f680aa540807e22983a21cd88aa7ce89a61d98dd101fda0e01f40ab015855e02d81d601a84fe1568f8206f8f0a1008d9a41e406b02d81d6015855a1438c4201a823602d8826015855e006822607583f6143806a156817e09e80aa3158c4e31083fe0008bc23089a0e113807e229843222a85c28ef907a0888aee15c803a03680d28ba9b3236e86c501fdf3e01f93ee5eb954a2e096b902acc563138c421279a9e6a581121cd80aa85585c28ef86ca0e882222bb80da0348aba3a086c501ac1d602d850e3158c4200683f60ff8226015855a2098002127828e02f806a08340bf3108c9a5409eda3ca893623588de2618d821c7871633f8036011804a0d0917a0b1897a2bc818501ac59636685a601a8f663d780be2a181563cc8e8e3ac9bfe7999e36262913607f8ae2099420f0a38902089855e1569a9a6a49dfe6f49de670f9c8a0839e027b68f2a24d871e4458cae0079df25eb954a5df86661eb8d01083c15602e858662f8c723ce8ce22ed8e923ad88c238c810a44d81fe28e834a087a2b1075c01a015855e15680b612781d613f8f820a281be155891615b9caa72b9c9a7298bea36d8b925209d3d075c0b6143805615681d60838bfa08dd09e3fa420f02d805600682260ff81d609e820e156849e16585aa3d8904e08d9bfa17b9e6508dda0e08d882e) (ReplayFast.packedGroup 6 0x30810209c83e61128b1606a8d7e05081b24428cc506ccf7a259414302f8052019808e02e800208d80c2040827206a8d7e1128b161088bc2331814106ae37a05ad45204f414300080662f480ba02f805208d83e609c83da3328c8a23b8219040c06600080ba02f854a25a8dc669d81e238b40bb0198002014808e02f8bd210884fe79e854a08d896a030866e09c814230f87ea2f080ba1608cc28038b9502edc3e70d84b2712405300080660148e2a15280ba08e810a08381be09081a902ec0be014806686887221c7871602e818236080320ff9b8e12d80ae06c87e22528e624ea40bb01480be8688dea0008c862ac8722019842202e876a45e40bb000806615284b608795860b6829209092c9014c052042850e25a4053019824e1278052089823609a816a112821e06f84c616a805e3d98f323a3820276b9dd278d856202e846e1a5810108dc4ba41e405300080be0938c56019854a08d896633089622c3888221e844a113849e2f484221f684c604183e623881be38b840e29880520e089b627c892229e82ce17a824270840532989e220da8a1680f8dba014897e0c0424f12d896908dc0161f6420f083810a087dd7e76d9e026f4915670f41db360890e01fc08e01f41831128031042c1da0879d7d038ddf22109df502fc10a02f891609c84b902fc4ce08d80020198bd2108824e02f8722245847e12e829239c972a188818203888e20718cc2337819e21540bf245847e02f8fd6164a395093c4ce042872244682d108dc10a019800213f854a37d8c6669b87de1338d9622ca399042c10a143823508edd7e76d9e026f481da31f420f087820e05a421f076821d042c06608e8226133824e12da3a2099844a00c8d967bd879a24582920b685aa3d98f323a382020429dad099c26a0b4423b08e824e24582920b6824211f424f02f891508ec066152800108dc4b68e8421f13a9bb9083c5aa1118f663cc820276b9dd2797856228242038d88bcd078c1e208082c9078dd7e3f69c41005c0166f49c3e0919df506adc6270d9c3a31f9b6d05adc3e1659c35038c8ee180878e8834067019854e444854e019800206a816a8688c8637a850602180e231091be46e8b8905ac1aa15380020788872222891612e816a1c889c1078c1aa153891612e816a1c89f81071e0662e741ab153806641e80e312e80be06a911a1404067071854e01981e21c5871e1c880e21f89589078c1c6019854e038884d071c54e019800256184ba05aa3a225aa1a21c88ab20868792070c88a34d41bf1119bd1021cbca8f14067153800a09f854e002809e021813a2bd800205c81be04481aa446806608741bf37d8c661fba29d05cd9fa66b84a66b9411312f9d7d038c26a12e40bf75f9db615f9e0102dddf60719da1027c4d275f83de77e400b2a5800a75f406b76b9d661299e3500fc86227940231fa9be9006c26a078400f02d8955000c03e003802201a817e13d87161c7906e02f803e01a800e008817e1c5853e1c7801e701801a0ff84f6127822600080921128032391808227b8c1612686b602789be26e9f3e1e680e216a8f6614690c2044a2967969e1a78b8e0e2e898aa3419865044de622349e39038ddfe40f9c41027c0ae34a82c27424083342994101ac02200f801a0898002003855a01a8da2360808212784f613c97de37488aa292826a1c7811202b809e02f85228cc844a29a8e1e57e89522e69c6d02fcdc62f6890d020c022156801a003827e1c78956074832501ac03e15680222c4801a089800e109806a12784f613c83f609a82861c5871e24581fe3048e4238f8522611803600e804203883a605c845211281ca02fa20a020a0362858b8a3248af22678a4604495fa058a11e027417312782262f6844a89f8d662858a4626880be06f816257e87b2027406b1568022006806a00341635e39792395978901ac27e1c78956083402300f801a000800e10984ce01a802213d8dc63478bda0ff83f605580ae3558a4a3518b16830849a1ca8042403415705581625c8850a502416355a8e4e55641575599722501402301a84ce0c9803e003802214f815607480ca08e4157003801a0fd83fe00f8c0605589565c48bc6318828e1c38946311816101ac4ce00f801a003855a01a84f60f6826a0a1907a07f8c1233e8cf220888f101ac55a006896a01a907902ac1f61c281fd01ac27e09a828607484aa07f403f157855205c81c201a871633f803d01ac1c21578192154801a000800e01a823612794f609a827e0ff9c063138c5641e822234785b236e80aa131a27e4ef824e02586b60bf92b28a19bb626a870e3118aba66c985e6439a9e4519b15093c60615d86e908dc00e070855e0c9823602c80ca021823b8dda0c222f4237255868a1a1870e276811a57f89e22d680b5070c55e154801a00384ce05f94f6003801a1578552133817e2c4817230184fa0a183f670187161c795fe33f9bb62d68c9e14781c2072803a0388c5a39183a627b901a1fd98ca)))) (q (q (q (ReplayFast.packedGroup 6 0x8f9866e8e885920ec406727d8bfa39a401712d80164b2404b012800602680ba01b87160ff81ca01b80521538fea33f828e3cb878a2fe809e2aba3a1012c006000804a042a3a209c84b5012c06e1c7871601487220008bd2001854a150842202e8c821839a7627e84b60238272118806a12ea00e51c8bfa078400702680ba01b80520008006245807211f814201285023e08722446854d012cb1200084222f4854a01984fe39c804a1c88e425ca8cea8f9897a01f407301c85061408bfa6c14073320844a113854212e84222c480723908e3e0ff82722fe810e7bd8cf620585be35980ae0bf80c21cd9ede2ce82a6081407f2fb840d001c0ba01b8b1200080523208d8251480861c88006419810214185022fe840e5108a620dd837204a8d1e89f8a160458c0e12e814273d807e4cd412b64ca00d045c7161c7872210387be0dd96460cb9cc5040c006000805201b80ba1c78716360854a150844a04097de1438dd2426812a2928b260168115040c0020148c8201b80ba112854a1088722001906636084fe45e801630993361039442347807d038d2e24b781764b69f724bc4007000805201b80ba026871e1c5849e20b82260ff81ca29980061418502153810e0488272311818633f8aee223804605482fa70798c617480e200785aa8d58101038c0e270f4007000806e026871e3608542112800601c8b1612e81b1001c002014806e026844a15081ca29983fe089871e36094521c5849e20b8bfa13f81b200191263098cc5001c01e02b9f3a0bf80c27548fc604085aa3c580063d8805e3878e9e737815a06941b30728a660ff91be3318c2629a414312e8546016411312e805a1d1409b0268052000811261581be0714113044805206f8505030d8e235685627709cde2639dd502ec06e000805203080ba06c81421c8a07204281c7027a3a106fc0023208bd233241872c48e3e06141b302e8002014806e0308142141872281c810b15082d102ec0ba01b8052000871603081421c8871e0a2810a06c40bb01480020308142184400702e800616a41b31f88aa9050cc822fe8df66bf8cf61fa88e624f8502150854a12e81061d140c301b800201480c25f7814206c81be0718aae25841c722288e67ae814a04281064b241bf34d800106cc14201b80c2000805202688825f7871636089022c48002374872238f827a0a289e2042903a12e95824e394ee1de9429026c0020148c82026414301b80c25f7850e1c8828a10341174cd92e24b792724bc86364b640c300080523208bba2fe8cf623980c2370a015030c0c201480023208bfa33d88de23588e601b8d822c4945225989862228882045854e0298185045c06e00080521c58b1210884fe043810640e84ba4ba40c301480023208bfa33d8bba050406f04580c2133806e0008052320808601c850e37198360ff83f60a28d1e01aa03e3748a4a06ac0ae051c15638b414324d8cc9030c4ce01b80020148c822d38cf230280c2143812b1418dd28de808e296a151030c0020148b4e01b8142141409b0218cc901fc09a4a3406f000805232084ce04a806e2d3824e030807e3618cf101bc0520008b4e01b412b000812a050c54208d412b01b80020148c822ee8bfa8068dc233b41170008b4e014411300080522eea35101cc272143405b01681b201c40bf7f280ad02edc361589c3901ac73a1cf8e99016c06a7064053000805201687167bb80520008c8e016854210a8f0a0a680ba1418bba8198e4637a917a24540bb0a68052000854202e809e56140bb0a68f0a0148002323805a1c585421478b1210a8bba245a1a23128dea14e958600d802600281460ff81bd02dcc8e10aa06688c9eed01cdc8a08c9df5016c00201485420168506016806f027896901adc3e08f9c55018c036896405b014800215080022ee8052323842a02e85460168f823c281c61338c56310917a80f8c26018812a04883f602b8e2e0558d1e1dc85fa19684c5018c0523e08f0a0008c8e10a84ce80f8062218896223f89ea372a00e344806e05087da01a84c501bc376594406b17a822e1ba40630148f8205087da41e8d9a0188232722405b02e80b60a280b6000805202e8546071896a02f84ce323842a2ee811680f882e089806a06a83fe016807201ba34a1f7814672f9b8e1ad40b7000805202e8546071896a02f80b61fa8862258a0163008f8223f40b725a80b61f6824a04441c70008bba6758051045cb720458a6e31841bf80f8b8a3008c3e2fb8149038dd260389c8a77c807210f8f8a70c41b3092822e72941ab02da0ea210807601acf8201a81122ef85a23d88e9e70c8cd9050dc3e7189c3602f8a86706410370d9c4a1989c4502fdc3e70d84a270b40bb140800a25a406701980ba77d89326fc40bb091824a6f4406770f89326db405300080661088bd202f805202ea1a23218102076804203381c5040e1a22ac8a923608bd213f9e7a1529b968d292d68c4827622840bb0198002014808e02f842202e8236) (ReplayFast.packedGroup 6 0x3ac0ea5da41b718996dd06cc9ee3639dd9044c7221c4811106acd7a6da41131c6a19e044801e86c969e066d772393976d061c20a591411b0728119060d65e55d8dce593417f2c6815502ad09602a417716b865105ccb1a02441131c88111056cb1a0008e561be9769055c6fa00041132c68111054cc422c541471db8479001c6a600141433489f3d04ecd7e309413329987fd04acae60bd4123116865a025854d046ccc615741132b281125a294066048a320fd9346133871a0078d7a0c68a76589844a1c4976e0f98396042811a43a90ee43c8ee63b790620ee8356091a009046ca320e5a2665ee8de638da40233397d6045905a3b78ada7ae9791042c2b60b0810a196411715ea0fe5e48a6e5ee41130008e4e1be87125dc410f11a869e73b9d9a042cd5602b40c76e38d1e03141032868a324da40e324281ed037ca3e1ac9ac9036ce4e5dc40d73478d5657680ad034cd5288740cf2a2889d030c0c283740cb25b8ad23ff40c709680ad019cd2601940c3808835902ec3e24db40b3240a04202b409f5f58da6559409b0e28ff1023d4c25c396be3e4974d021c0ae01fd4de4db8a365224013687801101cc19a85083cd016c05a5004057015956101bd29e70492a101ae04e74b8d1e5c880ad019ce1e6499d01016d4063929409015d56a3929565014c13e03180ce7b8404b28982c20d5403f1f59b6500dda7e4f3869a4f5401b28982c25c0a0dd005c50212185c5004d81e14485021f48c067c0400b0c4838a2b582c2809a059001cd7619d4003001800a000801600d9fbe07d80d609c988a0068c16306854a0238a06677994a04e837e0ec818e004878500dc006002801603581f62e3871e0748969005c0060028036005800600280d60129a4600f871a6a9404b002826a005c03e005800a000854e7bb80431c584cd00fc006000801600280d6133871e00f849a3058182391403f3208c1233c871e0f14017001800a005803713c801b3e0801a1534017001800a00580d60fa801a0f9854e13d805610340170028006000801a0059aa612b854d005c3fe00283e6000808600180d613d8dc6347801602b81461c783c624340173718a4a355a0c22c58499002c00600580362a68c120328b8e22f800a000871e00f910e58d84da07f859215081d500fca9a30580ca2e380561c940370058006032800a000803600f8916133847e07f8b1214780521c78716323854614e8c1a30583aa1c8805a0118e462fb89620d087e62a7403f001801603284fa015800a36c800600584fa0f68002021800a00d8f0a109907a1f681fe323854680f8cca016945200f403713c84fa3208c127d782e1005c04200d80160018916133817e07f404300d8f0a005800a0018002010817e86881fe01b958601992e9010d07a01a87d900dc0160018c121c280023209f5d005c00200d854601081fe245800200d854601081fe002804a00592e9012c00200d854608a804300080360028c82010847e034888a152a1fa14440430018002002804a3608c1232084261c580861c8871e14880422e2897a3a58a62103404b0018c120008c8233c403700280060008106012807213687461c7871607f803602640730128f0a0028006109800201ca1a23218dea45e807d026c542144407f360a37a36c4073041800a1f6404b041800a11f800202180063048c82041849e00287da33da3521c58d821c7882e2059eba00d906e37485220b88dc653a8a4a22aa36a34780e24cd95fa240804a03687b244f932236a92f9012c04a77e403730184f6126854e00d9a8501ac10615181fd019c10615280b1005c1c2034400b000800a01a854a0018546005806607f9586245871e01c81f1005c06a0008546002854a001882a00581fe561910e06d80733018bba2e3895631880de3628a5a046406f1098c062ee8c4a318406b019800a001806a1c7817e25588be07f81d2561406b01b83fe0198f0a00280061098002133907a25a808607f806a323971222fa03e374870e2968f2e14e406f01980026738052133907a02199d607f406b0a381d2251a051019c006000800a3048c821308cf1012dcaa1599dc9002c002001800a01280523018c166738e462a48ab200c81ca11294ea1538132048828a8c49c068dc9ebd014c71e1c58f0a00184260008052126891600d9a8607f40530218c21012c00a00180023048c82109871e33d852200e804203281ba332a1fa39d400b0018426000882a00584ce41e81fe0218c8e1509c060fd83fe80f800a2db8c062c587066e38d1e06a400b13380061098002021a03e2e28c2602b8e2e0028221005c4263208c1228389fe2e2400b3478155001c06e014800202e809a001804a00580660028896320872210397de2fea01a33d9eba23a8b220a5406761581c5002c016153804a00180ba01b8b12014800239087163fa8cfe01692ca027800a05ca01a1f38bee8ea40170008542001854a01280ba01b805232087223909066005808e0198916044847e)) (q (ReplayFast.packedGroup 6 0x33a90167d696c103ac09e026811254f838a01d9b9600ca1a2333871e5d1921200796aa596902a40b8f064f790164479f5a081409f027976e036809f01d809a05f809e07c80ea3b2839686c801e1bca18610d83fe3bf8de64d48ee662897c503ac1f2027817e03aa1b200782ea86b40eb07c809e05f80763559b8e04e8d72695844a7b18b1a007a1ae25aa1861a78f028018f960ad817619c409f026817e07c80ea0ca807674b8d8a0e58a4a25c81122b28b1a86c97ba1bc83fe1f698a20278ee683b905642a979103ac07674b80e9026c09a06681c1026c11201d816206681d6026820200ca1a2333833a2bb8b123fe9102081c032868920e5d5813a33a41d706681d65db41db0c48b41075c0da066c1da0668202058809a01d8aca07581b61c786f20078336861831e7c1971641482b63cd41db01d91020668202058809a2bb81122c6813a0758b1200ca1a23fe8cce0ce81da1bc8001075c16286c86f201d82020268aca2c6820606682020268b1a0759791076d1d65b1419b080816206681a33788b1a13381a2189419b026816208080764408de22bb811204e81da2c480321c7a1a23fe801e3338199076c09a080807639386fa2b28b1a07682078b882b61959079076c2020268b1a5e581d71879079066c4360ce96c24738ce9058c09a01d8b1a03382025db80de06682ee8b889161878161066cb1a089811210341632c68161037dd2e066409b02680de2c687da1c79346044801e4bf92a67dc9319068c71e172409b0ff8099037c0760268b1a3fd83fe11f409b2c680de0808aca02687da1c781a24c7927a1079301068c01e4c69f724bf409b026976e02680ea05cc71e7b18aca8798efe3b996de821940503acaca86c841e86b409b02693de40b96a9026c0ea072809903ace562c684ce5b680921c780e9026c6fa3938076440930a026801e7dc831e4f191ce5b897161de8d8200c8e460ad8fd28b88d465ac8cea24496c1026c71e0e28aca86c940a55f82be28c8312240809a858a271037c202033976e03380762c681727b1819a007a1863c08ede3e5980a501987a0d6800603982b6119a2e205880de646a395066c18e25c8a4a4408d5626c8dc604e89f28a788ca695417374b815b1c784cd033cb1a000807639386fa5dc9b96056407705c80ae28680ce0b38076068838a899819a1c581d686b870e04541d70e28a1a2b2831208190aa802891a08397ba5e497da7f785cd05cc1a206680ce17980ae07681d634b81c22d4871e05c41d702b8076033819a0768d1e28681d6298a0aa8138115076ca1a17841d7068819a02b80ce0b381d61c79ec618c97161bc93e5075c63286b41a3075819b03380ae286811234c8fe287781da54f40cf0338716066820a01d80ae28681a2045c1122c69566133907a079801e620949e3c19f06240892a2468f5a41497925f681161e08cce752874e25a41a31c380cd066c0ce1c5820a033807602b8b1a07c800239384ce3848a621c3801e5a38b1a1338a1a0799882527952e3bf8f0624a891a5ef8c3a3d697965f68a6e3288cce1d09d4a7cc8c5625a40cf03396de0338b1a05596a9033c21e5db81a2033822a082821e01d822602b8a1a0448aca5a281e664a861e2338efe3c19f060ae8c3a3d6905206694fe240801e41997925ee97d60459b3e7ae8cce752a39611281366a941a3044872a033c71e2c684ce08281a23528d1e83e8d8a82e8a620ca822a087807602b8b1a41e818e574976e286992a18788ce3bf9f060ae8c3a41497da32894fe1d089025e497ba83b8c3e2058cc6033422b08781d5088c592388421f2c680020448e4e1be953e0878222070807602b8a1a4839212007949e0ae892a5d59b3e5ce42233938b1a00086fa5dc421f1c79771083c2c23bf8f023b98ede382420b2c6811256f8075081d05a3b790563b990527c1838a0b083121739fc22604203044953e05f9565078c71686c407707880761c581bd078c0761c58b1a1f683fe01d80ae1c581e2080870e00798121c58a1a0c78d022409e8e3c08ede3bf8c3a25b87f22c6a1ae0b082b203b835625a87421e780e61fe9791080cb1a0008e120ff85fe86741e301d8112076c71607b419b10b842235b417306d801e0b386f2886407701d81720ff931905cc0762c6800202b811254f93de5db8e1217f40772c680021be81e22c680021be819a02b80761c781d62c680021be801e8618f023b7817285d980901dcb1a00086fa0e5819a38a80ae2868112368871e5599ec68798d023c08ede3bf8c3a3b98a1a5018e5a0b0898209680ee0d590fa8b280762eb87aa87b419b076819907cc11207bd56a3939565076c0ae2c680021be81d607b81da60441ef50181e30ff9345076cde60e58a1a25b8aca2be82c205383121de8efe3c0a2ca3b98c3a3ff8ede26080ee057835601d87aa0698ea27c8825a2eb8749075c11255941d32dc8b7a33c8bc1071c42e108864d070d76a395976d06fcb1a13341bb2db833269541130fc8111) (ReplayFast.packedGroup 6 0x1b440fb0e2902a3c18f5a079846a7528cce03e41fb11a9d6902ad27600781c64e1838a40a8efe3c08fb23e5823e1be86d277986621a89d7e02a93b907ce26e17f41a302483fa101807a07e81f21c5801e10183fa5018a562c2869e08080ae0b48216068822254641a303c869e0e2a2b23c08ede417835227282be06842174a9935240192f107cc71601680560a581f200780f232a8f9a5a441fb02483fa2c2807a07e8a561c581f6007869e0868222085421b007869e4a990868ac902e02b8f020b48f964b690ba4c14217545838a075800a02b82d259141f729583fa1018b0a49d81c64e193b6079801e11a9e8e3c18f5a1638cce03e81f663b9a2d03ec40607183fa71d991e086866e0c580fa6ec41fb02483fa101807a1c5805a01582960e281e20078f9a09f980d078dc9e5a1410f1229be5024c07a024840e1c481125fe840e032c72205940b700786fe384810e5b3409302d807a024870e001800203297f9024c0b60fc80921ca416700080cb1be80d9024c0b61f683f201e809203281ee55740cb41e84ce5fe807600781163b289ca86c8692402409302d83f202481ee556409301e80021bf8e061b080b641e87da133809200781b63b2816602b409302481e102dc07a1c5800600080b61be97f902dc7165d8407b537821e10180b64db821608e83fa507928e03c807a101870e0329eaa1ed814a5ca81fa6df40cb03c8b065388dde51c80ba52b94be0798efe3c1839a0a98ec2522825e09482d220d80ca02b423b08783fa10180b64db928e007823a5078f9a51c421f38b80b71c7821602d83fa1018a56065807a0b6821e528880247a421f29581960b68b1201e821e03c86ce2959de66f38e160529dee7aa8d39087d28608792810b6c07a295926a4dc93664d7935611a81e675f9c76385821a76187b634e421f1a78e2102dc71e36c8216298819644794420fc94de50794721c594ae00086f63868e164a3807a64a81e63c19f063d690520b6916a526821e11a9d4a3529d8671d8cce02d860a50e90890b6c1e601e90aa007917245b948a52d846a6cf972a71d42170858e8508ec23a52942171c5885610183fa08594d907cc0f25a5957207c98150b5c0ae0b4cd566e38dc636197190b2d31a1be93450b1c6b21a7930d0aecd86296a1c5066c19a00042a71bd86aa779423b4dd947a509823a1a798823c08ede3e5a096417429b0c48f023b78049085c21652b42978ae934107cc38a07986b207c42930018e2d0a3c71e25a42631c78e2d06fc01e5b388ba556416711a81be2c1838a5ff81e67a38ace3bf8f063338cd233580ca3b08f5a5f4880a162816614a8f521cc819e09890365e2890287241b706d80010a2d49264a94590a1d55e01d94210a0da16193427f0c498927a883d1036c0da5d8427b0ba955d09dd6b65e78f925c142735bd953a0ac93d9081c2be5d880c25fe420328982c20809086081426f0af8ebe0c1426b4d4931249e8f924c042674c793e65ab96fe5de82be0c18ed63e390ba598424f83483c2829424b0e281d65aa424711680262908ae63d38175060d53e0e28181002c00a3848f45060c49e40a8f023b78f9608f818241789ca7da423f4f8a23a4ec423b51e846a52942174a3936e507821651c42371be976108cd766601971e5b48f924ff422f4c586fa4cf422b5bd86fa5c7421f53594aa1bd9485083c002082c20a5d986f25b4420b1bf86fa5a941bf06f967d081d2aa54c951a03c831a42ea2360d742035cc82b255c41f328f9ea5075cae21bf86ad074c0ae0bfa1e103ec0fa4fa41c716493b5070c87a34f41bf164933906dc6fe5b3417f05f8001068df6a592419b4ff86fe4f0417f60186fe5b541771d68c3105cc62220a416f05b8ea9056cb1a05681631bf8001056c0920788005024c09203ac716001409301d80923b281bd024cb1a044840e0018b1a0248041033c54e1578532332409300180761c58d560718092393a19e6e3813a3719262112877a3618c56046979624797bd024c0061c58076024838a2c69b8e35ca19e41e896a007869e7da409b20a827a07440931c380070338112559815a03a80ce0388006024809a06d8336007409b03a839603380e202697c25cb96e686186f23bf8ee662883fe4d340930249809001c15a038809a2c680060588a2e0ff847e007831e3378926340400705680ce03a80e22c6801e8618f023b78f96602940661e80060398466245991a1dd40932c6809282281b5056c0e22c68159058c0ce0389809033ce5603380e20449561033c0e203381a203ac1c2038c11203a95660e280ea02780766e580328688d820268162447813a5ee925a497968a33a80e25f5416305880ea01d809e6e58171058d76e03ac0760279b9600c871e8688a4a02680ea82a813a3538162378839633381122b28afa7b3954a46691961b48cea3ed8fbe553901620388c62748a81058c09e01d9b9600c8a4a03a809a82a8d4e04e871e8688cce0079f7286191ce59196ba4748f06))) (q (q (ReplayFast.packedGroup 6 0x7386ee0118a7a1768d7e37240f302b800e002871601083fa05c8056054840629587b67e8972a029845202c9e7a03c807e0358d3203286fe0e2810601b938503cc0420038a5600281521c583fa05c9fa2029845202c842220187b633e8aea02b80561018b0a152853e2198ca62a88aba45ea03e0e186de3468d1e01f80ca035d3c607c951d032c6fe3df90e2093938102cca7237440a72ba8b0a8c58c4e02c855e15380a6218914902ccaea2c2888a219855210a85321b9a055015c00e010800a05483fa1018a561c58b0a7aa8c56514817260da3163718d7e114844e35a8b8a2018ae614c8f566c8855a33e972a3aa83860e7811e02c8e06015948a5b8801e54781862b340571bf805502cc10607f92e9015d41e4a3936e041a0ca3818f0e43d94e2007947206a94c5010c00e0108056014c00a11280b20328a422b9824665885c62ff8c060148501032c00a11280ca53a90ce07aa12e6bd9a0d032c44a0d9a33284b9bb502cc00a1128a5202c82467aa80c32b98b0a3db816e30c40b3002844a7aa80c253aa31604980b1030c44a0d98c528cd9e7203340b32d583321dc9829024d3ca07c952101eceda207405700383fa01087163a18056016902e5b68e4a5b8404b02b8e8601581f20164043101800f003804a010871e059404b1c38043003804a032800e0128166002807a003804a001804236080d2514840e5f794423108002360822e1be9206482953a5cda00e80e8c220e28df2339975101ec09201e800e01280061c893fa007847203640930fc807b003804a00181bd012c712012406b3478d5640880ad012c40e002806a112804a01087160038ae23b28b4a02b896e5ff8b021f6801e000907a5568e1235e9e8e0c781e65e28efe3c18f0e2878c3a3b089de26689920eb879e1e8825501ac04a06d800d012c042003800a01d8972012818e1128eca355933219686da1b786e20a0854e226852e6739bb68c58c5684b404b1c5800e058a1b1010c00e0108006008403f1538cc68af402308d8001006c65a0a8864d003ce2e1c78e2e1c88e2e50788560028d8251487164a394d22b1800e88894b5003c28a620a186517400b0029626006800a00884060fe800e00fa256347804a0b480ae4e995067ec92c9012d3a6541902e567403f006800a1c78975008c01a002828d006c00a589801e00280220fe803e25d800e00695060c68346879902e3c08f0e3b790f658a95865678dde2b382d206a8cce02b95f60c589ce012403f00380220fe801a002806a1c5983e00f809253c831201e40930c6950601ecd1e7eca1e640b80ae3bf8ae6355813a3b98fb2564844232e406b4b29586541838a07985ce0078efe3c08ee63b7871657396221be81de030a2ae62880ae0ad95de8b895e500fc71603e9295008c01a002800e25a83461038112002871605595c9006c00a00684064e9401b002800e00689fa1c58969006c3f204493a1003d446002c0920fe801a559807a0248406002871e00694062c2803e295a2563628dd204b8d1e4d180f27ec80ae25c8ae674b8ee22e1800e5be86aa5b7401b01e8092002871e0fe8406006802201a80564a9953e89583961be81d6035951d01ac71e1018b0a0e280b2295a2563628d1e01a80f20759fb202b8ae674b8ee259196aa16486fa6f4406b8958d1e295812e3628dd22c282ca01a972289f92fe02b800e1aa8ae63b88b8604340b30c4829607880f216481e61738f023c18ede3b0804a02c825d008c70e002401b01692764e193b629581c6079870e4f7a31e64a819e3c193ee3b09eaa61293ea4fca229002c1a202483fa101807a0028022006814a060956603c83128ac8f023b7804a02b82d2099826e5b741834a9931e4c4826a0ac82d5052c05600fc1fa0a5401b01e8092068800a00883fa101803e06080f205281f202b82d200780f20068249060d2a640b81f202b82d24bf403f01582960e280f209f803e5da40ab2b8801e4e1838a0c7a1e63bf8ee63ec90de4f786fa3789f72837a2821b486d64f182b606485ae1458fad008c40607d8059002c1a202483fa101807a02a800a0608a5660f8196347934603c802202b8ad60b085fe8389531008ca563608dd22b99b968108b8600896fa1aa869e5a84183559818207ec38a09f9809060d34e0b1931e4aa93124bc8d760e59f69002c3fa101800a295818207e801e03c8b0a1a7801a088951107ec0f21018a56360983e3748d1e0659fb28ac902e02b8efe2b99b968108ee63ec8b860088cba5be869e5a641834a980fb60f8d1e2958d8237485fe8ac902e02b8efe2b99b963b98fb22e18cba4bd400b0fe840603e80f2002814b54f803f007801b1be83962b8831a1a7801a00f400b007838a03c8ae21a7818200286fa00fc0ae6f9a0ce810803e05240fb0fe92a600792ea0b1838a7da8d764d040ab0248406501809206883fa101807a02a8a56065801e101927607183fa03e937a07e937d03ec40649d81c60e2902a3bf8fb203e93b21be9042) (ReplayFast.packedGroup 6 0x2b871e005404f022806e00d803e00396de01383fa4e2953255b95420af831a31a404f7b180928798f023b780960af81da76585ba01340974f5940e0cd93e5024d27a4c482ea4c7403700396de1c4800e559803600f800a101806e00387161c4870e7b1940618c80ae47c813a2b989720afa1e63c08f963b781522958b0a01e80b21088452113801e2e28806625869614c8f56825835215684660399f8a143a28605092c5016e1e63c08ede4d494120af81da765979e7aa97c500dc70e00396de003803e1c5871201b808a02480365cb956e503831e1a582be7f99d9628e804f5f09eaa5e6403755980360138059024d34e49e92aa4c08036013408b101803f00397fa00f800e00194dd00fc70e003805600f80720a4823253540731c4840d00fc056003800a1c5803e3608722514807200196d25c7976609e93fd01cd29252894d652394b24dc947650894ba28c8696079861500fc716015800e00f94de03a971e60082064ff4057015800e01897fa01b800a003807601c87da0458a2a5e44073315a3e204d9e863718a1226b9fed01bc00e537406313380570038716537804b00197f9010c006082403f003948e03a96d100bd4d618c93fd00ad48e01d96d1003c00a003802a00b803e10180138109d2e1128a4225c8b0a09180267aa875e65680120109aae0cfa12d010c972196a2e2687995a04f833e6ab403f002800e00a871a00b8ae629089722c2870e101803e895815247c813a362830e04b8dd2010a08e0c2864226b8b8a8e79f86012802611384f61a3404b3628b0a1ed881a2fc88ae025868d010c03e003802e290802a3628dd204b800a0c3813a10191f2054a0421c392c62658a662e2809229992c63628ae629089722c287b62718cc62178bf2156853632782ae1a3403f003802e101800a00a870e1c7871a005ca420848ae62d9a04225c8b0a005845211380420c2a2866f8804a2c29eaa612803d010c44e8108a4225c812a6ad8b6e2dd8d92343863e12089420108b0a7aa984a2fc9ef5005c02600581c24b1404b79c8eaa156901214e403f5949aae00f4043030893a689403f2fc850d005cae629080260159652005851100bc00a003802a012871a1128042101871e019802e05c8082295806e8038d4a00f864a8cda39e0188c8e3319461018c406002844a2c29a0e1548efa79c8dfe311862d00fc00a003802a012844a10180660108082352802e1c6871e05c8a5601ba00e0c380ae16b867a646806200f9a0e064807211793de07c953d01cc00e010804a002802a1128406019808219e991a0c3806200b871a1c78172295806e8038d4a00f9a0e8af87b6538941e4a394ae0e6947252d8072531403f323803d020c00a101844a66a95fe6bd997a8cc9eaa020401b112865a006a3361dc9f660489a86683408384b9a1d019c65a19387721a0867e19e808a804404b01080ae00a800e002871e1c68406012a2560c38d1e0198082032838a0e5953d019d48a507936e0c480f662640431c3802b003800a010806611280fa101a04200a802603781130bc800a0fea04229089721128b0a0099eaa1d781c2044981d00acae6290844a63192c606b802a07099f205194e9044c44a6589aae0db9a1d041c972112864a631a2e20aa9aae65840fb0028066112804200384060fe80fa041a3321ca810f3609bb6514a12d041c3fa101844a631872a00ec02a00e8d8205a9bb503ec00e019804202ac00a11281ba101a3160d9a3326eda12e0229eaa02a40d72c1901e05340ab002844a2a38b5e65e9a55019c00e0fe804201980aa1ca80a7002840647c8ae60548a560fe8b0a00c8d8260fa1a25148dd273d80a64b1a08e3bc40a7810899620e80a502ac04200383fa10180ae02a80d601f40f31759d5270540ab34c807e02a86fe40b95da7049529020d6aa1be95da4f1406700383fa010872a010800e00c80662b9808206c812a4b18e462db8b76029e0422908cf6612893a024df3e009408300c800a0fe84061ada2a681089722c280926b099c612689421409ba214380821f240932b98a4225c8b0a6ad981e8bb829e2ae8c4621a885e0294067003804210182fe35980ae0fe80f2522806602440f30bf8d6602b81d234c94ae4db86f66c340c32b98a4225c8b0a04a9ab62dd8d0e2d7818a029cf5615640272b98a42030802605d405725c8b0a8b889b20c299c666fa39e14e9f7657f4043003800a1c5804210183fa015844a01eca5601ba3163158172029807a04140a7295806e0299fa101bcc428734057015800e010800a05483fa1018a561c58b0a05c806e25c8ae6810813a02c8fa22b09fd6256a34204c8d4e2018b8a11388222ca9ff902cc13a81087162c287b644080a633e84223b18cc62018b8a2ad86e6329406f003800a1c580420fe817201581521018a5602b82fe03c80fa041845202c9e7a01f80d634c80ca1bf82ce0e29cea6e49c224e1824201b41078c58c4e03340fb0548eda01e852e8d08452113853e0e78806)) (q (ReplayFast.packedGroup 5 0x229866a0d88cc216b80fe19494b60aea00d006db9602b800a1c581ca112801a0098d6e352804650e4023002840a0038032008803200b800a072840a0ff800e00d8152026803a01d81b600a403b299910204e8cc638e8b8900ac02a02b403700d803300b800a072840a0ff800e1c58d821c780323918152514804200e8085010ca66292930a04e9b723748cc673d855900bc00e00b800a0ff930a012840a0108021012caee292800a0728a66360803282a813a37484423658119010c00a10283fe1c5803e000896a41e870e010819a05f81b655796d25c7838a3f3877d010e1b207b86fe86b8a321aa9fe500fc71600dcf1a00240230088e2d00bc00a102800e00b803600ec0e20834037002840a09880ae00283fe01f402f1c580ae002840a0ff8e2e01d81b600ac02a00b8285009ce7a1574023027820d004c29a8ac400f00280120ff840a00084ce21587161c78006008822a24598025d9955e4ff8d760c786a6861839628f8c2a7da8f020ad800e27e401702e941d004c00a102800213388561c58041003c44a00f400b003801601b80120028026101871a8959d2e34780ae50185fe5594027002806e003870e012400b00d804e00280120fe8016009872a1129b9600e98c68cc810d013c06e00d800600397f900dc026004800a005844a1c580361c4807900dc072009c40601540130028026005803601380621128012020806500dc70e009c01600d806202a803601380620028016112818e2908ae6044802609181ae04140370138036018404f101806100fcf96818864900dc052005c00e5b7803e0fe800e559806e003803e00d800a00584060fe804e1c794060af8172295812e895a27e0c38d8a0548b0a0e2831218ca2b201680ae3bf8f022b9813a3b98fb23b7808a1bca0863798b461b583b62b785ae14581921208a661568b8a3319f8a320966e05e81fd022d31e076973d013c03e00583fa1018a5601b803600380f2013938a54c95421bc80a1013c03e005840601b8036003838a7b180920f48efe3c08ede01382be18c81da76580ae029805a0239eaa09d973d013cfb23b9803e005840601b803600393d64f98a7e82f80ae0299411005c06e00d803e003800a022804e1c680964f396e65ab95261c7961e0054097002803e013871a022806e00d800e02c956e550839602540b3002803e013871a022806e00d80b21c78632005c01602b40b301b838a002803e013871a0228036003940e4f980971bc8a22) (ReplayFast.packedGroup 4 0x5e44017002840a534800a1028e2e537800a003803e004840a0ff8ac60069b9602b810225b94ae4db80023818e1250794be00590b60358efe20ca131006c03e002840a52b80021bd9489004c00a10283fe0038da2089882e00885e6006802a00c802600d955e5d998064ff838a0538de63bf8ee630e80de02b896e2b58a264218012260825a03b80d6017815e2eb81a63a88fa67c8874a03f87a21fc86b900dc00e00283fe1028022006802a00c8166009c00a0729b9602b871e009844a2758852275815609c402700980468cd98c500cc02a006802200281ca299840a0ff800e1c5809a00c955e60193fe5a0a2b23bf8f0230e8f961c3971e42e896a1129a0e034854e33086da80f80c64cc403300387160028022026802a00681ca299840a0ff8ae200093fa1c3801e0c6802e1129a0e153810a33086da4cc8d4a01a80e6866402f007831a384907a25a80b61a7895682d80bd00ac01a008800a07283fe003800601d8d564c29b723618039006c00a10294d2002840a38b8022002840a0ff800e1c594ae4db94de002871e50680026e580ae2af81021c581ca2999472384801e507917200590b63bf8f022408c3a3b78f9600699e632894460ad874211a869e))))) (q (ReplayFast.packedGroup 2 0x6d86fa00480da4f6953a6e581f202b40130038016001800a10281b6000801244183fe1c5870e4fe802e11280d204280ce064955a0e2a17a8ac40070058012002840a0ff800e00180761c581ee1c3815a7b1907a86b801e8ac8f023b78f9641aa1b23558dc660490ba5ee896a17c8c56) (ReplayFast.packedGroup 1 0xa0fd800a10280065fe800a102800200180160ff800e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z691:=zu 13 0 [5,29,45] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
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
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2192:=zu 41 1 [43,45,33] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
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
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  intro h16 h56 h64 h78 h80 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u94 := (R u96 (R u95 (R u80 (zu 31 1 [30,29,15] (by decide)) 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 (zu 31 1 [30,23,15] (by decide)) 80) 95) 96)
  have u128 := (R u96 (R u95 (R u80 (zu 31 1 [30,15,63] (by decide)) 80) 95) 96)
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
  have good : Claims4 f s30529 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u80 Z821 80),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1888,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z162,(zp true [7,11] [32] 0 1 (by decide)),Z162,Z162⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R (zp false [6,29] [40] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z323,(zp true [28,41] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1314,(zp true [19,41,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3160 64),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 44 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z907,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1956,(zp false [3,20] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2663,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z190,(zp true [11,28] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R u86 Z1128 86),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2086,(zp false [9,20] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2972,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2972,Z2972⟩⟩,⟨⟨Z365,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨Z1343,(R (zp true [22,25,37] [] 0 0 (by decide)) u87 87),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u95 Z3255 95),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z559,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1731,(zp true [28,37,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z970,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1983,(zp false [3,53] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1164,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z2155,(zp false [9,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z392,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z392,Z392⟩,⟨(R u95 Z1399 95),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u45 Z2312 45),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [11,14,35] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,6,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z998,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z998,Z998⟩,⟨Z2015,(zp false [5,51] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨(R u86 Z2770 86),(zp false [9,17,33] [] 0 0 (by decide)),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1278,(zp true [19,28,37] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2206,(zp false [17,51] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3099 u128 128),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z472,(zp true [7,19,41] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1466,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk45.2.2.1.1.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z695 u16 16),(zp true [11,25,47] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1863,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1913,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1913,Z1913⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z166,(zp true [7,19] [32] 0 0 (by decide)),Z166,Z166⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2054,(zp false [6,39] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z348,Z348⟩,⟨Z1319,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1319,Z1319⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,51] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3171 64),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u96 (R u95 Z1601 95) 96),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u86 Z922 86),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1966,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1966,Z1966⟩,⟨Z2670,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z194,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z194,Z194⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),(zp true [14,38,62] [] 0 0 (by decide)),(R (R (R u86 Z1143 86) u88 88) u94 94),(R (R (R u86 Z1143 86) u88 88) u94 94)⟩,⟨(R Z2096 u120 120),(zp false [9,24] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2987,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1756,(zp true [28,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(zp false [51,53] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 53 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z985 u87 87),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,(zp false [5,9] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z247,(zp true [14,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1207,(zp true [19,25,28] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2176,(zp false [17,18] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1415,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u126 126),Z1415,Z1415⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,29] [40] 0 0 (by decide)) u88 88) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [11,19,25] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 8 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1002,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z2021,(zp false [6,9] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2802,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2802,Z2802⟩⟩,⟨⟨Z300,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z300,Z300⟩,⟨Z1301,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1301,Z1301⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z480,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z480,Z480⟩,⟨(R Z1489 u31 31),(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 9 5 (by decide))⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1875,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1875,Z1875⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2628,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z179,(zp true [7,37] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R Z1064 u22 22),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2062,(zp false [6,54] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2953,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z352 u87 87),(zp true [35,41] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1323,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1323,Z1323⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,54] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3177,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3177,Z3177⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,35,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u96 (R u95 Z1608 95) 96),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u80 Z2476 80),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z933,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z933,Z933⟩,⟨Z1972,(zp false [3,33] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨(R Z2677 u120 120),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1149,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z2100 u120 120),(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2994 u126 126),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),Z1362,Z1362⟩,⟨bk107.2.2.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3317,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1775,Z1775⟩,⟨bk113.1.1.1.1.2.2,(zp false [51,57] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z990,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z990,Z990⟩,⟨Z1991,(zp false [5,20] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z268 u22 22),(R (zp true [19,22] [32] 0 0 (by decide)) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(zp true [19,25,59] [] 0 0 (by decide)),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨Z2195,(zp false [17,24] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z3052,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,26] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1422,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 5 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,19,47] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1841,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 7 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1006,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨Z2029,(zp false [6,18] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨(R Z2810 u56 56),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z307,(zp true [26,47] [32] 0 1 (by decide)),Z307,Z307⟩,⟨Z1306,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z489,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z489,Z489⟩,⟨(R u95 Z1505 95),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk45.2.2.1.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u95 (R u80 Z756 80) 95),(zp true [11,28,59] [] 0 0 (by decide)),(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1880,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨Z2575,(zp false [3,24,39] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z883,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1944,(zp false [3,17] [40] 1 0 (by decide)),Z1944,Z1944⟩,⟨(R Z2651 u56 56),(zp false [5,17,33] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z186,(zp true [11,14] [16] 1 0 (by decide)),Z186,Z186⟩,⟨(R u86 Z1077 86),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2077,(zp false [9,17] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2965,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z357,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z357,Z357⟩,⟨Z1327,(zp true [19,59,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3216 64),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 48 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z958,(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u87 87) u120 120),Z958,Z958⟩,⟨Z1979,(zp false [3,39] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1155,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z384 80),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1383 u31 31),(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk45.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u80 Z596 80),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1781,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 3 (by decide)),Z88,Z88⟩,⟨Z994,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),Z994,Z994⟩,⟨Z1995,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1995,Z1995⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z273 u22 22),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1255,(zp true [19,26,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2202,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2202,Z2202⟩,⟨Z3067,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z455,(zp true [7,19,28] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1433,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk109.1.2.1.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨Z691,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z691,Z691⟩,⟨Z1853,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 62 4 (by decide)),Z158,Z158⟩,⟨Z1018,(zp true [14,19,26] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z2044,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z315,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z315,Z315⟩,⟨Z1310,(zp true [19,38,47] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z505,Z505⟩,⟨Z1525,(zp true [26,28,41] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 13 4 (by decide))⟩,⟨⟨(R u96 (R u80 Z809 80) 96),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1884,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1889,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨bk113.2.1.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z163,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z163,Z163⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2050,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z330,(zp true [28,47] [16] 1 0 (by decide)),Z330,Z330⟩,⟨Z1315,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,33] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3162 64),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,25,62] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1541 u22 22) u32 32),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z908 u22 22),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1959,(zp false [3,20] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2664,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z191,(zp true [11,35] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u86 Z1131 86),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2088,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2088,Z2088⟩,⟨Z2975,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z366,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z366,Z366⟩,⟨Z1353,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1353,Z1353⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z565,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z565,Z565⟩,⟨Z1742,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1742,Z1742⟩,⟨bk49.1.1.2.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z971,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1984,(zp false [3,54] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1167,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1167,Z1167⟩,⟨Z2169,(zp false [9,57] [40] 1 0 (by decide)),Z2169,Z2169⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u80 Z394 80),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u95 Z1403 95),(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 6 (by decide))⟩,⟨⟨Z618,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z999,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z2017,(zp false [5,54] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u86 Z2779 86),(zp false [9,17,39] [] 0 0 (by decide)),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z286,(zp true [25,26] [16] 1 0 (by decide)),Z286,Z286⟩,⟨Z1279,(zp true [19,28,38] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z475,(zp true [7,19,47] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1471,(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1866,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk109.1.1.2.1.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z167,(zp true [7,26] [16] 1 0 (by decide)),Z167,Z167⟩,⟨Z1042,(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1042,Z1042⟩,⟨Z2056,(zp false [6,51] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1320,(zp true [19,47,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R u107 Z2241 107),(zp false [18,51] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3173 64),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,28,47] [] 0 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u96 (R u95 Z1602 95) 96),(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z924,Z924⟩,⟨Z1967,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1967,Z1967⟩,⟨Z2674,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R u86 Z1144 86) u88 88),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z2097,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2097,Z2097⟩,⟨Z2988,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1357 u92 92),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,33] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u64 Z3276 64),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨bk113.1.1.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 53 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z986,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1988,(zp false [5,17] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z249,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z249,Z249⟩,⟨(R (R Z1222 u22 22) u32 32),(zp true [19,25,35] [] 0 0 (by decide)),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2177,(zp false [17,20] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [7,14,19] [] 0 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1416,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1416,Z1416⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,19,28] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1833,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk49.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1003,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),Z1003,Z1003⟩,⟨Z2025,(zp false [6,17] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2807,(zp false [9,20,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z302,(R (zp true [25,61] [16] 1 0 (by decide)) u126 126),Z302,Z302⟩,⟨Z1302,(zp true [19,28,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z483,(zp true [7,19,62] [] 0 0 (by decide)),Z483,Z483⟩,⟨(R Z1490 u31 31),(zp true [25,47,62] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk45.2.1.2.1.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1876,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1876,Z1876⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2648,(zp false [5,9,33] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z183,(zp true [7,47] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R Z1065 u22 22),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2064,(zp false [6,54] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2958,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z353,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z353,Z353⟩,⟨Z1324,(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1324,Z1324⟩,⟨bk43.2.1.2.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3183,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3183,Z3183⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u95 Z1611 95),(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u80 Z2479 80),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 10 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z936,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z936,Z936⟩,⟨Z1973,(zp false [3,39] [40] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R Z2679 u120 120),(zp false [5,39,54] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1151,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1151,Z1151⟩,⟨(R Z2101 u120 120),(zp false [9,33] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2995 u126 126),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z380,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z380,Z380⟩,⟨Z1368,(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1368,Z1368⟩,⟨bk45.1.2.2.2.1,(zp false [20,51] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3318,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1778,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk113.1.1.1.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z991,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1992,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1992,Z1992⟩,⟨Z2731,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u22 22),(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1226 u32 32) u56 56),(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2198,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2198,Z2198⟩,⟨Z3061,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1423,(zp true [25,28,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 5 3 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1849,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 27 2 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 6 (by decide)),Z141,Z141⟩,⟨Z1007,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1007,Z1007⟩,⟨Z2032,(zp false [6,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2827,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z308,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z308,Z308⟩,⟨Z1307,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z495,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z495,Z495⟩,⟨(R u95 Z1506 95),(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u95 (R u80 Z758 80) 95),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1881,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1881,Z1881⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z904 u22 22),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1947,(zp false [3,17] [46] 0 1 (by decide)),Z1947,Z1947⟩,⟨(R Z2653 u56 56),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z187,(zp true [11,14] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R u86 Z1078 86),(zp true [14,28,41] [] 0 0 (by decide)),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2079,(zp false [9,18] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2968,(zp false [17,24,39] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z359,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z359,Z359⟩,⟨Z1330,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1330,Z1330⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3237 u31 31),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z959,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87) u126 126),Z959,Z959⟩,⟨Z1980,(zp false [3,51] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨bk49.2.2.1.1.1,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1158,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z386,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z386,Z386⟩,⟨(R Z1385 u31 31),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u80 Z602 80),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1782,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk113.1.2.1.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z995,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z995,Z995⟩,⟨Z1996,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1996,Z1996⟩,⟨(R (R Z2758 u22 22) u56 56),(zp false [6,39,54] [] 0 0 (by decide)),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z276 86),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1273,Z1273⟩,⟨Z2203,(zp false [17,33] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z459,(zp true [7,19,35] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1434 u32 32),(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1856,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 28 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 62 5 (by decide)),Z159,Z159⟩,⟨Z1019,(zp true [14,19,28] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2046,(zp false [6,24] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [9,24,39] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z318,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z318,Z318⟩,⟨Z1311,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1311,Z1311⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [18,29] [40] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,25,28] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1526,(zp true [26,28,47] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨Z2382,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2382,Z2382⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1885,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1885,Z1885⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 37 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1890,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1890,Z1890⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z164,(zp true [7,14] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R Z1038 u88 88),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2051,(R (zp false [6,29] [46] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z333,(zp true [28,47] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1316,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3165,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3165,Z3165⟩⟩,⟨⟨Z512,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u86 Z920 86),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1962,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1962,Z1962⟩,⟨Z2668,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z192,(zp true [11,37] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R u86 Z1140 86),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2090,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2090,Z2090⟩,⟨Z2976,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z369,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z369,Z369⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3265 64),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z573,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z573,Z573⟩,⟨Z1754,(zp true [28,37,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.1.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z983 u87 87),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1985,(zp false [3,54] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1169 u31 31),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2174,(zp false [9,57] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u80 Z397 80),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u95 Z1404 95),(R (R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120) u126 126),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u113 Z2521 113),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1000,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1000,Z1000⟩,⟨Z2018,(zp false [5,57] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u86 Z289 86),(zp true [25,41] [32] 0 1 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1281,(zp true [19,28,47] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk43.2.1.1.1.1,(zp false [17,53] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z477,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z477,Z477⟩,⟨Z1474,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1474,Z1474⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 9 2 (by decide))⟩,⟨⟨Z724,(zp true [11,25,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1869,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 5 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk109.1.1.2.2.1,(zp false [3] [40,46] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z175,(zp true [7,28] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1062,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1062,Z1062⟩,⟨Z2058,(zp false [6,51] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨Z2942,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z350 u87 87),(zp true [28,62] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1321,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1321,Z1321⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3174 64),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 (R u95 Z1604 95) 96),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨Z2435,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 2 (by decide)),Z35,Z35⟩,⟨(R u86 Z926 86),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1969,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1969,Z1969⟩,⟨(R Z2675 u120 120),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩,⟨(R Z2098 u120 120),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2992,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1772,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk113.1.1.1.2.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z988 u87 87),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(zp false [5,18] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z258,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z258,Z258⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(zp true [19,25,47] [] 0 0 (by decide)),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2178,(zp false [17,20] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1417,(zp true [25,26,28] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [23,29] [46] 0 0 (by decide)) u88 88) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,19,37] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1837,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1004,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨Z2026,(zp false [6,17] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R Z2808 u56 56),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z304,(zp true [26,41] [32] 0 1 (by decide)),Z304,Z304⟩,⟨Z1304,(zp true [19,35,47] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3105,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z484,(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),Z484,Z484⟩,⟨(R u95 Z1503 95),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk45.2.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R (R Z749 u16 16) u31 31),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1877,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1939,(zp false [3,6] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨(R Z2649 u56 56),(zp false [5,9,39] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z184,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z184,Z184⟩,⟨(R Z1067 u22 22),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2067,(zp false [6,57] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2959,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2959,Z2959⟩⟩,⟨⟨Z354,(zp true [37,41] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1325,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1325,Z1325⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3211,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3211,Z3211⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R Z2482 u128 128),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z941,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z941,Z941⟩,⟨Z1975,(zp false [3,39] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2680 u120 120),(zp false [6,9,24] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1152,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z2102,(zp false [9,39] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R Z2997 u126 126),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z381 80),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1381 u31 31),(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk45.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3320,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z592 80),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1779,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨bk113.1.1.2.1.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 54 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z992,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1993,(zp false [5,24] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨Z2734,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z271 u22 22),(zp true [19,26] [32] 0 1 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(zp true [19,25,62] [] 0 0 (by decide)),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2200,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2200,Z2200⟩,⟨(R u64 Z3063 64),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1427,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1427,Z1427⟩,⟨bk109.1.2.2.1.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z679,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z679,Z679⟩,⟨Z1850,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 62 1 (by decide)),Z146,Z146⟩,⟨Z1008,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),Z1008,Z1008⟩,⟨Z2041,(zp false [6,20] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2830,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z309,Z309⟩,⟨Z1308,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1308,Z1308⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z500,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z500,Z500⟩,⟨(R u95 Z1507 95),(zp true [26,28,35] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u95 Z764 95),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1882,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1882,Z1882⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z905 u22 22),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1950,(zp false [3,18] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2654 u56 56),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z188,(zp true [11,26] [16] 1 0 (by decide)),Z188,Z188⟩,⟨(R Z1094 u87 87),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2080,(zp false [9,18] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2970,(zp false [17,24,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z360,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z360,Z360⟩,⟨Z1341,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z1341,Z1341⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u95 Z3250 95),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z960,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z960,Z960⟩,⟨Z1981,(zp false [3,51] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,19] [16] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1160,(R (zp true [19,22,37] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u80 Z388 80),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u95 Z1397 95),(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk45.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u80 Z604 80),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1784,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 9 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z996,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),Z996,Z996⟩,⟨Z2006,(zp false [5,33] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R Z2759 u22 22),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z277,(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),Z277,Z277⟩,⟨Z1275,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨Z2204,(zp false [17,33] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3080,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z466,(zp true [7,19,37] [] 0 0 (by decide)),Z466,Z466⟩,⟨(R Z1435 u32 32),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2328 109),(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 6 5 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1859,Z1859⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 63 2 (by decide)),Z160,Z160⟩,⟨Z1025,(zp true [14,19,38] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2047,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z320,(zp true [28,35] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1312,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,25,35] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1529,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1529,Z1529⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1886,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1886,Z1886⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u80 (R Z825 u78 78) 80),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z165,(zp true [7,19] [16] 0 0 (by decide)),Z165,Z165⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2053,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2053,Z2053⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1318,(zp true [19,41,62] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3169 64),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [7,26,59] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u96 (R u95 Z1599 95) 96),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u86 Z921 86),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1965,(zp false [3,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2669,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z193,(zp true [11,41] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨Z2093,(zp false [9,24] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2986,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z372,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z372,Z372⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3267 64),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z579,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),Z579,Z579⟩,⟨Z1755,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z984 u87 87),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1986,(zp false [5,6] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z244,(zp true [14,38] [32] 0 0 (by decide)),Z244,Z244⟩,⟨(R Z1173 u31 31),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2175,(zp false [17,18] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2522,(zp false [3,6,39] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1001,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z1001,Z1001⟩,⟨Z2020,(zp false [6,9] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2787,(zp false [9,18,20] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1283,Z1283⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z478,(zp true [7,19,59] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1475,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1475,Z1475⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1873,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1873,Z1873⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk109.1.1.2.1.2,(zp false [9] [40,46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2626,(zp false [5,9,17] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z177,(zp true [7,35] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R Z1063 u22 22),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2060,(zp false [6,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2946,(zp false [17,18,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u87 87),(zp true [35,37] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1322,(zp true [19,47,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3176,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 (R u95 Z1605 95) 96),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R Z2457 u16 16),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u86 Z927 86),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1970,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1970,Z1970⟩,⟨(R Z2676 u120 120),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R (R (R u86 Z1147 86) u88 88) u94 94),(R (R (R u86 Z1147 86) u88 88) u94 94)⟩,⟨(R Z2099 u120 120),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2993 u126 126),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z589,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z589,Z589⟩,⟨Z1774,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨bk113.1.1.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z989,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z989,Z989⟩,⟨Z1990,(zp false [5,20] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z262,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z262,Z262⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2192,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2192,Z2192⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14,25] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1421,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1421,Z1421⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,19,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1838,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1838,Z1838⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 61 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1005,(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),Z1005,Z1005⟩,⟨Z2028,(zp false [6,18] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2809 u56 56),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z306,(zp true [26,47] [16] 1 0 (by decide)),Z306,Z306⟩,⟨Z1305,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1305,Z1305⟩,⟨(R u43 Z2225 43),(zp false [18,20] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z485,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z485,Z485⟩,⟨(R u95 Z1504 95),(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk45.2.1.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u80 Z752 80),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1879,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1943,(zp false [3,9] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2650 u56 56),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z185,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z185,Z185⟩,⟨(R u86 Z1076 86),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2076,(zp false [9,17] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2962,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z356,(zp true [37,41] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1326,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1326,Z1326⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,57] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3213 64),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 48 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z957,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z957,Z957⟩,⟨Z1976,(zp false [3,39] [46] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2681,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1154,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2998 u126 126),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z383,(zp true [7,11,19] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R Z1382 u31 31),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3321,(zp false [39,54,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z593,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z593,Z593⟩,⟨Z1780,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 54 1 (by decide)),Z87,Z87⟩,⟨Z993,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z993,Z993⟩,⟨Z1994,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1994,Z1994⟩,⟨(R (R Z2756 u22 22) u56 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z272 u22 22),(zp true [19,35] [32] 0 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1254,(zp true [19,26,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2201,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨(R u64 Z3065 64),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1429,(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),Z1429,Z1429⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨Z688,(zp true [11,19,62] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1852,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1852,Z1852⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 27 5 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 62 2 (by decide)),Z152,Z152⟩,⟨Z1009,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨Z2043,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z310,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z310,Z310⟩,⟨Z1309,(zp true [19,37,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.1.1.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z501,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z501,Z501⟩,⟨(R Z1517 u94 94),(zp true [26,28,37] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u95 Z767 95),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1883,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1883,Z1883⟩,⟨bk49.2.1.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z906 u22 22),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1955,(zp false [3,18] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2662,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z189,(zp true [11,26] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R u86 Z1127 86),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2082,(zp false [9,20] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2971,(zp false [17,24,57] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z363,(zp true [41,47] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1342,(R (zp true [22,25,28] [] 0 0 (by decide)) u87 87),Z1342,Z1342⟩,⟨bk43.2.2.1.1.1,(zp false [20,24] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u95 Z3252 95),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z962,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1982,(zp false [3,53] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [14,22] [16] 1 0 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1161,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1161,Z1161⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u80 Z390 80),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u95 Z1398 95),(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,57] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨(R u80 Z609 80),(zp true [11,14,28] [] 0 0 (by decide)),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 57 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z997,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z2012,(zp false [5,39] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R (R Z2760 u22 22) u56 56),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1276,(zp true [19,26,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2205,(zp false [17,39] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3092,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z471,(zp true [7,19,38] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1439 u32 32),(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1862,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 63 3 (by decide)),Z161,Z161⟩,⟨Z1031,(zp true [14,19,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2048,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z321,(zp true [28,37] [32] 0 1 (by decide)),Z321,Z321⟩,⟨Z1313,(zp true [19,38,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.1.1,(R (zp false [18,29] [46] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3153 u126 126),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1538,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1538,Z1538⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1887,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 36 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
