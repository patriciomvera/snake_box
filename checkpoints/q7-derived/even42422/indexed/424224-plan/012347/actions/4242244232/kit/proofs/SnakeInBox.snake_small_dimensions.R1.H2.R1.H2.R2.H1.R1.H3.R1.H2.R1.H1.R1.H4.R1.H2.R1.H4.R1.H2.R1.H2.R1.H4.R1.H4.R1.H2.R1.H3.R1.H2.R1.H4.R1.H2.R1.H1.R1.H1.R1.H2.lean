import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24758 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215393) (lf 3589) (lf 3589)) (node (lf 60119717) (lf 58769454) (lf 60119717) (lf 60119717)) (node (lf 20746823) (lf 13491339560998) (lf 20746823) (lf 20746823)) (lf 31248999)) (node (node (lf 27022135943) (lf 47793718) (lf 27022135943) (lf 27022135943)) (node (lf 14641550885) (lf 33344778336) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853485732878) (lf 8177090014781476) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 25166254492718)) (node (node (lf 23794622089) (lf 27686640656) (lf 23794622089) (lf 23794622089)) (node (lf 25950507665) (lf 7330049980126216) (lf 25950507665) (lf 25950507665)) (node (lf 45639) (lf 16241715607602) (lf 45639) (lf 45639)) (lf 34022746348)) (node (node (lf 79499) (lf 6768202486936606) (lf 79499) (lf 79499)) (node (lf 25684698779) (lf 12255702310924) (lf 25684698779) (lf 25684698779)) (lf 115421) (lf 200999))) (node (node (node (lf 75403) (lf 205711) (lf 75403) (lf 75403)) (node (lf 6587436553) (lf 8740317266225206) (lf 6587436553) (lf 6587436553)) (node (lf 5911824443228325896) (lf 26348652604) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 12674634408839208)) (node (node (lf 40705675) (lf 15421668114516) (lf 40705675) (lf 40705675)) (node (lf 31855040165) (lf 55394364) (lf 31855040165) (lf 31855040165)) (node (lf 107089) (lf 13078997006374) (lf 107089) (lf 107089)) (lf 34022484693)) (node (node (lf 47000211) (lf 23125317656) (lf 47000211) (lf 47000211)) (node (lf 91797) (lf 8177086256685064) (lf 91797) (lf 91797)) (node (lf 102039) (lf 8176268870715454) (lf 102039) (lf 102039)) (lf 31769153)) (node (node (lf 10069198377858062) (lf 44063784) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740697655) (lf 16243326221324) (lf 8740697655) (lf 8740697655)) (lf 30256771232) (lf 208177))) (node (node (node (lf 18106885) (lf 209281) (lf 18106885) (lf 18106885)) (node (lf 61166247) (lf 7895069038252096) (lf 61166247) (lf 61166247)) (node (lf 8177095005538440) (lf 11429460593700) (lf 8177095005538440) (lf 8177095005538440)) (lf 28628523)) (node (node (lf 10615529999) (lf 17350645315704) (lf 10615529999) (lf 10615529999)) (node (lf 14911036943) (lf 16795916888106) (lf 14911036943) (lf 14911036943)) (node (lf 28105874065) (lf 12117460672554) (lf 28105874065) (lf 28105874065)) (lf 126707)) (node (node (lf 6565383) (lf 25809682456) (lf 6565383) (lf 6565383)) (node (lf 50163351) (lf 22322105356) (lf 50163351) (lf 50163351)) (lf 59093705) (lf 199949)) (node (node (lf 59064991) (lf 33330098216) (lf 59064991) (lf 59064991)) (node (lf 50165431) (lf 11701385712654) (lf 50165431) (lf 50165431)) (lf 118435) (lf 211265))) (node (node (node (lf 43851399) (lf 13425306530856) (lf 43851399) (lf 43851399)) (node (lf 5372023466279846922) (lf 33338486856) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5984586550283113540) (lf 8315628480913444) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 6561611424266754092)) (node (node (lf 14177456166022) (lf 7893138450438160) (lf 14177456166022) (lf 14177456166022)) (node (lf 8737021485) (lf 16239307053064) (lf 8737021485) (lf 8737021485)) (node (lf 108227) (lf 8317828309491754) (lf 108227) (lf 108227)) (lf 66451179)) (node (node (lf 19253271211016) (lf 7892865451577374) (lf 19253271211016) (lf 19253271211016)) (node (lf 86681) (lf 16377276024844) (lf 86681) (lf 86681)) (lf 113307) (lf 217369)) (node (node (lf 84643) (lf 8881878047178796) (lf 84643) (lf 84643)) (node (lf 102083) (lf 11702191019028) (lf 102083) (lf 102083)) (lf 30722629) (lf 216399)))) (node (node (node (node (lf 34311) (lf 221537) (lf 34311) (lf 34311)) (node (lf 7394315783) (lf 66123822) (lf 7394315783) (lf 7394315783)) (node (lf 60661447) (lf 16377557605414) (lf 60661447) (lf 60661447)) (lf 62771943)) (node (node (lf 27017945737) (lf 48842298) (lf 27017945737) (lf 27017945737)) (node (lf 8200149541) (lf 28364553770) (lf 8200149541) (lf 8200149541)) (node (lf 28105873039) (lf 6696735304340518) (lf 28105873039) (lf 28105873039)) (lf 32139496654)) (node (node (lf 23798817417) (lf 33323806736) (lf 23798817417) (lf 23798817417)) (node (lf 25816289424) (lf 12250336224264) (lf 25816289424) (lf 25816289424)) (node (lf 42519) (lf 15968447265852) (lf 42519) (lf 42519)) (lf 34021169372)) (node (node (lf 49100435) (lf 8879677144858654) (lf 49100435) (lf 49100435)) (node (lf 17205419664554) (lf 14317294477324) (lf 17205419664554) (lf 17205419664554)) (lf 66435789) (lf 214313))) (node (node (node (lf 99987) (lf 205173) (lf 99987) (lf 99987)) (node (lf 14105727525) (lf 8883528656810038) (lf 14105727525) (lf 14105727525)) (node (lf 31327621831) (lf 31985818684) (lf 31327621831) (lf 31327621831)) (lf 33481412297)) (node (node (lf 53302923) (lf 58769443) (lf 53302923) (lf 53302923)) (node (lf 16241464267940) (lf 28362962980) (lf 16241464267940) (lf 16241464267940)) (node (lf 13040393801) (lf 16240104994854) (lf 13040393801) (lf 13040393801)) (lf 65399509)) (node (node (lf 18969802318852) (lf 15413589072920) (lf 18969802318852) (lf 18969802318852)) (node (lf 84629) (lf 8600947992350728) (lf 84629) (lf 84629)) (node (lf 23374409) (lf 8388200543854660) (lf 23374409) (lf 23374409)) (lf 201607)) (node (node (lf 25677872791) (lf 24471694376) (lf 25677872791) (lf 25677872791)) (node (lf 8740695583) (lf 11428945218574) (lf 8740695583) (lf 8740695583)) (lf 54885) (lf 205107))) (node (node (node (lf 43330181) (lf 37783056) (lf 43330181) (lf 43330181)) (node (lf 44386953) (lf 27699223616) (lf 44386953) (lf 44386953)) (node (lf 20748875) (lf 8174203796737060) (lf 20748875) (lf 20748875)) (lf 62248651)) (node (node (lf 4866635141830415366) (lf 8736188997316624) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468059663) (lf 11700575672328) (lf 8468059663) (lf 8468059663)) (node (lf 30253882057) (lf 8174891796815914) (lf 30253882057) (lf 30253882057)) (lf 64868023)) (node (node (lf 40185491) (lf 27420301336) (lf 40185491) (lf 40185491)) (node (lf 25683644055) (lf 25543343116) (lf 25683644055) (lf 25683644055)) (lf 56988313) (lf 200975)) (node (node (lf 42283665) (lf 45112364) (lf 42283665) (lf 42283665)) (node (lf 98881) (lf 6697144399978510) (lf 98881) (lf 98881)) (lf 124611) (lf 200005))) (node (node (node (lf 6977933276680327) (lf 12804950881324) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 12804953031818) (lf 30118297676) (lf 12804953031818) (lf 12804953031818)) (node (lf 31867642573) (lf 13078728570916) (lf 31867642573) (lf 31867642573)) (lf 31871310509)) (node (node (lf 10876100109) (lf 14175560031248) (lf 10876100109) (lf 10876100109)) (node (lf 8737021457) (lf 11288263542792) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523140) (lf 14317294483504) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 128699)) (node (node (lf 40185481) (lf 7893140329486366) (lf 40185481) (lf 40185481)) (node (lf 65372825) (lf 14315952294924) (lf 65372825) (lf 65372825)) (lf 104091) (lf 213279)) (node (node (lf 84517) (lf 13218583964718) (lf 84517) (lf 84517)) (node (lf 5840188786643076100) (lf 16237689075732) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 64344805) (lf 211285)))) (node (node (node (node (lf 71301) (lf 207209) (lf 71301) (lf 71301)) (node (lf 15829951401634) (lf 8738530559816758) (lf 15829951401634) (lf 15829951401634)) (node (lf 14112034373) (lf 13079559568426) (lf 14112034373) (lf 14112034373)) (lf 64872167)) (node (node (lf 7048438653193348) (lf 51216448) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14645748269) (lf 28362950668) (lf 14645748269) (lf 14645748269)) (node (lf 32132404935) (lf 6697147621204006) (lf 32132404935) (lf 32132404935)) (lf 16808995413)) (node (node (lf 12116140825736) (lf 21246262296) (lf 12116140825736) (lf 12116140825736)) (node (lf 10774259678340642) (lf 13487288907784) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 111315) (lf 15969252575292) (lf 111315) (lf 111315)) (lf 65662190)) (node (node (lf 42022036) (lf 27690310686) (lf 42022036) (lf 42022036)) (node (lf 8740173357) (lf 23906509836) (lf 8740173357) (lf 8740173357)) (lf 48719) (lf 204075))) (node (node (node (lf 5509637) (lf 213369) (lf 5509637) (lf 5509637)) (node (lf 23800925861) (lf 26892341306) (lf 23800925861) (lf 23800925861)) (node (lf 31329718981) (lf 16793095694398) (lf 31329718981) (lf 31329718981)) (lf 33481396905)) (node (node (lf 9434636550935556) (lf 17072546181216) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 6589011495) (lf 14523476500522) (lf 6589011495) (lf 6589011495)) (node (lf 10891858449) (lf 8598065800838182) (lf 10891858449) (lf 10891858449)) (lf 126583)) (node (node (lf 78485) (lf 7893826718952472) (lf 78485) (lf 78485)) (node (lf 32795871380) (lf 19074653196) (lf 32795871380) (lf 32795871380)) (lf 31769177) (lf 206083)) (node (node (lf 11016497343630) (lf 26887622696) (lf 11016497343630) (lf 11016497343630)) (node (lf 8471207455) (lf 16376747580430) (lf 8471207455) (lf 8471207455)) (lf 118501) (lf 219447))) (node (node (node (lf 3936775) (lf 51195928) (lf 3936775) (lf 3936775)) (node (lf 61170345) (lf 30115151936) (lf 61170345) (lf 61170345)) (node (lf 61710027) (lf 6696735035905060) (lf 61710027) (lf 61710027)) (lf 62772907)) (node (node (lf 27821153927) (lf 8877338803584016) (lf 27821153927) (lf 27821153927)) (node (lf 14914706983) (lf 14311925749768) (lf 14914706983) (lf 14914706983)) (node (lf 15421268400328) (lf 13079533877290) (lf 15421268400328) (lf 15421268400328)) (lf 65400553)) (node (node (lf 41758355) (lf 28494047256) (lf 41758355) (lf 41758355)) (node (lf 127671) (lf 12116652214284) (lf 127671) (lf 127671)) (lf 47691) (lf 220433)) (node (node (lf 59064977) (lf 25814925356) (lf 59064977) (lf 59064977)) (node (lf 21998972991536) (lf 14312731080718) (lf 21998972991536) (lf 21998972991536)) (lf 117349) (lf 213321))) (node (node (node (lf 9804456457) (lf 51206188) (lf 9804456457) (lf 9804456457)) (node (lf 16105366963338) (lf 30118821966) (lf 16105366963338) (lf 16105366963338)) (node (lf 16245767640260) (lf 16239836559396) (lf 16245767640260) (lf 16245767640260)) (lf 34019318445)) (node (node (lf 6581131785) (lf 24465402896) (lf 6581131785) (lf 6581131785)) (node (lf 8737018385) (lf 6203875186985992) (lf 8737018385) (lf 8737018385)) (node (lf 29181184661) (lf 16791205083184) (lf 29181184661) (lf 29181184661)) (lf 32831037)) (node (node (lf 29167530633) (lf 12803044301854) (lf 29167530633) (lf 29167530633)) (node (lf 8471737907) (lf 22832763916) (lf 8471737907) (lf 8471737907)) (lf 25475661) (lf 220447)) (node (node (lf 10280713976038404) (lf 48788526) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 27567426181) (lf 13078754262052) (lf 27567426181) (lf 27567426181)) (lf 62245573) (lf 210263)))) (node (node (node (node (lf 71303) (lf 203117) (lf 71303) (lf 71303)) (node (lf 86569) (lf 27428165686) (lf 86569) (lf 86569)) (node (lf 10890807817) (lf 23664293936) (lf 10890807817) (lf 10890807817)) (lf 60657319)) (node (node (lf 71179) (lf 52528712) (lf 71179) (lf 71179)) (node (lf 14641547789) (lf 14522663851022) (lf 14641547789) (lf 14641547789)) (node (lf 14321487285390) (lf 8315628749348902) (lf 14321487285390) (lf 14321487285390)) (lf 65399539)) (node (node (lf 14317315498632) (lf 22588444696) (lf 14317315498632) (lf 14317315498632)) (node (lf 49112723) (lf 16373517940744) (lf 49112723) (lf 49112723)) (node (lf 108231) (lf 16248963387452) (lf 108231) (lf 108231)) (lf 33619041470)) (node (node (lf 57753748) (lf 33864349726) (lf 57753748) (lf 57753748)) (node (lf 11126791401141292) (lf 31165806604) (lf 11126791401141292) (lf 11126791401141292)) (lf 30257029793) (lf 198961))) (node (node (node (lf 9705989) (lf 199555) (lf 9705989) (lf 9705989)) (node (lf 46486183) (lf 30113579066) (lf 46486183) (lf 46486183)) (node (lf 29180138121) (lf 16798732839016) (lf 29180138121) (lf 29180138121)) (lf 17073763356840)) (node (node (lf 9434640309819908) (lf 66123811) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 6589009423) (lf 14527771484202) (lf 6589009423) (lf 6589009423)) (node (lf 11828556983734288) (lf 8317827772620838) (lf 11828556983734288) (lf 11828556983734288)) (lf 65400563)) (node (node (lf 109205) (lf 25004373016) (lf 109205) (lf 109205)) (node (lf 10915272581735446) (lf 12114504722444) (lf 10915272581735446) (lf 10915272581735446)) (lf 59093717) (lf 198921)) (node (node (lf 13078081645710) (lf 28498241576) (lf 13078081645710) (lf 13078081645710)) (node (lf 50691771) (lf 8314800894396430) (lf 50691771) (lf 50691771)) (lf 117411) (lf 203069))) (node (node (node (lf 39654023) (lf 51199006) (lf 39654023) (lf 39654023)) (node (lf 87595) (lf 27432884296) (lf 87595) (lf 87595)) (node (lf 14651005509) (lf 12116655366180) (lf 14651005509) (lf 14651005509)) (lf 16805829165)) (node (node (lf 7258857692533894) (lf 22586347536) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5444222897855681550) (lf 7328538151626760) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15421267873936) (lf 16240641865770) (lf 15421267873936) (lf 15421267873936)) (lf 17144231350488)) (node (node (lf 78361) (lf 8881875362824216) (lf 78361) (lf 78361)) (node (lf 65367705) (lf 13491046991884) (lf 65367705) (lf 65367705)) (lf 6237280849675981850) (lf 206101)) (node (node (lf 18979) (lf 7895890987624492) (lf 18979) (lf 18979)) (node (lf 50684577) (lf 8317824551395342) (lf 50684577) (lf 50684577)) (lf 27576869) (lf 212301))) (node (node (node (lf 4758337233298133510) (lf 99886) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6588487181) (lf 8741145926484052) (lf 6588487181) (lf 6588487181)) (node (lf 106063) (lf 7331428127767588) (lf 106063) (lf 106063)) (lf 17349179185324)) (node (node (lf 9575653213215756) (lf 7191375148781584) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 10700453749739536) (lf 8174200038640648) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8600134121530516) (lf 8317004481071152) (lf 8600134121530516) (lf 8600134121530516)) (lf 32815677)) (node (node (lf 8140299) (lf 6767927609027614) (lf 8140299) (lf 8140299)) (node (lf 8471209515) (lf 15965762901004) (lf 8471209515) (lf 8471209515)) (lf 32815693) (lf 204069)) (node (node (lf 30781297317) (lf 17343110479918) (lf 30781297317) (lf 30781297317)) (node (lf 8036082504795268) (lf 11704633152550) (lf 8036082504795268) (lf 8036082504795268)) (lf 60132005) (lf 212315))))) (node (node (node (node (node (lf 5637) (lf 217441) (lf 5637) (lf 5637)) (node (lf 8033879178167428) (lf 17072526508078) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 54366919) (lf 14315973287974) (lf 54366919) (lf 54366919)) (lf 27577927)) (node (node (lf 22720877189) (lf 51211318) (lf 22720877189) (lf 22720877189)) (node (lf 8199099917) (lf 33881651296) (lf 8199099917) (lf 8199099917)) (node (lf 6020685853485730830) (lf 8317827504185380) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 12885122300288046)) (node (node (lf 23798817423) (lf 28491950096) (lf 23798817423) (lf 23798817423)) (node (lf 25816291496) (lf 12112897269768) (lf 25816291496) (lf 25816291496)) (node (lf 61017) (lf 8601228507404338) (lf 61017) (lf 61017)) (lf 34022746332)) (node (node (lf 95899) (lf 25005945886) (lf 95899) (lf 95899)) (node (lf 25684694683) (lf 23638073356) (lf 25684694683) (lf 25684694683)) (lf 58043085) (lf 202023))) (node (node (node (lf 83595) (lf 209263) (lf 83595) (lf 83595)) (node (lf 14105727527) (lf 30112530486) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877871624) (lf 27959271484) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 12673603213496360)) (node (node (lf 44899979) (lf 55658068) (lf 44899979) (lf 44899979)) (node (lf 31856089765) (lf 32804520052) (lf 31856089765) (lf 31856089765)) (node (lf 10892384841) (lf 13491315439654) (lf 10892384841) (lf 10892384841)) (lf 66450165)) (node (node (lf 76309) (lf 8737564460603416) (lf 76309) (lf 76309)) (node (lf 125619) (lf 8317823746088968) (lf 125619) (lf 125619)) (node (lf 126615) (lf 8601230118017086) (lf 126615) (lf 126615)) (lf 51572174912)) (node (node (lf 10069198377856014) (lf 17065010289704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740697647) (lf 16244131530764) (lf 8740697647) (lf 8740697647)) (lf 30256767136) (lf 197939))) (node (node (node (lf 39129733) (lf 21915261968) (lf 39129733) (lf 39129733)) (node (lf 46486181) (lf 26893914176) (lf 46486181) (lf 46486181)) (node (lf 8177644761352328) (lf 6696460157996068) (lf 8177644761352328) (lf 8177644761352328)) (lf 29152811)) (node (node (lf 6316367371) (lf 7188076613873680) (lf 6316367371) (lf 6316367371)) (node (lf 8468059687) (lf 28366108720) (lf 8468059687) (lf 8468059687)) (node (lf 30253883081) (lf 6697148158074922) (lf 30253883081) (lf 30253883081)) (lf 64874167)) (node (node (lf 14430743) (lf 8879676339552280) (lf 14430743) (lf 14430743)) (node (lf 64847543) (lf 22858978316) (lf 64847543) (lf 64847543)) (lf 65389273) (lf 203021)) (node (node (lf 25946308249) (lf 33866971176) (lf 25946308249) (lf 25946308249)) (node (lf 50165407) (lf 6696732083115022) (lf 50165407) (lf 50165407)) (lf 124651) (lf 215361))) (node (node (node (lf 52240007) (lf 15419379335208) (lf 52240007) (lf 52240007)) (node (lf 5372024290913567754) (lf 33875359816) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31864494795) (lf 8597103459721252) (lf 31864494795) (lf 31864494795)) (lf 12815647311435820)) (node (node (lf 74257) (lf 23123220496) (lf 74257) (lf 74257)) (node (lf 6589012497) (lf 16789062871048) (lf 6589012497) (lf 6589012497)) (node (lf 124627) (lf 8601227433662506) (lf 124627) (lf 124627)) (lf 66451131)) (node (node (lf 20574972553) (lf 22590017566) (lf 20574972553) (lf 20574972553)) (node (lf 127657) (lf 16789594458124) (lf 127657) (lf 127657)) (lf 128723) (lf 218393)) (node (node (lf 85667) (lf 33331146796) (lf 85667) (lf 85667)) (node (lf 104131) (lf 12114507882516) (lf 104131) (lf 104131)) (lf 30722597) (lf 221519)))) (node (node (node (node (lf 9739) (lf 197987) (lf 9739) (lf 9739)) (node (lf 5299825134215644166) (lf 17350626701358) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 54365831) (lf 16789874468902) (lf 54365831) (lf 54365831)) (lf 64869095)) (node (node (lf 27022140041) (lf 51213370) (lf 27022140041) (lf 27022140041)) (node (lf 6588484109) (lf 14522662278152) (lf 6588484109) (lf 6588484109)) (node (lf 32132931271) (lf 6907841538446374) (lf 32132931271) (lf 32132931271)) (lf 30729779)) (node (node (lf 28093784713) (lf 33860679696) (lf 28093784713) (lf 28093784713)) (node (lf 13217941246096) (lf 7330599735944200) (lf 13217941246096) (lf 13217941246096)) (node (lf 36375) (lf 16243326221372) (lf 36375) (lf 36375)) (lf 65924799)) (node (node (lf 49100427) (lf 26885001246) (lf 49100427) (lf 49100427)) (node (lf 17205419664538) (lf 15966568210444) (lf 17205419664538) (lf 17205419664538)) (lf 113357) (lf 197931))) (node (node (node (lf 6836920372497540) (lf 207221) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14103628297) (lf 7472306008916026) (lf 14103628297) (lf 14103628297)) (node (lf 28104298121) (lf 14319194513470) (lf 28104298121) (lf 28104298121)) (lf 33481412265)) (node (node (lf 13904191757451) (lf 58803808) (lf 13904191757451) (lf 13904191757451)) (node (lf 31721609898) (lf 16246159497252) (lf 31721609898) (lf 31721609898)) (node (lf 10892382737) (lf 16377544472614) (lf 10892382737) (lf 10892382737)) (lf 66448101)) (node (node (lf 18977855382532) (lf 39869464) (lf 18977855382532) (lf 18977855382532)) (node (lf 125605) (lf 11289062546444) (lf 125605) (lf 125605)) (node (lf 31765077) (lf 8600957656027216) (lf 31765077) (lf 31765077)) (lf 201987)) (node (node (lf 25677872783) (lf 8738253802859560) (lf 25677872783) (lf 25677872783)) (node (lf 8740691487) (lf 11703823127566) (lf 8740691487) (lf 8740691487)) (lf 54887) (lf 207155))) (node (node (node (lf 51718789) (lf 51191824) (lf 51718789) (lf 51718789)) (node (lf 61166245) (lf 7895893671979072) (lf 61166245) (lf 61166245)) (node (lf 54368971) (lf 6204153822991396) (lf 54368971) (lf 54368971)) (lf 62248619)) (node (node (lf 21378702987) (lf 8876926486720528) (lf 21378702987) (lf 21378702987)) (node (lf 14914706987) (lf 12112894105608) (lf 14914706987) (lf 14914706987)) (node (lf 28105347729) (lf 8315629286219818) (lf 28105347729) (lf 28105347729)) (lf 127609)) (node (node (lf 41759383) (lf 8739763483875352) (lf 41759383) (lf 41759383)) (node (lf 98999) (lf 31180509196) (lf 98999) (lf 98999)) (lf 65385113) (lf 206095)) (node (node (lf 50676377) (lf 7893829403307052) (lf 50676377) (lf 50676377)) (node (lf 17071677) (lf 6697281838933006) (lf 17071677) (lf 17071677)) (lf 124579) (lf 202053))) (node (node (node (lf 70153) (lf 13425307579436) (lf 70153) (lf 70153)) (node (lf 16105367230114) (lf 33339535436) (lf 16105367230114) (lf 16105367230114)) (node (lf 31867640517) (lf 13491047004196) (lf 31867640517) (lf 31867640517)) (lf 34019330765)) (node (node (lf 6581132809) (lf 15412515331088) (lf 6581132809) (lf 6581132809)) (node (lf 8737020457) (lf 6907425195051016) (lf 8737020457) (lf 8737020457)) (node (lf 6128138514200037396) (lf 15966568216624) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65922747)) (node (node (lf 42283669) (lf 23126890526) (lf 42283669) (lf 42283669)) (node (lf 65360537) (lf 16789862894604) (lf 65360537) (lf 65360537)) (lf 128667) (lf 215327)) (node (node (lf 10276865685341188) (lf 47737902) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 5840189336935760900) (lf 11704364717092) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 61196997) (lf 212309)))) (node (node (node (node (lf 75397) (lf 209257) (lf 75397) (lf 75397)) (node (lf 15828072088710) (lf 25817546806) (lf 15828072088710) (lf 15828072088710)) (node (lf 9816541705) (lf 15965777612842) (lf 9816541705) (lf 9816541705)) (lf 62770887)) (node (node (lf 7048439726935172) (lf 17068653080640) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14642600461) (lf 28364526604) (lf 14642600461) (lf 14642600461)) (node (lf 32132404879) (lf 6908253855309862) (lf 32132404879) (lf 32132404879)) (lf 13097123365570644)) (node (node (lf 14315164081288) (lf 8736602387921944) (lf 14315164081288) (lf 14315164081288)) (node (lf 10774259677545490) (lf 14311925774344) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 111303) (lf 16244131530812) (lf 111303) (lf 111303)) (lf 65662142)) (node (node (lf 29569922196) (lf 28495620126) (lf 29569922196) (lf 29569922196)) (node (lf 16794286651) (lf 25517651980) (lf 16794286651) (lf 16794286651)) (lf 48671) (lf 207147))) (node (node (node (lf 9703941) (lf 214393) (lf 9703941) (lf 9703941)) (node (lf 44388005) (lf 27429214266) (lf 44388005) (lf 44388005)) (node (lf 29178038921) (lf 15969267273796) (lf 29178038921) (lf 29178038921)) (lf 17073763371208)) (node (node (lf 4830535838627795972) (lf 17347424090208) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8468586027) (lf 28364535850) (lf 8468586027) (lf 8468586027)) (node (lf 13040392721) (lf 7331840713066534) (lf 13040392721) (lf 13040392721)) (lf 31780407)) (node (node (lf 55915157) (lf 24467500056) (lf 55915157) (lf 55915157)) (node (lf 8470160935) (lf 14312731057164) (lf 8470160935) (lf 8470160935)) (lf 25473561) (lf 207763)) (node (node (lf 13078217176214) (lf 27424495656) (lf 13078217176214) (lf 13078217176214)) (node (lf 8470158879) (lf 5851894829828110) (lf 8470158879) (lf 8470158879)) (lf 120549) (lf 212283))) (node (node (node (lf 10228231) (lf 17343520503832) (lf 10228231) (lf 10228231)) (node (lf 31319216777) (lf 8881880731533376) (lf 31319216777) (lf 31319216777)) (node (lf 54367883) (lf 7330053738222628) (lf 54367883) (lf 54367883)) (lf 65918635)) (node (node (lf 27824824975) (lf 11564211523600) (lf 27824824975) (lf 27824824975)) (node (lf 14910508559) (lf 9776435043336) (lf 14910508559) (lf 14910508559)) (node (lf 14390073069712) (lf 13491852310570) (lf 14390073069712) (lf 14390073069712)) (lf 65399529)) (node (node (lf 41758343) (lf 8740313239693336) (lf 41758343) (lf 41758343)) (node (lf 65372855) (lf 12254091692044) (lf 65372855) (lf 65372855)) (lf 47643) (lf 198933)) (node (node (lf 59081377) (lf 26888671276) (lf 59081377) (lf 59081377)) (node (lf 50691761) (lf 15962004813838) (lf 50691761) (lf 50691761)) (lf 28627557) (lf 214345))) (node (node (node (lf 9808654857) (lf 25007256622) (lf 9808654857) (lf 9808654857)) (node (lf 88621) (lf 33340059726) (lf 88621) (lf 88621)) (node (lf 16247379040970) (lf 16377276037156) (lf 16247379040970) (lf 16247379040970)) (lf 17349179197644)) (node (node (lf 10876099081) (lf 8738250581634064) (lf 10876099081) (lf 10876099081)) (node (lf 10700453750265896) (lf 6274243931687944) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 32939281045) (lf 7331429738380336) (lf 32939281045) (lf 32939281045)) (lf 32828013)) (node (node (lf 56967833) (lf 13215362735134) (lf 56967833) (lf 56967833)) (node (lf 8471737899) (lf 13079533868044) (lf 8471737899) (lf 8471737899)) (lf 32817757) (lf 198949)) (node (node (lf 10280714512909316) (lf 15418957791278) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 28642216581) (lf 14315704852516) (lf 28642216581) (lf 28642216581)) (lf 62245541) (lf 214359)))) (node (node (node (node (lf 75399) (lf 207213) (lf 75399) (lf 75399)) (node (lf 6587436581) (lf 8739767510407222) (lf 6587436581) (lf 6587436581)) (node (lf 14112033289) (lf 16241460828208) (lf 14112033289) (lf 14112033289)) (lf 8671741968485542)) (node (node (lf 3938827) (lf 53577292) (lf 3938827) (lf 3938827)) (node (lf 14645746189) (lf 14523469160462) (lf 14645746189) (lf 14645746189)) (node (lf 16383207117966) (lf 8597103728156710) (lf 16383207117966) (lf 16383207117966)) (lf 34021435093)) (node (node (lf 13380115) (lf 8878027072098328) (lf 13380115) (lf 13380115)) (node (lf 63796915) (lf 16785836374024) (lf 63796915) (lf 63796915)) (node (lf 126675) (lf 16386402865212) (lf 126675) (lf 126675)) (lf 32830049)) (node (node (lf 81439) (lf 8883525435584542) (lf 81439) (lf 81439)) (node (lf 21732013667372) (lf 31703726092) (lf 21732013667372) (lf 21732013667372)) (lf 30255981217) (lf 201009))) (node (node (node (lf 18094597) (lf 201607) (lf 18094597) (lf 18094597)) (node (lf 23800925833) (lf 8741142436823098) (lf 23800925833) (lf 23800925833)) (node (lf 31327621769) (lf 5992772710976548) (lf 31327621769) (lf 31327621769)) (lf 17073762832552)) (node (node (lf 73231) (lf 66143868) (lf 73231) (lf 73231)) (node (lf 14911036967) (lf 15971283161130) (lf 14911036967) (lf 14911036967)) (node (lf 11828556983210000) (lf 8599302751428646) (lf 11828556983210000) (lf 11828556983210000)) (lf 127735)) (node (node (lf 55913093) (lf 8738526533284888) (lf 55913093) (lf 55913093)) (node (lf 10915272581729302) (lf 19879962636) (lf 10915272581729302) (lf 10915272581729302)) (lf 56994505) (lf 206089)) (node (node (lf 42286745) (lf 30108860456) (lf 42286745) (lf 42286745)) (node (lf 25954184863) (lf 11426507803662) (lf 25954184863) (lf 25954184863)) (lf 120551) (lf 205117))) (node (node (node (lf 43848327) (lf 17343522076702) (lf 43848327) (lf 43848327)) (node (lf 7931189803) (lf 27701320776) (lf 7931189803) (lf 7931189803)) (node (lf 10891856397) (lf 6697147352768548) (lf 10891856397) (lf 10891856397)) (lf 12815647313021004)) (node (node (lf 14175577117830) (lf 8737288508952592) (lf 14175577117830) (lf 14175577117830)) (node (lf 5444222897855679502) (lf 11291504691208) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 108115) (lf 16378081343530) (lf 108115) (lf 108115)) (lf 32831035)) (node (node (lf 9857674860046344) (lf 33325903896) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 98985) (lf 14315683858444) (lf 98985) (lf 98985)) (lf 113363) (lf 211225)) (node (node (lf 20003) (lf 28499290156) (lf 20003) (lf 20003)) (node (lf 25953919136) (lf 7329639273875476) (lf 25953919136) (lf 25953919136)) (lf 30726757) (lf 210255))) (node (node (node (lf 4758337233298133508) (lf 12806293058614) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14642600491) (lf 33341632596) (lf 14642600491) (lf 14642600491)) (node (lf 14919441935) (lf 8175853064191012) (lf 14919441935) (lf 14919441935)) (lf 8882779749193900)) (node (node (lf 9575653213215752) (lf 26881331216) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25950509737) (lf 8596412506852360) (lf 25950509737) (lf 25950509737)) (node (lf 8599858840176788) (lf 8177091625394224) (lf 8599858840176788) (lf 8599858840176788)) (lf 16807942717)) (node (node (lf 15482395) (lf 24469072926) (lf 15482395) (lf 15482395)) (node (lf 5660817894048293914) (lf 16240641856524) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 59095765) (lf 207141)) (node (node (lf 44386949) (lf 52465710) (lf 44386949) (lf 44386949)) (node (lf 8036632260609156) (lf 12116950016038) (lf 8036632260609156) (lf 8036632260609156)) (lf 8601235784829092) (lf 207763))))) (node (node (node (node (node (lf 9733) (lf 218465) (lf 9733) (lf 9733)) (node (lf 85543) (lf 17347405463598) (lf 85543) (lf 85543)) (node (lf 60658375) (lf 15965240741926) (lf 60658375) (lf 60658375)) (lf 27577895)) (node (node (lf 27015844485) (lf 13426116558906) (lf 27015844485) (lf 27015844485)) (node (lf 14645746219) (lf 8883534293954656) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853350202382) (lf 8599302482993188) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 62772943)) (node (node (lf 28093784719) (lf 30102568976) (lf 28093784719) (lf 28093784719)) (node (lf 23801712784) (lf 7330462296989704) (lf 23801712784) (lf 23801712784)) (node (lf 45591) (lf 13494536666172) (lf 45591) (lf 45591)) (lf 34022742236)) (node (node (lf 41760395) (lf 7894514719031326) (lf 41760395) (lf 41760395)) (node (lf 33738815147) (lf 13080339177484) (lf 33738815147) (lf 33738815147)) (lf 66435797) (lf 207143))) (node (node (node (lf 99979) (lf 218023) (lf 99979) (lf 99979)) (node (lf 14103629321) (lf 33333768246) (lf 14103629321) (lf 14103629321)) (node (lf 28104298181) (lf 31180509244) (lf 28104298181) (lf 28104298181)) (lf 12674634408824872)) (node (node (lf 53288587) (lf 55674452) (lf 53288587) (lf 53288587)) (node (lf 23667758244) (lf 14522669618212) (lf 23667758244) (lf 23667758244)) (node (lf 13040393805) (lf 14315952306214) (lf 13040393805) (lf 13040393805)) (lf 33484557013)) (node (node (lf 11415071251) (lf 8878301950007320) (lf 11415071251) (lf 11415071251)) (node (lf 47008405) (lf 8388192490790920) (lf 47008405) (lf 47008405)) (node (lf 16934037458070) (lf 8177094309748804) (lf 16934037458070) (lf 16934037458070)) (lf 197891)) (node (node (lf 5155429569463331854) (lf 17339889245224) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697631) (lf 16245742149644) (lf 8740697631) (lf 8740697631)) (lf 30255718560) (lf 199987))) (node (node (node (lf 43324037) (lf 15419373043728) (lf 43324037) (lf 43324037)) (node (lf 23800924809) (lf 8880231464079424) (lf 23800924809) (lf 23800924809)) (node (lf 8177645701663880) (lf 6907566392101924) (lf 8177645701663880) (lf 8177645701663880)) (lf 62773995)) (node (node (lf 6316367367) (lf 7891764060893200) (lf 6316367367) (lf 6316367367)) (node (lf 6319525391) (lf 28374507580) (lf 6319525391) (lf 6319525391)) (node (lf 28105872017) (lf 6908254392180778) (lf 28105872017) (lf 28105872017)) (lf 126695)) (node (node (lf 14433815) (lf 7895063669542936) (lf 14433815) (lf 14433815)) (node (lf 48058007) (lf 23664287756) (lf 48058007) (lf 48058007)) (lf 59093657) (lf 206093)) (node (node (lf 25946308241) (lf 8883526777761832) (lf 25946308241) (lf 25946308241)) (node (lf 50163359) (lf 7330050785432590) (lf 50163359) (lf 50163359)) (lf 120515) (lf 219457))) (node (node (node (lf 43855495) (lf 44123688) (lf 43855495) (lf 43855495)) (node (lf 25144153739) (lf 27702369356) (lf 25144153739) (lf 25144153739)) (node (lf 31863445189) (lf 12254094320676) (lf 31863445189) (lf 31863445189)) (lf 34019333837)) (node (node (lf 2285640201) (lf 13763241597968) (lf 2285640201) (lf 2285640201)) (node (lf 8737021481) (lf 5851894024521736) (lf 8737021481) (lf 8737021481)) (node (lf 109141) (lf 13080339183664) (lf 109141) (lf 109141)) (lf 128755)) (node (node (lf 21649239689) (lf 8737290388000798) (lf 21649239689) (lf 21649239689)) (node (lf 127641) (lf 12116920650764) (lf 127641) (lf 127641)) (lf 108187) (lf 220441)) (node (node (lf 87715) (lf 33868019756) (lf 87715) (lf 87715)) (node (lf 100933) (lf 8315626333429780) (lf 100933) (lf 100933)) (lf 26511909) (lf 201041)))) (node (node (node (node (lf 4650039322884967428) (lf 204131) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31052354215) (lf 6768205708162102) (lf 31052354215) (lf 31052354215)) (node (lf 60657287) (lf 12117486886954) (lf 60657287) (lf 60657287)) (lf 61198023)) (node (node (lf 5921439234722948) (lf 15419385626688) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14642600485) (lf 28355622920) (lf 14642600485) (lf 14642600485)) (node (lf 28105870991) (lf 8174478943081510) (lf 28105870991) (lf 28105870991)) (lf 8813030826419378)) (node (node (lf 28097979017) (lf 8883523556536336) (lf 28097979017) (lf 28097979017)) (node (lf 91699) (lf 8175024672367624) (lf 91699) (lf 91699)) (node (lf 60951) (lf 16380765699132) (lf 60951) (lf 60951)) (lf 65920703)) (node (node (lf 42284693) (lf 27421874206) (lf 42284693) (lf 42284693)) (node (lf 17205419660442) (lf 16241447165964) (lf 17205419660442) (lf 17205419660442)) (lf 129757) (lf 199979))) (node (node (node (lf 68101) (lf 203659) (lf 68101) (lf 68101)) (node (lf 14105727497) (lf 25818595386) (lf 14105727497) (lf 14105727497)) (node (lf 31327621829) (lf 15968461967422) (lf 31327621829) (lf 31327621829)) (lf 33481411273)) (node (node (lf 10346570253) (lf 58769475) (lf 10346570253) (lf 10346570253)) (node (lf 31720821924) (lf 14522670142502) (lf 31720821924) (lf 31720821924)) (node (lf 13040393745) (lf 16789862905894) (lf 13040393745) (lf 13040393745)) (lf 66448085)) (node (node (lf 76435) (lf 17062862806040) (lf 76435) (lf 76435)) (node (lf 125589) (lf 11701380979724) (lf 125589) (lf 125589)) (node (lf 23374361) (lf 8601232533936208) (lf 23374361) (lf 23374361)) (lf 203659)) (node (node (lf 25677346447) (lf 25008567336) (lf 25677346447) (lf 25677346447)) (node (lf 8471211567) (lf 12116139991054) (lf 8471211567) (lf 8471211567)) (lf 58987) (lf 210231))) (node (node (node (lf 51726981) (lf 15419375140888) (lf 51726981) (lf 51726981)) (node (lf 31317117577) (lf 28504533056) (lf 31317117577) (lf 31317117577)) (node (lf 61709003) (lf 6274522567693348) (lf 61709003) (lf 61709003)) (lf 65920747)) (node (node (lf 27821153931) (lf 21244165136) (lf 27821153931) (lf 27821153931)) (node (lf 14910510607) (lf 18269345800) (lf 14910510607) (lf 14910510607)) (node (lf 30253882001) (lf 8597104265027626) (lf 30253882001) (lf 30253882001)) (lf 31779433)) (node (node (lf 40185479) (lf 27688737816) (lf 40185479) (lf 40185479)) (node (lf 93865) (lf 31717382156) (lf 93865) (lf 93865)) (lf 8741146621743256) (lf 211217)) (node (node (lf 59064985) (lf 24472742956) (lf 59064985) (lf 59064985)) (node (lf 17071665) (lf 13075775780878) (lf 17071665) (lf 17071665)) (lf 100003) (lf 204101))) (node (node (node (lf 5509485061) (lf 45172268) (lf 5509485061) (lf 5509485061)) (node (lf 16103487915146) (lf 33876408396) (lf 16103487915146) (lf 16103487915146)) (node (lf 8318658068976836) (lf 14315683870756) (lf 8318658068976836) (lf 8318658068976836)) (lf 34019330733)) (node (node (lf 10876100105) (lf 37772304) (lf 10876100105) (lf 10876100105)) (node (lf 6588486161) (lf 7329637663262728) (lf 6588486161) (lf 6588486161)) (node (lf 6128983214411523092) (lf 16241447172144) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65918651)) (node (node (lf 40184457) (lf 8878302755313694) (lf 40184457) (lf 40184457)) (node (lf 17068247830680) (lf 12117457523724) (lf 17068247830680) (lf 17068247830680)) (lf 17209452237978) (lf 217375)) (node (node (lf 10280714513697314) (lf 17066889341998) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 28642218693) (lf 12116681580580) (lf 28642218693) (lf 28642218693)) (lf 61196965) (lf 217429)))) (node (node (node (node (lf 83589) (lf 199021) (lf 83589) (lf 83589)) (node (lf 8104935117636742) (lf 8879680366084150) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112034313) (lf 16240655521834) (lf 14112034313) (lf 14112034313)) (lf 62770855)) (node (node (lf 7048439728771718) (lf 17343530989632) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8199096845) (lf 28366102540) (lf 8199096845) (lf 8199096845)) (node (lf 32132402831) (lf 7330466323521574) (lf 32132402831) (lf 32132402831)) (lf 34022484723)) (node (node (lf 14317311564936) (lf 8877339877325848) (lf 14317311564936) (lf 14317311564936)) (node (lf 49114803) (lf 15961199507464) (lf 49114803) (lf 49114803)) (node (lf 126681) (lf 15970863194172) (lf 126681) (lf 126681)) (lf 65658046)) (node (node (lf 57753754) (lf 30106239006) (lf 57753754) (lf 57753754)) (node (lf 16793237037) (lf 26324531212) (lf 16793237037) (lf 16793237037)) (lf 115297) (lf 210223))) (node (node (node (lf 18092549) (lf 215971) (lf 18092549) (lf 18092549)) (node (lf 22726658697) (lf 27697650746) (lf 22726658697) (lf 22726658697)) (node (lf 31325522569) (lf 15970877886544) (lf 31325522569) (lf 31325522569)) (lf 17073763371176)) (node (node (lf 9434640309819914) (lf 65095288) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 6589011471) (lf 14525355555882) (lf 6589011471) (lf 6589011471)) (node (lf 13040390673) (lf 8176265649489958) (lf 13040390673) (lf 13040390673)) (lf 31254071)) (node (node (lf 55915157) (lf 8738251655375896) (lf 55915157) (lf 55915157)) (node (lf 10911423350197270) (lf 16236883745804) (lf 10911423350197270) (lf 10911423350197270)) (lf 23368217) (lf 209815)) (node (node (lf 13078217176206) (lf 8739765631359016) (lf 13078217176206) (lf 13078217176206)) (node (lf 25954186935) (lf 11289068849166) (lf 25954186935) (lf 25954186935)) (lf 124645) (lf 219451))) (node (node (node (lf 10231303) (lf 13425303909406) (lf 10231303) (lf 10231303)) (node (lf 61166217) (lf 33336389696) (lf 61166217) (lf 61166217)) (node (lf 8247326714725514) (lf 8315216164049956) (lf 8247326714725514) (lf 8247326714725514)) (lf 61707947)) (node (node (lf 27824823947) (lf 7259544870211600) (lf 27824823947) (lf 27824823947)) (node (lf 14914706959) (lf 7328125834763272) (lf 14914706959) (lf 14914706959)) (node (lf 15421268400272) (lf 14316489177130) (lf 15421268400272) (lf 15421268400272)) (lf 65399513)) (node (node (lf 48053911) (lf 30104666136) (lf 48053911) (lf 48053911)) (node (lf 48059033) (lf 22027454476) (lf 48059033) (lf 48059033)) (lf 42571) (lf 199957)) (node (node (lf 30241272465) (lf 27425544236) (lf 30241272465) (lf 30241272465)) (node (lf 50691745) (lf 16236883769358) (lf 50691745) (lf 50691745)) (lf 30724709) (lf 216393))) (node (node (node (lf 4757210232804084740) (lf 26221245486) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6588487205) (lf 33876932686) (lf 6588487205) (lf 6588487205)) (node (lf 16247378252996) (lf 16789594470436) (lf 16247378252996) (lf 16247378252996)) (lf 17349179197612)) (node (node (lf 10884489741) (lf 25002275856) (lf 10884489741) (lf 10884489741)) (node (lf 10699422554935312) (lf 11425702497288) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8600134121530564) (lf 8175854674803760) (lf 8600134121530564) (lf 8600134121530564)) (lf 32827965)) (node (node (lf 79387) (lf 41442334) (lf 79387) (lf 79387)) (node (lf 8202774059) (lf 13491852301324) (lf 8202774059) (lf 8202774059)) (lf 24422989) (lf 199973)) (node (node (lf 45437605) (lf 50364462) (lf 45437605) (lf 45437605)) (node (lf 8036632798268098) (lf 15964972306468) (lf 8036632798268098) (lf 8036632798268098)) (lf 64342725) (lf 221527)))) (node (node (node (node (lf 83591) (lf 209261) (lf 83591) (lf 83591)) (node (lf 5513169417) (lf 27696602166) (lf 5513169417) (lf 5513169417)) (node (lf 14114132489) (lf 16378899782704) (lf 14114132489) (lf 14114132489)) (lf 119401)) (node (node (lf 11278859) (lf 54085198) (lf 11278859) (lf 11278859)) (node (lf 23801976485) (lf 28357195790) (lf 23801976485) (lf 23801976485)) (node (lf 16383207115918) (lf 12254362756134) (lf 16383207115918) (lf 16383207115918)) (lf 66448115)) (node (node (lf 39660179) (lf 7470927055968280) (lf 39660179) (lf 39660179)) (node (lf 8527424342803602) (lf 7331836686534664) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108183) (lf 16386939738172) (lf 108183) (lf 108183)) (lf 32830017)) (node (node (lf 10069194215795726) (lf 23129511976) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 21732014455340) (lf 31972685836) (lf 21732014455340) (lf 21732014455340)) (lf 30256771280) (lf 203057))) (node (node (node (lf 9710085) (lf 213919) (lf 9710085) (lf 9710085)) (node (lf 31319216807) (lf 33334816826) (lf 31319216807) (lf 31319216807)) (node (lf 8177645701663940) (lf 6203878945082404) (lf 8177645701663940) (lf 8177645701663940)) (lf 120427)) (node (node (lf 6316368399) (lf 66123843) (lf 6316368399) (lf 6316368399)) (node (lf 8468585999) (lf 16246161070122) (lf 8468585999) (lf 8468585999)) (node (lf 28105874121) (lf 8601226896791590) (lf 28105874121) (lf 28105874121)) (lf 65400551)) (node (node (lf 77335) (lf 7472301445513240) (lf 77335) (lf 77335)) (node (lf 50163379) (lf 16237689055244) (lf 50163379) (lf 50163379)) (lf 65385173) (lf 208137)) (node (node (lf 42286737) (lf 8741140020903976) (lf 42286737) (lf 42286737)) (node (lf 50691767) (lf 6696457205206030) (lf 50691767) (lf 50691767)) (lf 124647) (lf 208189))) (node (node (node (lf 52236935) (lf 12529536101416) (lf 52236935) (lf 52236935)) (node (lf 5370334616419582986) (lf 28506630216) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14651005453) (lf 7330466055086116) (lf 14651005453) (lf 14651005453)) (lf 12815647313020972)) (node (node (lf 14177456430730) (lf 8878025998356496) (lf 14177456430730) (lf 14177456430730)) (node (lf 90673) (lf 21510518792) (lf 90673) (lf 90673)) (node (lf 43603) (lf 16790399776810) (lf 43603) (lf 43603)) (lf 129787)) (node (node (lf 19253271211028) (lf 33862776856) (lf 19253271211028) (lf 19253271211028)) (node (lf 98969) (lf 15964957591564) (lf 98969) (lf 98969)) (lf 113355) (lf 213273)) (node (node (lf 22051) (lf 30109909036) (lf 22051) (lf 22051)) (node (lf 35395) (lf 11427313110036) (lf 35395) (lf 35395)) (lf 28625477) (lf 213327))) (node (node (node (lf 22720877191) (lf 13425310200886) (lf 22720877191) (lf 22720877191)) (node (lf 8199099941) (lf 33878505556) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853485732934) (lf 8316590553594916) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 17349177612460)) (node (node (lf 9575653213214728) (lf 7262018771392528) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 23801975441) (lf 6204150064894984) (lf 23801975441) (lf 23801975441)) (node (lf 8600133718083732) (lf 8319478382252080) (lf 8600133718083732) (lf 8600133718083732)) (lf 34021432029)) (node (node (lf 81563) (lf 8738252460682270) (lf 81563) (lf 81563)) (node (lf 5660817894048289818) (lf 16378081334284) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 59095757) (lf 208165)) (node (node (lf 60117669) (lf 17069842143278) (lf 60117669) (lf 60117669)) (node (lf 8036632797480068) (lf 22322116646) (lf 8036632797480068) (lf 8036632797480068)) (lf 118375) (lf 211297))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 5639) (lf 5639)) (node (lf 7394316839) (lf 65073198) (lf 7394316839) (lf 7394316839)) (node (lf 52792967) (lf 16240118650918) (lf 52792967) (lf 52792967)) (lf 29150759)) (node (node (lf 27022135941) (lf 15419384053818) (lf 27022135941) (lf 27022135941)) (node (lf 14641550861) (lf 33887942776) (lf 14641550861) (lf 14641550861)) (node (lf 32132931275) (lf 11704606938150) (lf 32132931275) (lf 32132931275)) (lf 62770895)) (node (node (lf 28097979023) (lf 8741136799678480) (lf 28097979023) (lf 28097979023)) (node (lf 25816291472) (lf 8174887233413128) (lf 25816291472) (lf 25816291472)) (node (lf 42567) (lf 14319173532732) (lf 42567) (lf 42567)) (lf 17419646130396)) (node (node (lf 49102491) (lf 25811255326) (lf 49102491) (lf 49102491)) (node (lf 13081846043802) (lf 13492657610764) (lf 13081846043802) (lf 13081846043802)) (lf 113365) (lf 208167))) (node (node (node (lf 83603) (lf 199029) (lf 83603) (lf 83603)) (node (lf 6587435529) (lf 33870641206) (lf 6587435529) (lf 6587435529)) (node (lf 31325523653) (lf 31717382204) (lf 31325523653) (lf 31325523653)) (lf 12674634408300584)) (node (node (lf 44906123) (lf 17345813477460) (lf 44906123) (lf 44906123)) (node (lf 16241464267940) (lf 14523474927652) (lf 16241464267940) (lf 16241464267940)) (node (lf 10892384785) (lf 15965226039334) (lf 10892384785) (lf 10892384785)) (lf 65399525)) (node (node (lf 11415071237) (lf 14176633773080) (lf 11415071237) (lf 11415071237)) (node (lf 64317093) (lf 8599298724896776) (lf 64317093) (lf 64317093)) (node (lf 25473621) (lf 8317831799152708) (lf 25473621) (lf 25473621)) (lf 199555)) (node (node (lf 21650814607) (lf 7893828866436136) (lf 21650814607) (lf 21650814607)) (node (lf 8740695599) (lf 16799258171404) (lf 8740695599) (lf 8740695599)) (lf 52837) (lf 202035))) (node (node (node (lf 51712645) (lf 42803216) (lf 51712645) (lf 51712645)) (node (lf 31319216805) (lf 27430787136) (lf 31319216805) (lf 31319216805)) (node (lf 8177645701662856) (lf 7329778860313636) (lf 8177645701662856) (lf 8177645701662856)) (lf 65919723)) (node (node (lf 10615537167) (lf 20438855696) (lf 10615537167) (lf 10615537167)) (node (lf 14910510631) (lf 31730751548) (lf 14910510631) (lf 14910510631)) (node (lf 30253883025) (lf 7330466860392490) (lf 30253883025) (lf 30253883025)) (lf 126647)) (node (node (lf 14429703) (lf 26883428376) (lf 14429703) (lf 14429703)) (node (lf 64843431) (lf 41973772) (lf 64843431) (lf 64843431)) (lf 65385161) (lf 208141)) (node (node (lf 30249665183) (lf 12804923350060) (lf 30249665183) (lf 30249665183)) (node (lf 13219823971486) (lf 12113702576142) (lf 13219823971486) (lf 13219823971486)) (lf 120483) (lf 222127))) (node (node (node (lf 52252295) (lf 51204136) (lf 52252295) (lf 52252295)) (node (lf 31590275755) (lf 28507678796) (lf 31590275755) (lf 31590275755)) (node (lf 31864494789) (lf 6697284791723044) (lf 31864494789) (lf 31864494789)) (lf 34019333805)) (node (node (lf 6581132813) (lf 14038120553488) (lf 6581132813) (lf 6581132813)) (node (lf 6589010449) (lf 6203737748031496) (lf 6589010449) (lf 6589010449)) (node (lf 15725791765) (lf 13492657616944) (lf 15725791765) (lf 15725791765)) (lf 128747)) (node (node (lf 42283671) (lf 8878027877404702) (lf 42283671) (lf 42283671)) (node (lf 65372841) (lf 22295890956) (lf 65372841) (lf 65372841)) (lf 128715) (lf 210207)) (node (node (lf 91811) (lf 8883527314632748) (lf 91811) (lf 91811)) (node (lf 11428729413) (lf 14313536387092) (lf 11428729413) (lf 11428729413)) (lf 62247653) (lf 206161)))) (node (node (node (node (lf 69253) (lf 199017) (lf 69253) (lf 69253)) (node (lf 12529537205382) (lf 25012237366) (lf 12529537205382) (lf 12529537205382)) (node (lf 102985) (lf 22858987562) (lf 102985) (lf 102985)) (lf 61197991)) (node (node (lf 7047339141565572) (lf 50415168) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149517) (lf 14527762571272) (lf 8200149517) (lf 8200149517)) (node (lf 32132931215) (lf 12116923801638) (lf 32132931215) (lf 32132931215)) (lf 125557)) (node (node (lf 28097987217) (lf 7892177451498520) (lf 28097987217) (lf 28097987217)) (node (lf 10770410849977362) (lf 13074970474504) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6165082517612825622) (lf 14319978842172) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64872127)) (node (node (lf 58016405) (lf 8880501778585630) (lf 58016405) (lf 58016405)) (node (lf 17205014647962) (lf 16791205077004) (lf 17205014647962) (lf 17205014647962)) (lf 49759) (lf 203051))) (node (node (node (lf 3412485) (lf 211321) (lf 3412485) (lf 3412485)) (node (lf 10421727417093128) (lf 8879680902955066) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 28104297097) (lf 16243339876414) (lf 28104297097) (lf 28104297097)) (lf 33481411241)) (node (node (lf 9432437527680004) (lf 58820192) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 31721609892) (lf 28363487270) (lf 31721609892) (lf 31721609892)) (node (lf 13040392777) (lf 8175853332626470) (lf 13040392777) (lf 13040392777)) (lf 8883537143515348)) (node (node (lf 55913107) (lf 17337741761560) (lf 55913107) (lf 55913107)) (node (lf 64309909) (lf 12113699413004) (lf 64309909) (lf 64309909)) (lf 25473609) (lf 205711)) (node (node (lf 25677344399) (lf 25813876776) (lf 25677344399) (lf 25677344399)) (node (lf 8471211551) (lf 21512091662) (lf 8471211551) (lf 8471211551)) (lf 6381115388755739682) (lf 214327))) (node (node (node (lf 69127) (lf 42807320) (lf 69127) (lf 69127)) (node (lf 46486153) (lf 8881056097806400) (lf 46486153) (lf 46486153)) (node (lf 53843595) (lf 11704338502692) (lf 53843595) (lf 53843595)) (lf 62772939)) (node (node (lf 21378702983) (lf 8736601314180112) (lf 21378702983) (lf 21378702983)) (node (lf 8468057615) (lf 13487288883208) (lf 8468057615) (lf 8468057615)) (node (lf 30253879953) (lf 12254899627050) (lf 30253879953) (lf 30253879953)) (lf 13237654830239832)) (node (node (lf 48050839) (lf 7895888303269912) (lf 48050839) (lf 48050839)) (node (lf 93849) (lf 11704333781004) (lf 93849) (lf 93849)) (lf 48733) (lf 216337)) (node (node (lf 50676369) (lf 25009615916) (lf 50676369) (lf 50676369)) (node (lf 17070641) (lf 13488094214158) (lf 17070641) (lf 17070641)) (lf 8530729332999330) (lf 209221))) (node (node (node (lf 5509489161) (lf 45123116) (lf 5509489161) (lf 5509489161)) (node (lf 8245948021818506) (lf 8883531609600076) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15146256012484) (lf 15964957603876) (lf 15146256012484) (lf 15146256012484)) (lf 31869737645)) (node (node (lf 10884489743) (lf 17061789064208) (lf 10884489743) (lf 10884489743)) (node (lf 8737020433) (lf 8174062599686152) (lf 8737020433) (lf 8737020433)) (node (lf 6128982939130169364) (lf 16378886649904) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 129661)) (node (node (lf 42283657) (lf 12528165346334) (lf 42283657) (lf 42283657)) (node (lf 95803) (lf 12254897001484) (lf 95803) (lf 95803)) (lf 25475669) (lf 218399)) (node (node (lf 5263725831013024772) (lf 13219120837678) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30789702341) (lf 22053681188) (lf 30789702341) (lf 30789702341)) (lf 64346853) (lf 221525)))) (node (node (node (node (lf 99973) (lf 200045) (lf 99973) (lf 99973)) (node (lf 15829951136902) (lf 26891292726) (lf 15829951136902) (lf 15829951136902)) (node (lf 14114132549) (lf 16378094476330) (lf 14114132549) (lf 14114132549)) (lf 64868007)) (node (node (lf 7048439728771716) (lf 52512328) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14645746213) (lf 55343116) (lf 14645746213) (lf 14645746213)) (node (lf 16383207118022) (lf 8174891259944998) (lf 16383207118022) (lf 16383207118022)) (lf 33484564181)) (node (node (lf 14317315498638) (lf 7892864646271000) (lf 14317315498638) (lf 14317315498638)) (node (lf 63794867) (lf 16236078462984) (lf 63794867) (lf 63794867)) (node (lf 111255) (lf 16245742149692) (lf 111255) (lf 111255)) (lf 64609470)) (node (node (lf 57750676) (lf 33327476766) (lf 57750676) (lf 57750676)) (node (lf 16794286637) (lf 27938289676) (lf 16794286637) (lf 16794286637)) (lf 12391577405141072) (lf 216367))) (node (node (node (lf 5511685) (lf 221561) (lf 5511685) (lf 5511685)) (node (lf 31317118629) (lf 28502960186) (lf 31317118629) (lf 31317118629)) (node (lf 31329723081) (lf 16245755795536) (lf 31329723081) (lf 31329723081)) (lf 16042568028328)) (node (node (lf 9434640309031940) (lf 65111672) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14911036971) (lf 14526160865322) (lf 14911036971) (lf 14911036971)) (node (lf 11827525788405776) (lf 8177090283216934) (lf 11827525788405776) (lf 11827525788405776)) (lf 31247927)) (node (node (lf 76421) (lf 8878989144779800) (lf 76421) (lf 76421)) (node (lf 10915272581735462) (lf 11702186289164) (lf 10915272581735462) (lf 10915272581735462)) (lf 31765017) (lf 222127)) (node (node (lf 13078217174158) (lf 8880503120762920) (lf 13078217174158) (lf 13078217174158)) (node (lf 25954186911) (lf 6696319766251534) (lf 25954186911) (lf 25954186911)) (lf 117443) (lf 198973))) (node (node (node (lf 37556871) (lf 42810398) (lf 37556871) (lf 37556871)) (node (lf 8174891678910600) (lf 33873262656) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 105037) (lf 8385584908751908) (lf 105037) (lf 105037)) (lf 121453)) (node (node (lf 10877042234502) (lf 7892863572529168) (lf 10877042234502) (lf 10877042234502)) (node (lf 5444222897855681574) (lf 10188751906824) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 15421268398224) (lf 15965762910250) (lf 15421268398224) (lf 15421268398224)) (lf 65393369)) (node (node (lf 6414433838244998) (lf 8741137873420312) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65367721) (lf 13078728558604) (lf 65367721) (lf 65367721)) (lf 38427) (lf 202005)) (node (node (lf 7894515137982608) (lf 27693980716) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 25954181793) (lf 16374323247118) (lf 25954181793) (lf 25954181793)) (lf 27576901) (lf 211277))) (node (node (node (lf 4758337232222555140) (lf 83502) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149547) (lf 30120394836) (lf 8200149547) (lf 8200149547)) (node (lf 16247379040964) (lf 6909215659555876) (lf 16247379040964) (lf 16247379040964)) (lf 16317982808236)) (node (node (lf 10884489737) (lf 25807585296) (lf 10884489737) (lf 10884489737)) (node (lf 10700453750263824) (lf 7329775102217224) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 7755433910044820) (lf 8316592164207664) (lf 7755433910044820) (lf 7755433910044820)) (lf 32823869)) (node (node (lf 8140307) (lf 6556821374921758) (lf 8140307) (lf 8140307)) (node (lf 16524801579) (lf 14316489167884) (lf 16524801579) (lf 16524801579)) (lf 32815701) (lf 202021)) (node (node (lf 23264053893) (lf 17068231524398) (lf 23264053893) (lf 23264053893)) (node (lf 7473132551373956) (lf 16239850215460) (lf 7473132551373956) (lf 7473132551373956)) (lf 64342693) (lf 210267)))) (node (node (node (node (lf 99975) (lf 201071) (lf 99975) (lf 99975)) (node (lf 14103629349) (lf 28501911606) (lf 14103629349) (lf 14103629349)) (node (lf 5912387943877872708) (lf 25543343164) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 16267907625)) (node (node (lf 11279883) (lf 54101582) (lf 11279883) (lf 11279883)) (node (lf 31856089771) (lf 28364587050) (lf 31856089771) (lf 31856089771)) (node (lf 16383071587470) (lf 8175028698899494) (lf 16383071587470) (lf 16383071587470)) (lf 34022484709)) (node (node (lf 40708755) (lf 7893139524179992) (lf 40708755) (lf 40708755)) (node (lf 91813) (lf 8176261622958088) (lf 91813) (lf 91813)) (node (lf 126663) (lf 16799258171452) (lf 126663) (lf 126663)) (lf 32817729)) (node (node (lf 10069198377858070) (lf 15415736556584) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 97855) (lf 32779565068) (lf 97855) (lf 97855)) (lf 15491466895520) (lf 207153))) (node (node (node (lf 18098693) (lf 211867) (lf 18098693) (lf 18098693)) (node (lf 44387977) (lf 33871689786) (lf 44387977) (lf 44387977)) (node (lf 7614145052117128) (lf 6274247689784356) (lf 7614145052117128) (lf 7614145052117128)) (lf 29153899)) (node (node (lf 10611335695) (lf 66160252) (lf 10611335695) (lf 10611335695)) (node (lf 14914708015) (lf 16383600024618) (lf 14914708015) (lf 14914708015)) (node (lf 30253883085) (lf 6274935689863210) (lf 30253883085) (lf 30253883085)) (lf 65400503)) (node (node (lf 8139287) (lf 7894513913724952) (lf 8139287) (lf 8139287)) (node (lf 50163367) (lf 22053668876) (lf 50163367) (lf 50163367)) (lf 56994457) (lf 198925)) (node (node (lf 50676383) (lf 8881877510307880) (lf 50676383) (lf 50676383)) (node (lf 50691743) (lf 6204150870201358) (lf 50691743) (lf 50691743)) (lf 118467) (lf 209815))) (node (node (node (lf 39657095) (lf 13424769657896) (lf 39657095) (lf 39657095)) (node (lf 5372024291182269986) (lf 30117249096) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14649952781) (lf 8174890991509540) (lf 14649952781) (lf 14649952781)) (lf 12814616116631596)) (node (node (lf 14177456430726) (lf 7048713514014736) (lf 14177456430726) (lf 14177456430726)) (node (lf 6589012521) (lf 15964429144072) (lf 6589012521) (lf 6589012521)) (node (lf 109267) (lf 8175853869497386) (lf 109267) (lf 109267)) (lf 66451187)) (node (node (lf 9857674860046344) (lf 8883524630278168) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 127681) (lf 16239836547084) (lf 127681) (lf 127681)) (lf 128733) (lf 214297)) (node (node (lf 26147) (lf 8741140557774892) (lf 26147) (lf 26147)) (node (lf 101059) (lf 6204151675507732) (lf 101059) (lf 101059)) (lf 28625445) (lf 215375))) (node (node (node (lf 27015844487) (lf 15419383005238) (lf 27015844487) (lf 27015844487)) (node (lf 6051088909) (lf 8883532683341908) (lf 6051088909) (lf 6051088909)) (node (lf 6020121941324106766) (lf 7331840444631076) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 122479)) (node (node (lf 21647138441) (lf 27418204176) (lf 21647138441) (lf 21647138441)) (node (lf 25950509713) (lf 11700580406280) (lf 25950509713) (lf 25950509713)) (node (lf 48729) (lf 8601228238968880) (lf 48729) (lf 48729)) (lf 17419646130396)) (node (node (lf 79507) (lf 8878989950086174) (lf 79507) (lf 79507)) (node (lf 25684698795) (lf 16790399767564) (lf 25684698795) (lf 25684698795)) (lf 66437853) (lf 197927)) (node (node (lf 45435525) (lf 54041646) (lf 45435525) (lf 45435525)) (node (lf 101959) (lf 13079022697510) (lf 101959) (lf 101959)) (lf 29151847) (lf 213345))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x307847a31a4f4b321859a04f84c13c6cc1e11e9b412d3c0aa16283b23c684162d38b560f68f4a4134f1b0ec8efe3c0907241d8ee63c683da2d4904d3bbdb463bb50433bc87323ddd0423dd47031c0835a1e3504f04f858a130503b05184d940ccb1a381501b2c28e053d4cc1a21f4f4b3308ee5397db363b943e70ec83e5396c80a2224df710f95ed349c7a61844c7b04d81ce05748ef03384291fec0966ac40131fe846600443133228ce905bc3160c48055004c63e5858df623b8f1e3968f4e004816e6b28c7a39748ef57b87fa1259642302801205b9aca5808d2610c904e0ee84be12e8b5a003801610588ee1894e8341d8e813d1cb123814c7b1b78c79392ce4a0064e5f004960205b960a18f96264e39615394c0c21368b7610b4e1315f85e537dc3ea1fe4cfb0c48715004ccfa328801133ec7fa11995ee0ed84965908d2659283ea195863e589964e5858baa3458012325964637d90de384401300487fa0fa86de0f084d5004c01233e4e4f2f98ce9004c01231ec7fa11995ee0ed8656194964e56c8d1608d8625004c7fa11995ee05b960a0f0801215c857656a964a0518ca20fa84d9004c0126c44b5f0d781ad004c7fa11995ee3d28e523c083b610c84965908c0a10580aa56a81460048f52397901a3d18e4e3db8d260f08baa3458b5e31e84da15096265918df61cd4d2705b8d26582502b4169031405db2617b425727282553b2ca7627c4e6f23588ca2b647fb05b960a1fe8d27568851e58947fb589865659387fa016809a58e809256c8dea3494e6b41c8f45349c9ce2f08d26331823633e4d273458cfb18f96152edce6e3b247fb5898656593816e582865256c90165918bb637d8e021e7863e5858d1608d8cfa568806e1ce8cc63de8e6a1fe4cfb10093c9331cd260958cfa41547fb405865256c865659389ca273963a1ef87fa22b8cc5405c65256c9626195964e0f08be6101854218f960240e96160ee86ea34582361899b223d3905a3c74e1331f8bfe32e8b5e40a90724054e033808abe3845b570318a496d4c7be1fe4cc7195964e589964637d8bb63315b4f3728d196d2cc1231b50533048c693e6c7ba1f58d263e690424145b473968f721ce5b4303084256cfce8241d8f356cec41e10880322dd84e140ed60205b960a6b2856a40e80c256a503b580816e58283c26b2856e1098c2a5924e6b39a90396cdd0723bf4f073968f056cccc8e6cbcc922b65b2305b9b225825b2b1799b273bf90723cc5b23568813a13c84b96c7cf02547d0763c6504f1ba962540dcc96136501f0c187153c5c7be0268bf21fc4eb31ef809a2fc87f527dca7a27d4e673bf8e4e4078c4133ece663ac4cc341c8f1523bcf0241d8f4905bc16e41348e300c84d9192c8ee2ae88e10ffdaae0cb416f192963a2fc85465919626568853a58083fe32084e619495b233e9616193964e2ed964e37d95b201b813a32084e65479b1e330816e40d8e8b3fd8e896c7c7be22b87f21fe8ea729d8e7f2c389f133ec06e1ef813a0ee86ea08d84c63c58e4e39f8ea605b825622b89ca1fe464b568853a580813a151964632083ba58984e62ee88be01d864a58586ea1318cfa3c5464b01d87ba192864e56c964e273816e1f59b1b3a1905a3e54cfb3938cf9413c4860f09b1658e904e008805a02495b218f8656585964e58983be08d8d1627382563a98e4e3d186261b786ea1349601413c4866c5963a0f08406194863e1958b662e88be656c96165939626591823627383be3458df6349904e3938f4618986de1ba84d65805b170f0809a2fc84056c4c6565935b0f40c9b0b4168eed6c1ccaa05484dd33ece7e05b4cf333c8b6633e5b030ee80aa16284156b5ca2a2899ad56bfce9a06fd07e3b341bb06e803206f5afb4cb92126bdc17e5395af36bd9af247f89464805af747d94b225394b56bcc96225594c96b9cd9a6b95aef0298c0a1055aeb4e1938234893716b9cde65435ae30548ad96b7c3a22638b456b6c14632584e16b5cb363888ace24b5ad32888ad94e3c4ee1ba938d31dcc764c55acf28582bd3ead04a3ea5acb57b960a15896012cfca822678b3d6b1c19e0d84c774b18c3e4cb4c7331d8b6231c5ac317492556afc5c64e855df111843657748632a18b410d8c2fa0d8484f218884e2925abb3288d116adc71e223cdda3758b9d0c2c30a01548832238a262205ab31ef89e62fa87f9327cc9e3268ad96abc2fe0c080556aacffe313d07a3f54c4b3138b4e3124e172928e162b65aa72ae8b396a8c806225897a24c5a9f20189396a6c80626189316a5cdd238a5a932649a8f2be8b396a2cca21385a872c683316a0cb2629b827e0d19a7f0b09a7b3b3907e3ad4fcb13484da0c18ca632a8ad91c4cf9241d8fc91c3c7122b5870d69dc60210180221365a732f48c6569bccca69accd62e75a673338cda2e75a630c383652a7c7525ac49ff26e89fe2a789d9697c2fa0d956b30a2833d575c3b20f7559f5758072019959d575d6b201795d5) (ReplayFast.packedGroup 6 0x735cafe2d15cb32a18b49719cb022d15bf322488fd6d1caae23f5b3b3278d116bbcdba38a5abf2bd8a722ce5a772c382723569be20cb55df36e8e2123ec89223e508302587f141fcc62220507b2bd8b4141dc0ba29250732f78be236c8a3e21e506b23088fa3ed8fad34bcd2e6d150672c89cb1416cc8a33b4f9b2f08f99415c5fe69d4fcb0f28fc91ddca661dd45d71759c65412cb1e6fc43df2f283dd411c3ca6ce4e530f28e5140bc3ca41548e30f288e1409c44257747d31749abd189c44a6bb43432c98341188c3be188461f0ef8625130c3be18744170ed84150eec3ba13044bb0ee84b9131c3ba13144bf0ee84bd1eec7ba1f447d71ee87d5277c9ba27743db0ec83d923fcb2223f49db26e89d9274c9ba274434b2c983490cecb260ce43472c98345242cb2224249072c8890523ecb2223e49032c889010f8c3b20f843d70ec83d5006d05a0064eaf4168ead3e4d0763e44eab41d8ea93bad0763ba4ff741d902d3a7d04a3a74e5741a8e553c4d06a3c44ff341a90653f9d07a3f94fb341e8fb12acd07e2ac4f2b41f8f293dfcf7e4204fef3df90453facf7e4094f9f3df8f9d3f3cff63f34e973fd8e9539dcff639d4e4b41c8e492accfee2ac4fe73fc8ab1287cfea2874e573f98a1d006ce560065cd30a2833f2c9833d733ca662cbcb1e2cb5ccb0be83760a583652a7cb262a74f4b0ee8f4940ec3ca40e5b430f19b416b6c3ca6b65cc730a9ab96a2c3ca6a247eb1ef87e91fdc7be1fd4d1b2718d19101c3c2101442b0f1842910bc3c610b44d30f284d1109c3c610944230f18421107c3c610749fb26f89f927bc9be27b48ab1f188a91fbc7be1fb47f31ef87f1138c3ca13844d70f284d5137c3ca13744db0f284d9576c012576463b0f386390aac37e0aa5cc336e9c5d6d3cd826d34f1b0f18f196c1c3ca6c15a932a09a9172fc08e23749f329e8b0e26f827227c5cbb2028a4972dcabe2b5832d72cc33a2ab88fd72bc806262888927ccd5227c5bdb0a19ab32998b1e0b09bda6ac5cab22588e56f0c27e6f05ba32c68d466e85ca70858129728cbd23578b7a31a5c9f0a186756d6cd8a6d65c9b36e9c7d70dcb0e26f827270d5c972018a49724cf663b4502b32f8f9740a8f9570bdc2e367419f065819e0155c8f2be897e2365c8b2c9827e0cf5c873708dbe2e74fa741a8fa53e2cb9e34f8d7236c4edf3b78f8a1e851bf03991bd3d3d05a3d35c83363878d09aca7e09a5c7f1e29601275c9ba2755c7b3229c1571dcc3e4e95be729e9be53d5ced63d78675398cf560068ff6398426b356826971ccbce2e756b303782c13e3cb261d996b107ec1fa3a8cf8e3a84fb741f8fb571bcdc671acd463815c6717891c540dc3ca40d5be726f9be56a6c9be6a65c63172874e1e85c5f35d8e253b2c9be2c28d5a3b25be73509be5716d95222e96cd09ac9be2c28269715cb123824f2f103867509dd04a3cb425f09d825d714c30e0dc5c4f2258ad9712cad223a5c4709f900d710cd8e7015c3f2af8ac21c55c3b26e8d222765c3735689f170cc91e06e5c2f313906170acdba363877a3894ea726f8ea53d9d07a3d95c2726e87ce2744f5b41f8f59708ca8a2d05c1f2c683066f49c1b1968325703c2620c19c0d3f8d07e3f88a1d705cd823628b9d6d9c37e6d9877e2918e2539fc9be39f5c130989c0f2c683253f0d04a3f05c0b348900d701cdba3895c0303882c1406cd5a4065bff225892d6fbc77e3749bee3895a631e19a6109ac26a27c42ab0be82a96fec9c62b65bf73078c6d0adc0e20ad5bf3297896a2cb5bef2919beb1db9a616f9cb0a27c4ee33e38ee16f8cad63815bdf3b586723d7d06a3d75bdb4008ebf41a8ebd35ecd7a35c8b9d097c25e0155bd72c69bd33718e056f3c77e0d98ad63895bcb0a1875e6f05bc70df9b651ddcb1e0bd8b2e3fe907e09f87621dd5b671df9a5d3b3db663b35bc32998b1e0bd9b9e0cf5bbf3738dca2e75b4f2719b4d27dc9be27d5bbb16699dd6edcdd21e18e316eccb166ebc98222588dd6eacbce33a49eb26f89e96e9c3a22d055ab32295a96e8cdba3815b9f69e82b96e6c27e6db412f2038a4904ac12a007812d6e5cdba6e4cafe3815b8f3049b8b2f38c6d6e1c0e22105b8334c8d4e2e75b7f2c68e096d9d07e3fe47773b3833d0aac7760aa83656b1c2a66b1500f29689ba6d9500b4028f8b4038f896deca866dac3a66da560b1e096096ddcb022185b7320188896dbcb261d282f60cf5b6b2c08b413f5c8463e8cfd641e8fa16d9c9da0ae8fd641e8eb96d8cdd235d9b5f1dc8e256d6cc123885b4726f8d4a3278b9d34fcd2a34f8b9d6c8d00e3b75b132bf8b416b2cece41f8f816acca662cb43df02083dd6a6cb061f689ed592ca6e0b056472299a993bfc0ee3bf907239c561730c8c2e292560b37496033638e2557bcbaa3668c4123bc3c630c88ed3b1d00e3b155b32f38c6956acbce33b55a30538ad94e3cbde38150df2a38a49238cc2a32888e210b505732584d5413cbce)) (q (ReplayFast.packedGroup 6 0x28f723db9b0a33083e600184c5130d04232284e637797ce1ba87322d58f723db8f4e33084c612f801604f84c2344891e2d4976d5f3d8d262097b71bc976719990f743d90fa69950430f1842a00f9a652d5cb5a2d586ea1cc8f723db8f4e3c18cc2187862200584ba34484222478b52621976e1039b012d4c6661649765159c61a1c386b619584e61e490421598b5a2d498da1ba87323dc8f4e187823619697b52d4cb5a2d484e61e4800a6879a0e02086f20f98ee639a84221888666652400b2d68b521ba87323dc9b0a3d383e6002861d410da4a68a99020208bca0f99ea24104f231b887322ec80823c7cf726c283e5159c656139856617d84221e4865a1ec98561bc9eaa3c78f226c28f761cc97ce68798da01f8bae0f945671e486b615998f26799a0e11486ea4d645671bc9eae1cc8f6e33084be159858610899297abd9d263684524d65eab13184be04e85865b45ea70129c15750ca4e7505ea37a886f21b899ad7a8da121ba99bd3b3ca4e3b35e2f17f9e2d7a7c97e2ce5e9b3229e971398ced7a4ddc631a5e8f5a184fa59f5e8b14c989d7a1cca2135587b1129879013c04e0149c157a0c02a00b9c15755cc2a7555e7f0df830979ec9022a88b2d290ce2a38b8d8a6ef42a329082a20a99e7a24c4aab2aa8e5579ec1aa0155e772df8b8a3445e732d98d1179bc42e3628c2a38c5e6b2c389e9799c73e33f9a95798c3060cb47171c387160c584d9797ca6e0ae5e5b0c18329795da663825e532af8ac21c65e4f22980556a6ca766a64e63398861d78cc572604436f2dd8c650c2c2fa0ca419f78c819e78c836e0da82a60c25e4b7058e2d0ccc3020bf810603e80550c8c3222b08331209c96a2095b5f3749b5d791c1a608b5e433119e3f3fa8ef978ec30e0da5e3720581a224c5e330a89a5d78bc39e1ed5a6b3229a6978acb123388e09789cc4603b902339d9021788c91e26a5e1f2248901778c2867785cdb0a99cd9786cafa7865bcf74a8b4228a8a2e6f35d2b2b08abe1df9d2a1df8e2520fcfa6366883d70bca5670b89d9786c99a2d15e172e18ced784db223d85e0f06393af4eb8349782c3060c95e070bd9cd31d7828a6e79cd177fdb0a3a15dfb77e9e0277f998214a96d9780c4ea14585125b85dff13e84fe5c15dfb41b98b25a88506625506f41b969e147989d666c4ea146851266c529f13e8502676506f13c84ee5aa506308e82ad417d9e25c785066664fe32b79c4520aca624a7482326e88223f48fde3138fe22ed90620af882a36749ff09f9b9e72249df0259b51209c0e26ac482326e89fe27788260af8eb62ed8fe241b8821209c82620d8fe24178d9d77dc28a0a192254a7ca5629b929d214c86e2148a4977ccc1a3058a4953ccade276528b2938a5a29492894a9d2a629994f1771cbd27715def25e88dd77acbca3bbceee0f65de70a182b9275c7ce2755de309f92f9777c5f6157551f5478f35776c99608a5dd70c19d853b3cece76a5dd3224818e74151bf03791bd773da7a74f5dcb0518055394c1463945dc72f38e01770c91e26b5daf32884d971bc6e21cc4e4f3258e4d2c7d3a20e98b1d4ebdd022414b1f4e89dae70a8b1d48ecb1a71b4b1f49093ba4ed9ba248e9dbe7648b1a36e8e0a2f7839e0df8d3a4b5827e2b789ba2c791c643690e24e693c64e793923599d3e1dd8ed625089662568e564ea93ae1ff889675f892d76fdd922c68dba3828bde0c187726a5871a7018c8a0f28a367059dbb1f18ad976dc0d62205daf76b9db1208c8223675db34ee93ca38d93c576bc6be4e85dab2b78b2d769cc126ef5da31d99d9f05e8345766dbbe3885d971d8834171edd9236e8b1a3828bde7019c7a38a5d9336e9031763cbde762cc8a2e75d3b0089d3918ac62a761cdd21c55d3b2c583fd4ecc17e74e890148edd8648e8a664ec5d872968a4e48f5d830379bd975fcd0e3428b9d75ecbe21fc4ee33888e2633f873e3b889052accdb62ac4ee33f18ee20d05d7706f834175ccbea1fa5d6f28f888975ac80624b4d7335c8d19759cad223948fb20088f9758c1a20155d5f2c59bb22259d5b1fd8be22395d57030842d754cece2cb5d4f36e9d4b35d8e21317cc5e2e7586b1f39a4d2fccbf26d458072598b2d5f9d86a601843e5f950073f09005750dd422765d472759d433138ffe2cb5d3f1d782f67345d3b2ab833974dc80626a507b29c90793f5c7ce2ba8fd62755d332c68329419cebe4195d2f2c0832974aca460d95d272a08b41748cace23a5d1f1068d9230d5d1b36e8e09745c7ca0358885361c3063718d85744c0ae0475d0f1e19d0b3748e25738c3063749ce1741ce26388873e33f83462409d033f08ed904bc0be04b4d873828e062b68bde3248ced18bcd8618b8d193e8c8463e889d1419ced63ef906573fcb027395cfb29d9c35327cc9e24988a973dc80624c5cf30a182c173bcbde33a5ceb2268ad9739ca862ce5caf0458a8e3189cad738ce222438ad9737ca866e9cb026e95cdb0a88055) (ReplayFast.packedGroup 6 0x61ec65e0cb58773fe98572939da9286c2620c8466f30a9b4119ac66e2868669602ca8e2a581250b1c2c641857eb01d87ba6c681615f3cc9614f90395edcbfe5ed551f04e951d5edcbb2790976d12fcc8a30a84bd5dbc07257557672178f15547cc8615b85ea54783b95aec0aa5ae572317a9b3e05956bb302857217a9b2610556a73e78e79586c3960c855e7200895223f46932918e223898c2a1a4842d52dd4b652c895253254b7252895e52d55cf3228ce5350ca7a2c28d4227a55cb21a8bd602387f543dcbce2f78db108fc23e0508055439cb160cb50cb5c198b214c99d92d4c55e13547330238bd621a87f11c5cc962f9854233b400b36e9b7e2c686ba002462309989ed002c00a36e8e061889c7a7018d8a28f8a2a7309dbe1cc8e2a6d987be00b87c62e2804a2db803e33b86561ad95b21c585fe0468d1206b888626c89311c5cb8a01284e2152400b36e862271e9c062db8e2a338800a76f8715002cdba3818656338862271e9c06014800a3609c2a4328b5276f8639432c6224389c79188c00a0f383c20f2862243250d72c28b126d446234349e2e7018d8a73085f67a48621434c3ca0f08549432cb524364f1f1529339188c00a0f283ce1c383c20f190ca3c7989a63298ce61f858618890e53c7c02a0f183ce00e8f1e1ae811942fcbe22fa8e0142ed0ba114844611695c942ed0ba115843e57850bb61e95cd410d8c614a971d3ddcf76637973214599d53ddcf765c585125ae4f7714a851e62f4f732c48cd63824f4f56f980a10e97e93c8d33a71d93c53c7cf1e115843e5794f1f64f843a5864ef302181253bbc9323444b532d48eee667852a5b74eef13e84fe5c84b5362698ca14196a52d3ca3e28a898a21e4b1f2c798da13f972d2c7c50613e96b51bcd9aa5bb852a629424309086391b9c6e61bc96e214096a91bcc50e7a246e75cd98e213f99b1199c666141852a62a46675bd84fa5af462363386e662640831439a2d002c00a36e8e2a0f68c8a02083ca76f84de0129c79020c61a1c380824459d92186870e36e8e2a70183da32280823559112705408336e8e2a0f68c8a020800a7019c2a1b78666159871679b8621199cb6e2dc9c79188cb5264486e2643408336e9b7e7018d8a7308e6a1ad9c060028dba38a8c8a1308082199861a70a86221c386f27a8941d1bcc66650786f21b8989e10f9351187c43e11198b1020c0820f6861e36e8e2a322800a1869c063629cc21888b1e7a086b62d34b570d38b592c7ddc62f98b1d187cdba38a8c8a002861a37787921888b567718be62f8861e66f4b577018dba38a8c8a186870e0028d8a3609cc233b8b567a88e6b1ad95b12d6c14206b4b5743490d669a4b4f7a484062c7d9be63d84fa68447170f28ca27a984dd0f6cdba6df408336e9b7e020800a7018dba38a8c8a0f6871618084c24ce843e1ec97e11ccc3a66c443db36e8e2a186800a0208c8a18883da701871618084c263498a214196ad1c5c08200286b618246231c59e85159c03a00f9c150f6c3da12ed9a213f97250f6c52a13e96e5020c00a1868dba38a9c061e487b61ad86ba0f68c8a13084ba4ce87167a1808266198b613e99c9020c08262884ee63444c32f99e8210143db3828e022c286562c783da13098fa14898d1130c5121469a150f6d8b667b852e672408314485165c9400b7018d8a3608dba38a9cc270a8dde1e484e62c68e0a3818c8a3368ce23569e826d486561ad95b200283ca14f9a66020910619983da43384bb10f844662d43db67a98f66849a4210d9de9020dc2a7018d823628dba2c68e0a1ad904273095b238186563368ce23568e2a3229e826d484e637787920f6995e65a994e62480822f28f1e71b43db36e8b1a3818e0a002853e1969c063628d820f29a6670a86b641086561398dde1e483da62198821b89dbe44543db0f68ef23dd873a647845243343db2ec83e60f6807a01c845259c400b70a9c063608d8a36e8b1a38286b64109cc256c8e061958cda3388d5a38a8c8a7a09b521398dde1e4800a12e991a644990e61d8f2264544bb186870e38284e637784ba13098a26688bb210f8eed130c66643d86e2627843e42e90be69944bb186870e66f9ea25d9400b186870e70a9c063608d8a36e8b1a38286b64109cc256c8e061958cda3388d5a38a8c8a7a09b521398a3e28a8dde1e484ba21e856613097b6002861f18898f5002d7b61398dde1cc86ea002861e63b473330297b613997ce1cc8bb210f8efa3fa9a0a20b8c45130c4c22d38b531ba86f26504b4f2d3800a1879889002cbb20024b4f651861f20b9461130d96a653861e62444bb186870e4108c8a1398dde13084ba7a890f6188866665a861e65346236849a42187cbca00244bb2ec800a1cc8ee63308e6a12e86f2650843e2d3979a12fc91e34444bb12f8b5a188861e00584ba344891e2d4866610f8b4e5e64b5365085925dd47332ec83e60f6808210f994512fc4c612f813e344891e5e685865dd400b1ba8732))) (q (q (ReplayFast.packedGroup 6 0x2c69d323389d6581cdb1228a9c0581bc4426325f037bb9f0181ac3ce0f2870d42fd0be6d460672658231818c2726a15e3778d816d3cbc28a1d98f2d3e3cbe22f789e93d5c28a1d98f8e1038f55817cbe233a605b2dd8ce9815d4622549469814c3067b25cbf2c58ad272f9aad813cad20ca604b2e38ce9811c27e69f8339810c27e0a2926d756dd5a23746f718686f580fdafe07d603b17481f57bec89626088e5175c5d67be91b180dc60e0fa861180cc0c206b5fa71f39fa623ec94623e5c3b2bb9c3980bd4b230f936575ddd763e0602b4a3929a255918d809c9162925bf32529bf1808c7525075fa77e99cb9807c7ce72e6007224a00572eca562ba89d1364cd9272e601b1789375805cbe21fa60132c69e61803cdba1e38e25493c17a4935fef3558d3a2e7524f05f924d7f4db5a3194fe72a09fd11fccf167fb87f122accaa22a4a1305f88922bc8b260bd874a36d83422838ed22848fe5802da1e22f972d801c94e23f600328d8e217ffcb020e89e597fecb623445ff72a08806261887d7fcc3ea1b65fef2f8854d7face9a07c5fe70e883217f8c69a1e34a0f2c98a0d7f7cd8e3884a0f224817e2539d020ce8a0e7f6cfe63b45fd72639e357f4c9862ce5fcf2f38c657f2c89203d5fc70ed80a63bf5fc350085ca4dd5fbf3628e317eecad20cb5fb72629a9d7ecda8a7dd9faf0c08ad97eac1162225fa73f08fd97e8c23224782217e7c0e60b05f9b2db8b7e31a5f6b2d89f697e5cb6e2df8c657e4ddf23195f8f2dc8b8231a5f8b02b81ad2fcc09a2fc5f8742f87e97a4db5a7a45f832f79da17dfc87631c5f7b107842203296157ddc1521385e172da9e157dccc961375f1f1dc9f1e2d05c3b2959c397dbc30637487197dacb76339480f20381022215f6702b81197d8cb662e18d5d7d7c7a63895f532958a6e4a85f437d49f413a9cb0e1958ea57d6cd8e38b5f5737384dd7d4cb6a2e18ce52accb262ac5f4f3479d41758c19a7585f4b13287197c3c94e7414ea73a99f0d7d1c1be1e05f432f78d5d773ddce7805f3f2c38ad97cec7721ed49fb2c389f97cdc7726a55f330e783217cbc0d66ac5d9f09f9d9d7cac94a5245f271f28c3a76d5f2344091060155d372219d362205f1f28a9d097c6c806229501302d812107ed01225981f924dc93624f880626c5bdf1e087666f75ae33749ae21c65f171ca92717c4c2625865f0f3c589f97c2c95e47d5f0705e83417c0daae74c46fb12d86f9383ccae3478e0d7bfc01e00881ad6dcca822619b717bec5d61779339740c89205f833a74088fd592c74a09f9a6a69e96497bdca7270d5ef3630929e6655eef09b83217bac3020ca5ee71f089c2292571f56c8bce67956735c789ce59c5eab67399e227397c503dc9ba2ba8fe503cc0f200080f52acc2f62ac5cf72629cf5275caea275423b0a9823a01558ef0f198ed5aec4465ae5e0329b96b13f5ca523f550732f39071415c3ca415518329b9181768cc967aa5d432b79d414a7c4ea4a752a720a92a541bde0241b47830a29da118ac78218a5cf329b9cf16b7cb026b749e72fa89e57b8cc1256c5e9f2be9e9d1a4c0ca1a442c702c82c50f7c14613443b30ec83dd793c53e40b5d472938ade75143870a58385708cb027b64c5f29c8c5d6f3c39a708438f0e39bcd739cafe7395ac70de9ac524ec6366d3481724e89362059e4d0e1c3866fa5edf26f8b0e327cada0528c9d7b6c3a22cf506b2249069460cd66367512b1ef8b0e09c89ed449d12a38f8e36449512b44a8e424605ed727087c22a58d762925ed304589a17b3cd463805ecb2c583297b1c5fe1575ec32c69be36f88329761d13632c90e1723c3061dc9d85188cb0e18858931ef87c67234af729c8af627a560f1ef87c623a55f3122840542ecad638250272a68a492c7d0ba5839026624844e57c46f32c786f17afc0de6ac565f05e965d7aec3d21b9852e1995eb31c18ad97a9cd8e7ac4a7f2c687c62709ea5188ca7e1885eb736e87c6270992f2c698bf0be8ad9044c7be1f081122a4887d583d0ba58398be10e992d7acc29e2924ecf3b3833d7abcb1a7a95eab14f8ced7a9cdc60c18ad97a8cd4640c48a706688a624c5e8b5738ce63238e21317caf627b49e727987f5315cc563175e6f3048c9a2e75c232c09c2178bc8ce3c55deb00780220705dab32890396cfc4d213580226cf5c7b0f383ca1c746273468b9d0edc3b61894e5f39783e171dc0b60465c6f2dd84d96dfde3e3105b670f284de2e280556cfcb661015b2708181b96c6c67e6c0cc1e1085a6b0bd9c89690cbda126808a1015a1303b99ef39d8ef5679cb7633b59cb1958e05547c4f254759bf3078429667cc2a1085987030841d65ac0b6109595f02d841d64fc0b6646cc1e1095917072815d03ac1ca02880e9644db3662658fb397989963dd8ce3bd58f3194832d63bc42600f8b9d633ce8a05758cb0299889629cbfe311589b02a85a66224cbb31f8dee32e588b3038415621ccd22e7587f0519a89) (ReplayFast.packedGroup 6 0x6f793c623987ca3378d1e37a9d7e1bd9b4d6a6d8764eb8aa26bd9a9a25694e56a6c1be3fe9cce6a694fd6bdc27e6bd58774eb8aa261d9c7a06f8ffa7338ae65435c7b599940d6bdc2f66bd833961dc96a53053af1f78aa251e48db72d90311f7caa21f7839223686ca48448db0c188da3719c7a1f78b162a88a7e3dc8e0a3329c163888cfe4eb9e7a1b294e5412c95a82d9875236c7de0e4a0c2485a0c22a887de0e5a0be35d8a962c583063749dba832889671389be271a0c653e960a51391765048ade75f878243d81be3fe904a61594c625088d9832e0c22a887de0e5a0be35d8dd28318cfe4eb94e9831cdd275260c338fa0c21f783920e591ed830ce3e2b98aa21f7839682f8d762a58b160c18dd276e960a75294264fa911e33f87824eb81be5248ffa2258d0a343904a6fe948643d897a23660bf5438e3e52a53af389873e05f895a2408a0a2809d062ab93ad82ec47a18460b72569b4549ec306439500706389013f8c5265aa47df0cd8b2a40187920eb8b162a89e6249e82461f78e3e82da0ba3f892ba48e92b53f8c75209f8a660ae8fe23ad8d1e06f9bd60d194ea063941182ed60a512923a51360b753e923a53d47df2c59e6209b927a1f78d9e757609350e818e4f55b9f063a091401caa282d839e2c59e620918dd252a8d767529d0a1cf87de4a090064fa47df2c59e6209b83063749c7a49e9dba6ec88963429d5e34387de6fe5007299827e524818e6e7834523fd00623f60b70c18b162ca83360eb8dd21dc9b5e7cd871a28d8d8a3288ada2258d11775ddd6615608b822948582cc98208a54ff2b98ade53f60af0399bd982ac03e01287c206b89316d1cfb606f817e0d183422859b45829c27e0d144b312c8cfe16b60a3091a011825c26e0cb4e0f72e8e0e2305f1b2629f19824c7560d1541b1d89419823cce215660833359d7d76ec9c276e41f317781f17c8df225215f4723a864a22589ad7c8c96a47b5e5f09f9e5d7c1cade2745e831779399799c95a50e5d972b38abe23947db225897a1f65cbf0919d41712cb1671253b36a88c65241c17e4ec8a16241580772f832d599c2f67654d9f225897a75a4aa32988e423678aa22c6966647b8dba60183066f5960a3828bde5099e665238ae22598b2e3fe81be1e093e9799d60a509828a36e911e4488cca7058e2233f9e665249e7b2258d0e6fe58072a88e425998dba36791ee298945a0bd98065238ae22598b2e3fe81be8238d8e389873e7c193e9601cd9e390966647b8aa279e9492256980579ed45a47b82f636e911e4488b1a3828f725e28cca4e89c163888e2633f873e4fa817a1f484b6579580736e911e4488b1a298817e2408d823629a6e382578b2258b1a3388e0a38088e625e9805599caa2451c7aa002404f76f8dba2c68e0a338902e332833606e9d922f7817e2408a360138ada1f188c6705978a5e8966614190d9013cdba2c68e0a3329d922f7804e1599e82002873e70a82ea0c09f220a28ece69d914a4519c15775df463fe5bdf1d8a095601cad62b3a0820cb55e70d085b209d8ed9240ce223898cfe1cf9e7a0d08aa62ab8b2e40189012a8cd9e3908e3652b92160e592ba09f8aa251f9b5e1dc960a3589dd6513861a6f794112a8ce3639094ae0e592ba3679216298a0a206f8ffa2a894da2b898052a8ce3639094ae0e592ba36792160bd8aa253aa0a23b58ebe09f8a62579a09270094c5828da6a1d89411824c8960bd897a1f694fa8249411579ce36367921639094ae0e592ba0bd8aa253a827e25a94c66a881760ce8ed63af9e021ad93852a8c27e38d8a62256817e0ce8eda06f8fc23fe98562cb94fa2a88ae257994da6a694c56fecb9e2239bf9799c95a05f9e6679e8ffa0cea09f2a98b2d799c17e06f8fb60d19e664ec609b363877a38b47db2c587da237609717184b616c5a9b09c9a9979eceda06f8fc23fe9e79824c7623b348db1f788d9765c17a7654d9f3908e360e78d9e52b54572c3927b09c9e61367d4560e783923908d9e4a0948e36e927a406949949ec27e2b7927a6f5a0123479f27091900d49ecade3908dba5098a62823945a3b482f61d78c4e3b389428244d9f69d8dba2b894560e78392390949a4a0827e40c8d1e40382468048e425098d664a0827e5268a62823945a3b48ed60bd875e3138ff23af927a3b39cba36782c252189427c954570e78e4238d945652b47cb2c587c9515cdba40683920e794563638dba389873e5828e42298949a4a0945a4fa948e2b79a6a1dd8ed22508c4e824cb1a40c8d1e1f2c9d227687ca0919fbb7ee88dd515c39e3908e3652b960a363839e0e48e4236e8e2240c8d3a355a0924a0527b2b88a622578b2e3fe8ffe06f8c4e807927a69a9455824cae2448911e51693ea75f9f2a1dd5643590990210e996d823d42674f9459822c95252460872f89b5169cdb5a7f39a7237f608323a89e702589e540fca2624c4fef3fb8f0d3fdcff640f5d5f2609d5d81fc0e6592607b0a287520d16077)) (q (ReplayFast.packedGroup 6 0x2c681aa4bd9f124998b3e5118852478839e440910650f8ade619942e03f94327c09eee7649dbe36e8e0a00d8bde34e941e4f58776250894a50e81a275f881503fcb1a21491e20e791024418fa27b289965078ad20c080fe81d88de180939a6c593d613484b65f5981e14a9685619d43e2c68b3e5118852478839e207986650c9eca0c88ad27bb82467569d922509f4d619cb3e5118852478839e1f3895e8409d452cfc852478839e6de8b022cf944a50ba01e5139e1a81794327e1943e1ad87ce4d48c7230f9865807c852478839e2c08b3e50b9b7a51281aa4bd9f1e0da941e50f9e1a6b789ba2bb8d2250c943a80788922ac8fd1214c852799c6be512485306a92f67c49266214873e1dc941e69a8ed63af827e78086b64d45cdb0918321697c3a61ed4853214800a51348537c4926607186be512a0b62c083a62d18b427498a2228a8a2e50b86b60389352214812a0e3cc3e56f436b0e9907906ac37e1df9a5e0da838e5119f124999f2250f86b62b793527bb827a44091060679cda47881aa7999ebd848ca8e7255acf3909425275cad22b089961f888dd210c7ce25789d63f68fde3ea8bb66b38841847ca8e2225bdf2c5a04e23a471b2c69bdd0c3c30e37487861c660f33038c86163a0f1846c4a231b611766b994e16297a5844e112623844a59061130f484565904e673998415567c06a5675fbf108999e7ef610f2f38ce5816c95e6154aab3b68fc23b58b26200818e2aa890916dc5ce16d52ef52a8e3652b52e36c18c9656884dd4b7d40e17492111d1d17e176ce3a45b45d717593a24d785da47b47437d887424bb87464b747431d0874e4b8602320d97e90a6c29a41d5f631d2a0214f7cb6281653d37d89ced4b9d3de4b9875e4f4610b3519b95841c0e259261030919a8583fd60a3299e8638850df3059df221387f629e8c7135fcc6e31a8d7e437529f83f999a4a7998183fd8b263884f66275a7f0378a5a69f9a6918ec02618e5e9336e9e9183ecad60ca60f757495fe13f95997d2c05605b9f4925ec7ce25e5b272e78c6a2238d3218d8d710b9c3566c942cf0b982ce29240870b6808612782027d95e532ef85325db4d0715d8d05287c80229b8a1e2ed81090d8cdba2c682fa0e09b122888a2a28b8e2232783610d9c37a6b19f0108ec30e0d9836a09b823a0ca81467945e7f3598f55783c8027835d2b0df9d2a79f46fb36d872a1be5ceb73a8b9d6c3cb026c35e332c08a866c3c3822d058fb0e09b1162fc9c629250bb2c690b960ecce27b357f736e8b1a5778e2a28d8d8e62f878d5d8ca8635d8db1502cd7638b53f33079b414fbcbd61fd512722c88321ee4cc72a28b490f9c07a0f948532148c7132ecd1608d8cc51a2ca2e1a28429320cb7631b48ef38f93b90a7c29e2a48d910f9cbbe0f944c704e8c82131442b23b842a0328a490f9c52e32e9b0e0f9511b449911a4598e3a45853e74fc93ee5018e3a4f953ef38f8e364fb53f3505940a39093f15d6d8fa0f857535d4983a78c97615d4d75216085a65fd57535d685765d459ef00c8022048569f60c84365fe46e700c802204646671b9866614d850a5a7486f36b886e31c4f4b01a99ee03b413f04f8f4a0648e963c960f3105800e0ee60ef0639c030a28345042ca6a70040ff08c822e0ca832204280fe08f60eb2b8896673360e71df80097fac37a0d843730be83710cec17e0ce9fe9838c392286425308d8251837e0da74d89b1202c80a22160db2a38a8626c48a3228893d835d1da17893e9834e0ca4dd60cf7da95b1832d38238d9385830ce364cc59ef67b83b182fc14613860b738d9445827c7860c39d0a6a58a4676a83715a9d6a61ee434b0bd828a1d78349817c3a241e5f77028805e07280ed3e4cbae0ed87ba3e48f013f8c2de046451b1468fe17c8c37e0be8b0e09c832516dc40e16d5f0730a85fe1809dae5afc03210956a304d8165432c0aa15c84150dac2fa0da451b14690ca14485165cd50cb146971a14a90c9146c52e14c851a5c14fe35af8fe25a885364324fe31488fe15afd8c25af851e6384ca732984d579ecb1a3718e0971ec2fa0de9d316f7dcb63825af72599d521e05a9b3598f2d38ccd8e38c58775828d8e1388ca638854ff3748e2132ac6fe6a24b5b7c894a1282ccaa13649073168c526ef47db0d18342282a09d0cecfb606f8905013c1c62ca83360ac83ae013833a1ea9cc100ec03a01181ad0cec2b21f6404f0ac804e0ce8dba2ca833607183ae2c5800a3dc8e0a33288962d68e223438e062a88d3a45a916e2e74b5b28a8a4628d8a3e1598e1e3858b5a24f404f2a894e625682b20ce8b2a0cd81c60eb8a6601350732a3907153cca4e53c53af2939f053e8c39e81449d729489d53d9ccaa7dd482329a8821361cb1a361497b2948fa11f6c33a0cd8b2a07186be0eb46f781788dd0ceca6609f83360718b162a893ae0bd98766a688961f69aa2367897a53f817633f833a82a8ed23b68f663138276543916a53d940e36d8762) (ReplayFast.packedGroup 6 0x6f890b74528d2245f50a738d917d3ebd0b21d19bc6291877e79d8e2d350cb027494c5f2a49ea52bdd16e390915d1d1d12203d86de1f18b8a2df8d125fd874527ec27227e4ab3317865e2bd4a0f29c9129199c2f609f9d0103dc6be03d9121188cffa2cb42af06a9eba199427b2518279044c27e28340f703d8112428429735d82ad044dbce044427b2bc89ba1f38a522ac8fae3f488c237989d1044d15e0a58d4238f86de04490b62a5879227087c235d9ea680341130a58d4238f874a0bd81121888ece09e9ed5044d13e250895225691320449095188c7c22708a967a98d761e486de1efa00e188914d350c0f6428429738f80f67ad90a60a59ed503dcd4238f80f67ad917d350c0f678c915d284c7be4528d4245f40f742c9a7238f913e4579b9a3b58ebe3b482f636d8b222a19ba66a9889203d8a116a9d09669791366a49131284ca1227c92052cbc94a2cb5a736e8917d697c27e04258fb2c0830676e56b35829d0e0ab56970e993a556fcac6292503b3259039512cafe2ce542f0d59f894ffccf23228cea2d88be26ec8d114f3d44a5a553c71958db14f0c9524ff53bf574844262053b736e9a7118bcd3a18b53ab0de9ec94e9cb027c753a31f39b85419c1a67fa42b729a82b5255c17e255880209f9066042539f2a09b694e5ca2a38843ab26383a94e4cc8a7fe90594b5c3824f552430d581b93d1cdbe3d19e15471c37a1e351bf2b89af520fc83e3ef42af00f80520ab9ee5436c76683b48ef26588e50e6cd765029da638941ab0e686be4e886ca46f88ee4e48a86436933a73f9ba66c3894249081aa4b591c6037817a50b87814d4d91e5e3858a660524b66793527de48ef492839a1af88ee4e852db309892a34452d30bd89fd492dba20e6524719f999d48fc0961fb51bf1a883993f5c2865ac4f233cb9e121e0439b3c898fa3c8839a76c469f108999e36295dd0e6dd922c6a0e64e4839a70682ea4f1869e436933a03f9e7e4b54f231a790da3c887926f386d93c8c39a436933a4e89bce2c09b6a7498b4621b8f223f59e1a04a924246f95bd3f5d07a4ed8b0274993a63c88b466f3933a49093aa0398fd5438c65a0c84fd72509cda3f5439b438839a0e993a10e6d0e21a790da1e4839a1b650e3438923e492914663e523f6a993a20e5924638d923d492d24a4f383964e851c32599d81438d3c643890da1a782b21b687aa0028e362a8837e4b650e30ac90da1a786da1ec87aa4ce9a5e0e7837e4ef939647092d229b828635996b24e48eb63d68f2d1a7c6964f193a239090e2436933a1a793ca4ee93c2490939e19f878a6e59e9218192d61958b1e03596496b2dd761e853cb2c69b2e6f550e343886964e853c371090e34f28e3a4f150db1b190da4f186b64e88e3a4f250db4f08afe6b39c0636e8d8a38a8e0a32290da4389fee40c53c34ee9ace4f09cc21ad9aca4e853c31b19bf64ef93c238e9afd6fdc6c66fd93ce6bf5bf738f9aff1ad93a123bc8ee4f25acf1ad86c66b3869a4e893c638e9afe1e393ca2c09b966cbc65a7984a1f2c88a1d6bfce3a0e093d64f25acf1b198fb63e93a16b2ce424f1500b1e8900a6155aa738f8e3a4ef53cf4f08e424f34b2f2b88b2d63ed3c639093b9619d3ea5008e4238f940e753941150cccae50c4e5f39784150b4c0b20b481193e5c47a6fd4cb73e58cb550cd4325a39686142969960acc0a39955f302295f1609c08e75e57d728f8db147cc8b607991f1599d6665f5852a607566714184fe5f7544f1948321512d826141984950cd43260a8506613543314d850e607541f1398cf101fc9ce01f8cb94ebca822619aa675a539b1d28ede74f53532b19d494bdcc4e4eb462f36f862d499cd7674251e335d9d0d331cb0a2b643ab0ea8cc5441ddf231b510359989667544853149962d03fc85235d944a03f942606a9bce61941ab2148a2a06a944e44092f663e9431440c0fe50992664d491e22148d8236281aa5138dba28d8b1a440910640c8e0a7fb9a66511939a7a0941e7d8872269fc7a26b29b99511cb1a0c19b2e79e53532148a2a06a944e4d494460e89b11619ce42511543f0de9e4550ec2466f04853214943351193534d4944a06a9ba2513535303f9acd214c8526f39265214c1aa51388524d492f64f5cb1a0c2535321481aa51380fe0cda072707878d214c1aa5138852351944a34e8d5603f910244183824bd827e36e9c061cf8e2275f878e82483463b58ebe8289e5d214c1aa6e5944d06ac0fe50981aa38e94491ddc27239f41ab4d481aa21491e106ac77650780fe5098e3e38e81aa511944a0e0839a73f8d764bd92662509d0a4f5827e037873e05e834650bdafe80e477703f942606a942e1d287764bd542f06a80fe509942e1ddc3821dd542f21491e203f94264bd8e3e38e94465129bce27c926650f8b3e4d4c6c64d44b3f09f9a7d214c1aa03f94260e8877738f944506ac0fe5098e3e38e94466dd944903fc0fe5138b3e5118e3679940ff21491e20e7a062)))) (q (q (q (ReplayFast.packedGroup 6 0x1984560f58efa3fa8ef639d8e8a2ec80f2558828255984e612f9572154957e05980ee02880a654c955a11c866d059c81e549879a22b816604d95320839dc11e6c81e5b689b1154d51601980f25588bb211583d63bd8e763be8fea12f95722ff95ed12fc83a03b80a2029953255684726d08bfa31140f3545806655984e611383d63b98efa3ba9b363fa8f3612f957207b80f255f890a17a955a15f956a43e95762ec883a62940f354584be55c81ee019844e0f58eea3cd8efa3fa8ef63f38e7655984e654489b6154957620e80f23128e4217c455354584be55c81ee019844e0f58ef639d89be30485526b383c600a955a02980ee20788324fb956d154c5ba25d44bf545806611383d63ba8f3616e95660f484be3ef95761e68c1225c95320758c0655683c66b38551301d566139857217a497312f879a20782822478e5626b479b54585ba12f8fbe1e644bf545806611383d63bd8e7616e95660f4955654c952615481e203b80a655697b612f879b55d95161e6957d0a0d5166b8828225c95763ef8c055edd56613983d2549855212f97b655f4fbf55983d26cb8551395c20a54f4c076b89516019956211383d63bd8e763a29566139952607880ee300c00e0574973558806611383d63bd8e763b99b3625c955654c8c0255f890a55684824fc4c0311380660f58ef639d955654c8c0255680a66a980ed300c48219b497320795626a989711e6c06611383d63ba8f363b99b3655984e6242879a55690fa55a4973558897255f8c1225d9b8a1b19fcd25dd5660f4855125cc06611383d63ba8f363b99b3655984e6242955a1208c1e17a85826d09531242c57681b42832ad8a222ce40f307b844e0198bb220e95563118c4a25c80ee03c89762ff8c063008a6e22482823958fbe2425ae35459b1e6b88432128847255d955a30280660f58efa3fa8bb22ad8a2257b8b396cbc9be207883655b88ce80555ef2b189c626f8ab63118c4257b881e20d8d96560956e2fa9d7235788ce3825b1f2ad8a221ec8b416b8dae218443d755984e60f55b1b3049acd6b8cab62889ae16bdc20654f55676bd95653e4c8363e45aff2b18a367d75af706a852a5495ae32d0821e2ce5ad71ec953d6b3c9c62708bce7625aa70789525698d56255985120f4999715281a9632cc8a34456db087953d55ecac6800555702881d603b496f25b9556142954925bc52e13e95791c4c7ba1c4896d52cc8f62d5d89a3c28e96064491b13b97351b0c6c224696da1429705246c53614399811b0d71a6658506676468725a94b10b9c35608182e61eb98ca70c89121a1878e37494fe28d891a2d58ada2cc86c1623c402156491b0d587ae24682061b0c3ae1b08611246c3561eb868608198ca70c878e53f8a360b98b320c1988d1aac9be7cf468708183566329c327f787ae081868618441af00f804a06b46870b998ca24686860d5820663287ae2cd86aa0eb55bf2949c251a1c6821a195bd67dc14680c596f2c59d59640ca3e387892d63ece3a53058cb08183561eb98ca0eb86c234958cb0b987ae08183562c086122ce8a226b589263868ada0c19fe147cc83247c548b52287ce527588f02f80c66b5988d62ec4a218458932c09e61623ce162448b3960bdfde1e358132be8afe57343bb321858e6329b1e0ee470b1c29eb159cd6725c357f775f9d4d44ac97e1ef87c644a57f344890f217490951a2ca461a2413f166813d4b9c7424b94f9301a8f9103ac05e03a542f29b9de52f0c14650b407f2f0807d470cae2470577b363a0fd449cbba44940470128045393c54239357533229ba9567c39e7bb5167035959d43ec4826c648ab1f190f9054c15222a4a0b0548a09453d89203d4e0f2ba8e0d450cca27ec513f29b89fd443c37a08b510b0c59ae1011c04674e50fb82a80f53a9c2723a94e130de8321146c51a15781a91e6c79a384407b2ec807a79083d543ad0ea43e98ba111990143ec43e10d99f543ad96e64a84526234cb725292011f5cbba32d87d5433d0ce604856e5fc50cf15d856260b50c303f840e4e150a76988a466ed47471db81a678e434306387560d04297433916503dc29603d914e42940f7457874603d50ab28a95dd03dc0f64454a5f0df9bed27bc9ea19789ed0a5ca5e03d829645090a90a5d10e1d1829645b910e03d9b7a442429703d9116582910e03d82961d190f90a5c29603d914243a429700f8b7e10b804a29781c21d4879245b910e2a180f644f818e450878e5de840e43086d60a551431d1910f450915d297d14245b80f62979e324434a5f478916d188ca5e23e8fb6188514345b9142453c0f629f9115450d1424488e3e45f514303d9b62445512b2be88dd1d1cdd263e40f703d874645b50cf34891413ebe0fa38847474338746429915d1d1d0ce3eb83361d18b8a0128b7e00f915e2a89c2a0028d1207090f210b87a65d450cf1d183a62c09d2644a86b644c8c3e433512b1d180f628383a62c09d267e5912a438987144acb020e98d1e) (ReplayFast.packedGroup 6 0x7f8bc1449c06a449404700c80456fec20e70c50df2d890dd08ee06a08e48432938841199c94e1994f473d18e01511c0d68444ddb37694450c5c3162279bf96fdce3a485581317e81a91d1c7c21f18745441c68244144cb35d8a8643d9811100c55e155840213284ce1895bef7589fb56f8ca7a36c5bc738f921506dc0c624a81b56eec88e73a5bb7257a0ad6ebd4d238f94d96e1c7926cbd5ee53b5b1f03f940210393756c4c93203d5aff6cc8ce9402c95e4025af714c968d6b8da2a636843e6525ad722889a56b3cb126eb5aa725a94c5621ccde6215a6334e8939679c97e72a59bb1368022101599b38a9963373a0bd633d5de3339c153d3d78e6ee99813c9cf265e34cfb3d397f9153c54e33e4b872de8b85631dbbe75258c375f81b962ed60a03f58ab6d68ac677c58978159471618ca8e36c4b872e18d11608d8224ca585f2669a8d3b8c8920638ee22859d05246c3422468ed1616ce3e4ae582338f93315ffce3e51f4dff2bf9d4e36e8d465d88dfe1b19b8d5f8d9ca12b57d710399612e0cb822e38d115edcd765c3d0f67a256ff24d89a95bdcaba5b6cace38156c73299d495a4cabe2b388dd16ccf2a16c474724f80f50e2c38a1d15617827830d57bd4fa38f9499575cb020e08b45418c0ca41855bf054870927bcf1627b4f1f77e8f1d410d5be4108512145973d410d04267855bf63a98c614796c556dd98665782210a0c5724058281560c0a63029e25399cbaa3668e6555fd9b61609781055caba2b0815555dd59e1015573673970e141998955bd5fe66d956b242990d3cfd59a5ce890a5b34e973a58f3d13ad7de60784ea60c529f1f087c624b80f533ec1aa4a78cfa55a84ee14898a955ad8c2142989533ed29e666852e7bc44f713d81a918cc63233e55677d58e094ceca265f5505f136814e74c4dbf2ba95bd34dd02e3298e092c8cb0a36f8d36381491b2c89fc91b0d05e1b0973e13c99b91b0c51e13b96fd13dc6c213d933a13c89194cec4f666c851e5bd44f7148852613d96e1430c5726434cc726f8cc5415c7ce2579d452fbd41a4ce470f2fb87721ed85f61c34bef06a9dbe1dc8bee617905639387726089692141983d415c7725f8969214a983d2fbc772559470f6d78d8a5829f361dc8dd27ef97fe2fb98221c381aa50c985e322905613097e1415c4fe5a4470f5828772430983e1c38dea19198612fbdb5e28f960a7cd87725ff9dbe6d88ca26ae8bee41590c214f983e37b985d415c60a76b9f1a2298c72263821a3d395552fbc53a4ab8e4e182985a61790566b98bee61855675a4853660f50c317d800a43094113d3cf4e10f844a56d50ab42a9b114e5d3967de536b46f9369558d61665a555b09c8321506c6be1e985f650695574dd800a832541b17d87a61ae92321a580fe0a186be41e937200293866ba8aee736900d2c1cace386893d18dc63634649eb2c18a7a27a530338d93554bcc5e248452e71368a0a13583162b6475b76f84d51d0c7424b992f21d687664c052f350692f1552dfee54fdc8640c47bb2ee80761ee41b705181b554ccbb211595d5549cb62679551752f87ce53b55130179fc532acfce50046270f28caa18952a74a99401435ca7a2924b5f3048e1e3868bd6544835e2d79efe0508ada39b90d657355132f5884e2928c6629e87f68059efe0d68e6d2d7c0be2d752af2f6848e31a52a74fa8e425034fe32c488dd21fca8e21f4fcf4fa8e3e504482b4a9882a2938a5a4ab4e8f58d8de658b4d4b3a395e92f4ca7a2f48d4a36c4953254a0ad2f4cbd62f489e9009c0260484e6702a8c0a15c8e653a3ce8e6534fbf2af8b413e5c58a16699553c9d91e16999dd3bec54a3bdddfa06a46f71bd8cf13bad60611299d53a3c4566204e8b0b7812932fc1ce16085e9312cc7e22f8cbd270c3ca27189c23124e570f289c62708c962f98b9d312cc9671c4c0711182812fec4664914bc726f8a32288a086805808e22249b727189c2763497710081a925cd8ce3c9479b02284923f845533e78e8e05c40eb03a80f255244bf0fa81a90f5c1fe7d943d32b28ab661e40f319480f103ad53e03a9a621278212059428330290c9059c7b218440f32b28ab60cb40eb0599572545828254c81da028806603c881e03a9a120f540eb03a95162b18a360f440f3559816655c95160a0953207680a203a84e62b18a3603c956e20c8f4a0f4c43a55690fa38940f303a80f255884a231c8da65608bc60a0953254580662f58f96846955a304843a5d6957d0a0c0f25589af603a80f255898ba03c9afe558416703c95626b580ea03c9562128861203c96da55840eb03c9562545806655d8bb211583d63bd8efa39d8fea059828220e80e255c952603a953257b8bfa30283d2556428355d951601984560f58efa3fa8bb212f95720a098a655f44bf059951607995250f4c4726d0428355d951601984560f58ef639d828254c9f76549428355d8166071828255983d228c8a222479e2226b88862338559059d516)) (q (ReplayFast.packedGroup 6 0x6f38b023fb8c72708939e2a08b3a7df96065c19e7e05c993a30580de4a443f300499da146970605c94d65348e360f694d905cc8be22e99ce78999d105acda619499e25f1970637987d501fcc0e1054013146807e004400705a800605c407f212807d06cc1b232e9b5501fdef201f83f2174c3a278643f33fd807e4539a922c5849213d99e61c68c1607581460fc924206e83fb0be9ec90fcc3c26a58e2a29083f27d5407f0f6807e0fe83da174807e119849213d911a23c8b160f08c360fd83ea194865679887760f79b0623a9dda1fd48f31258c726a48656380807d1c6cb16380871a38289e6748480f3909c1d155cbda2c5960e0f09d4a2418b162b39cb623a809209c87f5004c51a00485562c0880e6e983a228a8fad203c5566f384920229eb27d9811a02d8d027a94557124880e3418555203c492203884b194832272d87aa38a480f79f9ef26564013146880e0048d061559bce7379029155de7e7bc807f64e92ee17292a5004c80e01f84f6146801215587bb0e9944d155c01279f86be4dfa09a0759986584a0d1004de7e00491ee46c86564bc40133fd884a2a19b0e075814667d80124eb81b203187ba22140133c5801223c8555212cc6a21280113fdcff66f3902b1b6865272d9fdd3fdc3da6564ea701780ed385d73a15d96cd203c6b62038e16752940a2af8ad6374832a0de86ae1e34e170f6880e13d8e166e983a22c08a2a0889e5a6588e21385c51a4bb83ea06a85c24a94c372898a2a30d9d99330c9f22fc4c6b2a39ee674d8d76312c7fa36c480f1b1880d212dd4a2b38dd2373a0be24d480f14683fa13d8c4a14683c201f85d24eb815203d8b022a08b3a6c38d426f3880e2fc884a26f8c6a72d832e3888e2a0c19c8131ac31a2b68dce6ef9e4a7059d1e385906230d480f2c08a820f0880e0fd86520ff4c4b01f851a00488f23c59e7e31240133c59af22699a2a687972e68b801220d9ed5312c4661558c1747b9bf648445d30f6937e4bb85d24a9407f146807e7bc849a2f68c6a6d685531949cb501fc51a1548d063fb85521469ef22f68c7231a9c223078c163129e926d68cc272d807e09c8bf1341c39e51349ef29e8b0e27b4d03799995615c97ad312d5de4bb455314685521eecea62fc45531468fee1948c4a207902a1ee8d021af851a2f68c6a46c8c1e1544d0307581e24fc973a5cd8d025b34c4b40a86be3fb8c71214c3a60c8455311096ce654994615488be039961a46147d722f807627387d5155c556566962e58c885258895ea31f8bba3418ff6312502b40a851a7bcc6527b9dcb6752502b3fb851a2f68c7231a8c1e40a9ee61958e0201f99397b9cbf22169abd40ade9265647bb566962e58c885258887ba31f88be2ee90293fbc4961464557078973a5cd8fee5b341d7075959a07395a513dc55613d5ed70788551214c85256641d707581e25985ebb07897357acdbce4e781297a9e0d64d05e83503940238d94110a6c12204a8a960a6595b834937e17892ed64ed3864d78e3a4e0538b4e294114bbd2ee52857bb3c19889584ce8e58a844657a4e8f11684426534cbb02f81b101fccba5888656194863e3a3963656b807e5844cbb1109952651806a2ee8656194863e65697ba64e89ce3798cb979fc656380538b61994021b38e36503537f485920a38d92113ccc3560eb4cc34df937a38f9389179d5fe58c95ea15885e63ce8f323c18cc283c52f317892166f18e3a48297624bc5e7747b85ce8355c27709935d10acc1e36b84294dfce3a390937d55fd57e15b856a5eb53bf4ef844e10d95e9622c5766225e6715d85825dd5e472ff8c0e6535e435d69951223c3ca2239f553fbcc7e3fb4d0331f8c0e24285763405e3707585e976ccc8a14f902e37492e56fedbfa76c8c227434bef12886121ec8bed64fc0a207681913bcc4a664f42db0b68ef1755d87e5829d5563dd01a2fc406701998f63755e272168f15785de161a1c9661a14cb732d91fd3fbc90a3fb8d05408df764088c4557ccbe615195f15fac13607497e9154c07614988be15487b9785df0a47f57eb20b88b62eb97e92e9cba622fa021368c65e7b0442b3688429645c1366455e131e485ca83550832f590820cb43d702283d5770cc4e36f5db32479ab9769dfc25285d8f482a01a528551754594d1185c4e61855d8b2bf9d1975ecc963d99d7756884e175adeea1385d632a597b55c3cd76836970d4eec2f67f64cb35418cb24ee543350c984d754c5165f75af76139af65f74cb332c94d1751c9822259e367135d3b52187ce5235d03639973a13f99b572ac5ce4dd4cfb33e9419614d852163981d6ffcb122609caa8209bfd73ad606072978d321cc860298c0e16384171058d033fb8d01736cad63885c1f38e950520fc02270744137e9883e23e428f104828e19d5c7331c99d5709c5d24d05c1f2279d59440cae244055334b794a9341cc0e34148174a7881528ec20e788468b28e8689375c06654c47bb22f87b918dcdd618d4bc3) (ReplayFast.packedGroup 5 0x676816a418884905ad9da146841613d84966759ae6678864e723816927bc43a58142e373a97050b2c2e20b28a49172cca26ae9f1a138457b00c8022049445305495be75d43330f6833110dc45210d8446637445362084526534333004833213d8ca240a8519100d8224c343330cc84021b19b7a737857a7849e7515edc2646c44030cc801244686be13d851a1b19da63f38d761f589e617285be52381aa15e89ee195840244394924c3894a06397a1100c22e0e4928208a80d62b88d76343943e4c3827e6ac895e5219cf62b38f661008e2527bd87e374987e19b960a0c194267b7840e2fc995265288b2651457b1728ca215e8d122688c122a393c515ed48e262891e27b8f16521949a1f3979e15e85723fb9246651511b0cc86c61af9d8e3f389e617383e9178d4c638f94bd15ad9aa15899490fad20a6f191ed0ccc01214684f60cc83ea2c0856a17883a26e99ade0ca8a2228a81522b585573fd8e250fae0d20fc911a341937d0ccc01214683c213d85562c086b60fa83a26e99ade0c8832a7968a2628b80f673180920cc9aae61f80d1155c01213d851a15583f20e7849208887b6450c77261f4557146937e1559e81305cb6279c45e364e8c1617885ce4fa511b1739e810facc1654c90c20fa87d1430d3ea38e9411418cbda414502b194900b011927a1384ff71c291413fbda0a68588be5c94faf688979e5ae994531fc95e6874c6b00c84d923cd77a23848eb06e9d0e61f471b61284465fe456b2c09b6a0e98a22796832a2b5914107bc1ee5e085625dd455717184bd07bc56a430417307b81e25cb416b0fa9e8501fd8825da98de39998e9004c172146801205a807e2a18d7615593c501fc3da6a499da01f871a71c407f6769a9201f884b1c699d501fc43267699de31f8bda126846e31996066478d8a6d680a653f807e13d85a623c417305a851a2128171216c85a1fd484b2c59d4a35d8ace155865636c8a8e29e8eb223a4173146884a105416b146801205c8c6a73f99da6778c7e05a86565d8416b05a9e266734c6b6769ece31a4cbb0229c7531ac6be752940a1cf87d631a865635d99e236c8de62a38a7a536950652b94c640294f931acad62b38abe0f08bda2419bbe3c58c1a6738c6a24b893e26c820a0ca4c6b26899d252d88b253449e74d7937638f938523cd9625e347d7448917e38f915d05cc012146817267599da0f6871b6b9865667844170f683f34bb880e5408e3e543417300499da14683f2))) (ReplayFast.packedGroup 2 0x22ce00a22e88b25ca416b05a9956643859a5dd416b05a8f960ccc58e5eb416b66d85a65e0401300486be05a4013004833205a851a67683da5c184f6328902a3d98fcd3fbc7d675f4fcf6eb948d3d9c8be33099cd212c9e632a840e03f416b0cc80120f6851a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(2,66421438),(4,31734194236),(6,7154040715702963204),(9,7048439057683078),(14,21918982287),(17,53815435),(19,7223873141223953),(25,1893062500639052809),(30,1895105603167078933),(31,1154400240302899568332836),(32,4258721903255246349),(33,23795670665),(58,55399466),(60,108197),(61,105667),(63,93238),(66,19251257945105),(68,1126911498020117295633),(74,13766483845257),(75,8670227179314823),(79,2002345645007969798),(84,27702433451),(85,29706755211),(89,23800660624),(90,8385585185585199),(91,6838640511356036),(92,14301717078537),(103,3501489495608205956),(106,88108),(107,26213949583),(108,2272848034039918042762),(109,16450709168271),(110,27690344591),(111,211743),(117,9776435061265),(123,5992769762910767),(124,4902735617156455436),(126,6362500855786379272),(142,6838850026552981),(143,3500503850672786564),(144,16655125669525),(148,18973426985476),(149,18995169469444),(151,7507624615810182),(154,66431641),(157,217903),(158,1154455513346898949663),(160,1893767015942594575),(163,10915272581733895),(165,4547524318470662752),(166,2301058581694792143492),(167,15902437633689),(168,1922197484753781599876),(170,50687647),(171,31720559780),(173,9856644067895313),(177,12528190827145),(178,8669813241361033),(179,16933228987033),(180,11565176787588),(182,13766483055238),(184,6202225922695185),(185,25682068111),(194,57753759),(195,49108127),(196,17349448419500),(197,1107159247597509179950219),(200,82068),(204,4292427155581455886),(206,1984404021099373068),(207,19662099985430),(208,10068167992557082),(209,19662099983374),(210,19661703626254),(216,34016172191),(217,17412108402321),(218,59091649),(219,17074032593096),(220,25543126158),(225,25953123993),(226,14250884808337),(227,4184979315842372104),(230,8776950940794018),(234,30253331089),(236,20075359784997),(237,20217631100425),(238,2001149307240846345),(244,64333477),(245,5922334873558665),(246,129772),(247,25009673871),(248,20079519484420),(249,7642507659797),(250,17347423313936),(252,33887994048),(254,53821599),(255,7753915220167812),(256,17347423321118),(257,15691170269828),(260,293080321850639226738347076),(261,33347977408),(263,24471752326),(264,30917873831),(265,30914203270),(266,8776948521717927),(267,30917873286),(269,8174203785208361),(276,2310066133485564821163),(300,5448769174157418022),(302,6696721345174053),(303,44386860),(304,8706857874051237),(305,10492441101620749),(306,17143289987805),(308,25009673866),(309,31455795371),(310,31452124810),(311,16105367230090),(312,31455794826),(314,6204153852360749),(317,61956266),(326,61956260),(339,31721608356),(340,128677),(341,4512271436442342571),(345,33213237383),(346,3752987651413664303),(350,13766483842697),(364,7443821132408181774),(365,2787442124183145030158),(370,8424897435489937),(372,59087505),(373,13217269096497),(374,33337178689),(376,17347425374273),(377,576253025970623571599314952),(389,13217940185133),(391,6203733590430247),(392,7572182309449),(393,310080955790626680631388362378),(394,49114778),(395,66447031),(396,33604335251),(397,33081648827),(398,16655125669509),(402,31730014916),(409,1425851497190273553),(410,21311373730854),(411,32122162831),(417,14045642269201),(418,30914203287),(420,65621655),(423,34004881575),(426,33610372250),(432,16791219267629),(441,11565311006345),(444,14316511207469),(445,4547983230514599084),(446,5660923447027194394),(448,6768549335742095),(450,7755020111804075),(451,25953124414),(452,923799119578130554884),(453,31863166629),(454,8174203248337449),(460,31326309001),(464,13219151821887),(465,62490254),(470,17417485244587),(477,64073941),(480,19661164658193),(486,11360360534662),(494,59081381),(498,6132227945704501333),(500,13217237851665),(501,33881687744),(502,6351137682297994766),(503,14112633700895),(506,15696548434117),(507,14595962014340),(508,3681987731756766340),(509,15696547383940),(510,32936921749),(514,8178677567555720),(515,33881649729),(517,4294759441364491396),(520,572496795310984970644500),(521,3419216088935441),(522,17072550654041),(527,7755158359740555),(528,1750392628251469832),(530,8881880746774567),(531,8671395410446998),(532,59081364),(534,8213655246441092),(536,33479309472),(539,31329723048),(543,8775229331048584),(544,15970888681608),(547,4529722125584520842),(552,16386830994574),(553,14321486209675),(554,27968486544),(556,14319986448956),(566,66447508),(568,16448427742887),(570,8671807182545039),(571,8318657665536657),(572,32123213479),(574,22967089928777),(575,12425591528131598),(576,2310277970189191233038),(577,8848419869525154),(578,20218437193225),(582,1126785397235119832602),(589,4295322396969738382),(590,64087739),(596,1750639056302920217),(597,5438644695569),(603,8318034482592301),(604,10523153062433796),(605,60115500),(606,1071787896534285455880),(621,8636626986706594),(624,16317849118379),(628,11970670340647492),(629,14114511200901),(630,11970670340647444),(631,15696548432533),(633,17347423326248),(634,17143954774724),(635,3175323341894733349),(636,127701),(637,17143954770068),(638,64072388),(639,3100489518952980),(642,53303467),(643,59091651),(644,33471395924),(646,82073),(647,1118156606040701152273),(654,8424486197093007),(656,16385888058530),(663,50689695),(671,66422459),(679,19662508932634),(680,21640823327),(682,1356409523169436475604502),(684,30254925989),(701,33344816705),(705,17276423732878),(711,8174891275718697),(712,66447061),(715,24202298039885),(719,1533409364335669777),(723,8706510660405393),(724,8319617181243044),(725,524902932689793821971462),(726,7895069050839616),(727,578987895468062001688551567),(736,62758051),(737,63823566),(745,1967268540397655049),(749,221977),(752,13148413566601),(753,8354667478227141),(756,17144227412181),(763,16035432388648),(764,28507736741),(766,32128192165),(768,9432437527678468),(769,20217631886863),(773,62769870),(781,4295605316798205090),(786,4494256556358077077),(787,213845),(789,4494115958587740834),(791,14458119876249),(794,31452124807),(796,33347178664),(797,8739490763428382),(798,9432784883685892),(799,3753897703044843580),(800,16180409634984),(801,7633643785737),(807,4512023838823888015),(809,33737496747),(810,33881686062),(812,8881882354735712),(813,7262018776375824),(814,5922472849383561),(815,5480285985354817037),(816,33473792677),(817,17419637986458),(828,33885100204),(830,1097372329475732697845820),(832,8385307064951343),(833,50678417),(838,17212950832818),(841,25682071696),(843,1178133293932367349105818),(845,17415604361387),(847,4566420599288202402),(848,59085472),(850,4185192348230111782),(860,17213353486002),(862,8777913827689634),(863,2153197032738893156502),(865,17414266910380),(868,8142461598002838),(871,31998188233),(872,34000421013),(879,23380213668425),(885,20080191621641),(886,34018796731),(893,1921456566119264700936),(895,34022474440),(896,66447596),(899,421703537169784013304662103108),(900,41756817),(901,8385296056213004),(908,33616919735),(914,7009925527627107332),(915,33885083301),(916,12530075127439),(917,16317441463973),(918,8178677569393288),(919,942587008845274680324),(920,538959568233427376802820),(921,4123793666625039),(922,17074301029569),(923,8812407777757850),(925,207625),(927,32805857940),(928,201485),(930,13766486204553),(931,8174189823676937),(933,156431),(935,217873),(936,221969),(937,4758337232223605254),(938,201493),(939,203541),(940,28506688165),(943,215833),(945,219929),(946,34013024916),(947,1750392832935080982),(951,19731230259248),(952,2310277371435979390490),(954,4185542257601958439),(955,4313690220284972174),(956,31319215753),(957,23667496100),(958,46224548),(959,5316783586016496644),(961,203559),(964,215849),(965,27432946341),(966,31319215759),(967,12117489043496),(968,4155541796699665),(969,4293630721252155439),(970,211759),(971,10915271640109599),(972,4041993812634050703),(975,5304618468047348236),(977,34021172908),(978,665327331016819347974),(979,4293630996130062383),(980,4205497314038876296),(981,4155541796699674),(982,211767),(983,215863),(988,34022738637),(989,15966583967789),(991,208769),(994,1197059563351058759648418),(995,16317309628629),(996,3699591022661129),(998,2237909832024754692),(999,208709),(1000,27565323921),(1001,215881),(1002,217929),(1003,1097399800335995626608656),(1004,213837),(1005,211791),(1007,33747742880),(1008,217935),(1010,15146515781258),(1011,17347426484300),(1013,9857678891561489),(1016,17413998744772),(1017,30256766665),(1018,208745),(1019,2328657662489787203746),(1020,215929),(1021,4512023838823382699),(1025,2310277970189191241247),(1026,31460775572),(1027,4087720769235988),(1028,7048441742037636),(1029,10383794401464336),(1030,66450645),(1031,33604335282),(1032,970295055908102478345),(1033,1173419879971549280284822),(1035,31858448555),(1036,66450676),(1037,31854777994),(1038,31854777999),(1039,14940098106510),(1040,16791217694765),(1041,12806295212199),(1042,3418735867608593),(1043,17074301002407),(1044,17074569463976),(1045,6677217972756),(1046,16455824414892),(1047,17417479739040),(1049,27824827537),(1050,1016519721563463126084),(1051,22860030509),(1052,17143019446473),(1053,8670227165942407),(1054,59091616),(1055,8775229330510472),(1056,8213104414526106),(1065,31992922271),(1066,34019590816),(1069,17345813475957),(1070,66443419),(1071,17414535350916),(1072,33873261102),(1074,10351221367918095),(1075,8385585190298159),(1076,46226083),(1077,8777842284924054),(1078,19664387989023),(1079,4205496900236946564),(1080,125600),(1081,53818516),(1082,4186670920545378345),(1085,17144229513944),(1086,61177511),(1088,1750498179494460945),(1089,2153160581729679666856),(1090,15146520508043),(1097,22279761463817),(1098,30253357763),(1103,4261573797884436),(1104,16449909118607),(1105,66421409),(1113,26349670917),(1120,13237654558633497),(1135,1750498178957590033),(1136,3418182885061137),(1137,6768549873402513),(1144,65369759),(1148,3681984076846471689),(1166,66450107),(1167,14595962014357),(1168,14181890072719),(1169,32128192679),(1170,17140188532903),(1171,7258430177813007),(1177,65371323),(1182,53835412),(1186,15420046226005),(1191,62496963),(1193,33344815150),(1195,17073763345061),(1204,3100493278360084),(1205,66437791),(1206,32139480719),(1207,17061789073969),(1208,4511953470075001003),(1209,8812202962802859),(1213,28671616526916),(1216,4473985947746462760),(1230,33484296391),(1236,3176526907431739439),(1242,307503165943301340067285450257),(1247,17350652928016),(1250,17349310763566),(1251,17419644291804),(1252,16455818647724),(1253,8812476491190439),(1254,2291115287666719),(1255,59085505),(1256,1549749397164411139404305),(1257,30249678496),(1258,27556394129),(1260,4475784625183890062),(1261,17419374803144),(1262,2649308844859670951455),(1263,5851894030295593),(1264,14169252598318),(1265,17144228196517),(1266,129723),(1267,15965777612845),(1268,8883537142196396),(1269,66404511),(1271,33885114028),(1273,17350652952622),(1275,16040144767620),(1276,31316856463),(1279,17349448390801),(1282,65395902),(1286,13286660980776),(1287,33885100077),(1291,19257708261908),(1292,16240655497261),(1294,5249145567460889),(1297,4186670233060135433),(1298,34016178384),(1299,84640),(1301,109243),(1314,2328115855856634202688),(1324,524930602805904386298886),(1325,14183645102673),(1340,23380216818196),(1343,64609467),(1348,969752721797568010761),(1349,7895895309860933),(1351,3908838338076685),(1353,31870261420),(1359,8918444620743842),(1362,8917757425976482),(1365,8741143394734120),(1366,109216),(1368,7614278053735561),(1369,4565961478006462090),(1370,2714739674823610618889),(1371,2715964798449518404138),(1372,6908254392180781),(1373,8035322824837777),(1374,122067),(1375,8385581942858287),(1376,970258039749507813892),(1383,50668165),(1384,8811239545853579),(1386,16455825725612),(1388,17074301029544),(1389,6415672940511377),(1394,31328406153),(1395,17349448419532),(1397,59089055),(1398,14311925762056),(1399,66448622),(1401,1015689508846934176782),(1403,17345812677204),(1404,31856085641),(1408,65633463),(1410,95927),(1413,49109151),(1414,50672276),(1424,2143575159334322085929),(1425,15489718099083),(1426,4261783715721736),(1431,3175533623356695052),(1433,11704364718605),(1436,4402421487757451276),(1444,33743280836),(1445,59081403),(1447,6203878411358757),(1448,4830535838628321796),(1449,9330740770671108),(1452,16934033520280),(1455,30914203275),(1457,17143142373547),(1462,34021161163),(1469,66447563),(1471,4295322534408691854),(1475,8883604780587152),(1479,8742042120313000),(1480,359352628141093658301444),(1492,17349448422060),(1494,2003119425784651268),(1496,33484296417),(1497,14389802781321),(1499,10280714513697293),(1502,48060587),(1506,34011454125),(1517,17350790590668),(1518,13975830168358406),(1523,31856088719),(1525,2253931361294928862761),(1528,2338024902867904973960),(1529,4186670233081126953),(1530,7226434788877),(1532,26222862385),(1533,4566420392318436514),(1535,17342298096186),(1537,2032896069147661767302),(1538,8775843361131652),(1540,23800914476),(1545,16313948932745),(1546,2165429058339360262),(1547,8812474077639838),(1550,34022464173),(1556,8385584358776359),(1557,47270111824),(1558,17337734693400),(1559,30255717009),(1560,17144231350473),(1561,32002637870),(1562,2180469699157761759817),(1565,31991879306),(1566,32941099674),(1567,32126883471),(1569,4367838968524921506),(1570,10351839843208710),(1571,31735503530),(1572,59078292),(1573,7895482452451898),(1574,20218434833935),(1577,12674015933009960),(1578,31333396630),(1582,95798),(1583,16937662909590),(1584,2236369509552821444751),(1585,8777294815528098),(1586,32140283086),(1587,4566033020624657058),(1595,8530729332986023),(1596,57756314),(1597,17419635624613),(1598,17069306581057),(1600,17001682408639),(1604,26746785123855),(1605,9432437393461764),(1606,31316856454),(1611,17419637200031),(1615,4866742897996469257),(1623,24471752329),(1624,33737496207),(1626,30914203273),(1627,7473408101683332),(1633,24471752335),(1637,23666968620),(1638,16380785677967),(1639,32125833383),(1646,8248834239844517),(1647,16036109831814),(1650,34022733989),(1659,13766481745545),(1661,11773486375055),(1668,5280754788997532676),(1680,31317904009),(1687,19251259519505),(1688,66447035),(1689,4566173758381447842),(1690,19662107328025),(1691,4566173758384342178),(1692,65373820),(1693,129749),(1694,147225),(1695,1173121465285885465),(1696,4261573797616648),(1697,66404500),(1698,32126883466),(1699,30255718605),(1700,59087561),(1701,62487739),(1702,10915477798539807),(1703,16383207117454),(1704,27836912270),(1705,8880222330200593),(1706,181077),(1707,13353362459780),(1708,3419217028459528),(1709,2125489689979423114394),(1710,32138435755),(1711,59091664),(1712,10454097473553),(1713,41755271),(1714,1173121463805031438),(1715,17413864523921),(1716,17209454072986),(1717,2199403296000600252558),(1718,31858448015),(1719,59088529),(1720,4186670233060145193),(1722,8883532694874664),(1723,66444478),(1724,14183645126737),(1725,16239850190893),(1726,8739901734449167),(1727,4547982818198247578),(1728,31320527015),(1730,203557),(1732,14320815146638),(1733,26486067365),(1734,16455825729186),(1735,15417634504743),(1736,219935),(1737,2162474519576435314850),(1738,10383794401466408),(1739,17347428581460),(1740,16318114931866),(1741,199463),(1742,8424899991936154),(1743,12804953034917),(1744,30914203279),(1745,14536653850295825),(1746,16455287541928),(1747,64087730),(1748,15696548432516),(1750,65655527),(1751,64586427),(1752,65372859),(1753,3356741605425482884),(1755,19662509981206),(1756,15973171958408),(1757,65389216),(1758,65389249),(1759,10317281478887464),(1760,8777776389260450),(1761,17347428526145),(1762,16317849112744),(1763,16455825723560),(1764,34022746337),(1765,66447585),(1766,19662509981209),(1767,10068167992557078),(1768,129785),(1769,59093137),(1770,17349179200172),(1772,27836909713),(1773,1750638918863966745),(1774,586208347883935445650588826),(1775,17279518606498),(1776,3417152627159572),(1778,3416945931858452),(1779,115353),(1780,34021161147),(1781,66447547),(1782,3419217036325384),(1783,31729223840),(1784,17144231350485),(1785,34022468244),(1786,13287999749782),(1787,2198898610675049374340),(1788,11758256690334734),(1789,17336667243024),(1790,8423452445070991),(1791,2337879907042694087825),(1792,19662106279438),(1793,66448574),(1794,2256063456314928148),(1795,34006188185),(1796,33999107225),(1797,17005177570466),(1798,32941097114),(1800,59085457),(1802,66421431),(1803,2183901960995908116),(1804,16452047937679),(1805,66433237),(1806,23381431069204),(1807,29712021170),(1808,66419895),(1809,4087720770810388),(1810,31729223835),(1811,8811239547181722),(1812,13081841052814),(1813,34022742221),(1814,8314930137954342),(1815,65663678),(1816,11263473901919785),(1817,59089056),(1818,34022748892),(1819,31049471626),(1822,66403985),(1823,65629855),(1825,8918925657080994),(1826,19662099985433),(1827,50689714),(1828,161567),(1829,8670227180917398),(1830,66416287),(1831,10915272581729305),(1832,8883537141147816),(1833,7367300252774537),(1834,7892857117761041),(1835,17138985554577),(1836,33479303328),(1837,128660),(1838,11971017158466116),(1839,10254796761680),(1840,66450110),(1841,32132126375),(1842,49888921),(1843,24202299088921),(1844,1587346730526454292),(1845,34016174240),(1846,64609435),(1847,65389201),(1848,8670502059351739),(1849,34022474448),(1851,17350253728940),(1852,19257708261896),(1853,14252096430734),(1854,66431689),(1855,65389264),(1856,8385584908761133),(1857,2310277371435572538382),(1858,64584891),(1859,64583327),(1860,7047339143139972),(1861,8177644761287177),(1862,66443484),(1864,17280321821380),(1865,30256763552),(1866,98975),(1867,59064474),(1868,66404506),(1870,7191381593590336),(1871,38401764895),(1872,7984500744212),(1873,605503771077880293263745668),(1874,65663726),(1875,66450158),(1876,5781240204777997),(1877,32122949263),(1878,3970641080187719812),(1879,7473339381654148),(1880,17350790584473),(1881,16247379040923),(1882,16109934302880),(1883,8706511870202504),(1884,16864779538629),(1886,8812409121240235),(1887,8531072656442530),(1888,1750639122602799633),(1889,14044990863981),(1890,66443489),(1892,129780),(1893,33750622413),(1894,8671741699261602),(1895,10066997341336081),(1896,16317171196587),(1897,15418976682033),(1898,32123213455),(1899,32123213450),(1900,8425381028258475),(1901,15970888681481),(1902,33612203674),(1903,66421435),(1904,28671613377097),(1905,66441957),(1906,3500820990655270020),(1907,1117092803933618056209),(1908,2310277371435979390486),(1909,1750392831999753745),(1911,16243745968804),(1912,8738252460667415),(1913,19253279076884),(1914,27690344069),(1915,7754814358917828),(1916,16042699105430),(1917,8736602387934743),(1918,23666968621),(1919,150285),(1920,9859944751049745),(1921,3100286583058964),(1922,29577003156),(1923,520199608588817691063318),(1925,14045654598225),(1926,30252810385),(1927,11759150178277902),(1928,8424486197076111),(1930,34022726317),(1931,16314620021413),(1932,65389215),(1933,5478104348126879241),(1934,13081841319566),(1935,185125),(1936,571397925437635027226861060),(1937,15965227896380),(1939,31858451115),(1940,20080727443981),(1941,2338025255404732766882),(1942,57767584),(1943,19257701970452),(1944,57767572),(1946,32805857988),(1947,4530145099213014178),(1950,66443451),(1951,66443429),(1952,33887993902),(1953,32126884011),(1954,17350387943628),(1955,5992634740136460),(1956,34022216360),(1957,16317982808109),(1958,16455824414765),(1959,30255718093),(1960,66450681),(1962,4402421487757457456),(1963,34012239035),(1964,15487830401161),(1965,66422431),(1966,8310941582369289),(1967,1750639120719555601),(1968,66447520),(1969,16243745966225),(1970,53821594),(1971,66450156),(1972,4042592983527531145),(1974,30256763537),(1976,17074570515112),(1978,57753739),(1979,82053),(1980,65395877),(1981,66437845),(1982,16247378778769),(1983,21244223109),(1984,17412108402822),(1985,8422351589691025),(1987,1182861996090245885993486),(1988,98969),(1989,6554755362216472),(1991,15491460855456),(1992,55935647),(1993,5250455270863382),(1994,7261187830225472),(1995,4826937134428694),(1996,50669713),(1997,62489275),(1998,25953132704),(2000,8883537142196428),(2001,4259294493437692048),(2002,1182384384219665763208324),(2004,28494066265),(2006,62487735),(2007,33619018417),(2009,5921439236297348),(2010,33885114060),(2011,49903274),(2012,16311525660298),(2013,9293627406424585),(2014,14871640494247),(2015,17073757835401),(2016,16868134970027),(2018,10877042234505),(2019,33347162275),(2020,4475784486135107734),(2022,33347176104),(2023,9857681307480598),(2024,8423313525252744),(2025,2183831177381321289),(2026,4186954599251923601),(2027,17209452237963),(2030,15146256009364),(2031,17205418348711),(2035,17074301029576),(2036,17213216377032),(2037,15489718362759),(2039,65658039),(2041,59058321),(2043,8918513877615778),(2044,8738942890625688),(2045,15489718126728),(2047,59078289),(2049,11757019469455886),(2052,66418324),(2057,4439965969909390998),(2058,7261744984531480),(2059,7191378381820492),(2060,11497396838026),(2061,25816287888),(2062,4902735617424890888),(2063,10103418794548232),(2064,8878989144768023),(2065,3098358543817736),(2066,17349177596067),(2067,57775776),(2068,53835424),(2070,24202297252425),(2071,59091601),(2073,7226632557372040),(2074,49903267),(2078,19662508932622),(2079,2182315153505402393),(2081,16315023723140),(2082,7261750340919872),(2083,17413587686564),(2085,57750661),(2086,62489271),(2087,25143891615),(2089,19662099984910),(2091,1750639125022396953),(2092,7297276175522952),(2094,16037454368400),(2096,17338546307614),(2097,65395899),(2098,17350638223912),(2099,8883536067401896),(2100,17350652940328),(2102,17140329846928),(2103,2300806873320189403272),(2104,78481),(2105,66421407),(2106,24202295128593),(2109,5992631518648840),(2113,2182315153502777873),(2114,66450145),(2115,17349179200204),(2117,4185333223974271023),(2118,16042568028337),(2119,8776879538801800),(2120,8777841881485974)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24758,get4 s24758 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24758 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48be60f0983e4e3982a1eb914e43c8a41204c92e6408812766582b4ef938e0c8865e7b098294e3d3be00495f21518be60f0874605a91da7a080ce577938e3329c1560fc012151860d602c37e0c853bf4ef8ef95c9d90e15d99b54f1cf3270653bf4ef93c660297261b3982b4539e815c9d3be4f185f65c9580b4ef93c617d816a5c986ce7a0572706a9aee5bfc7ae5a756c75029aee0fc538f5bf96c62c68ace4e34f4734a8f455b1ccee32496fd5aed1ee4848e4248253bf3be93be5b1934112ec4ba63453bf4ef8ef95a7d6665a34b772f395b22dd9e9233a53bf5a786be4ef569f4ef85aa4ef80122f39f8e7e687a6290560f5a797dd4efd3c63be461f647998216399dd10dc436647861e67549ef27b93be64753c74f195bf4539865569ccda633557f0cb82fa0eb53c705a986541dd35e4dd8e424e040cb0329b01411ccc27cda09a4114f4f55f8f4d418d9ce20d99d511bc46e21d808a4044c6b41d95b9033d06256940cb307991a03380c9109cb622d98c6a109429f02280b632e829e048501760293c50b8cd8e1a741d707582e1385ce16405959a2429739020d9aa020972d557dbfa61f553336e9e29161d53216196e207999a954cda0e0799725506c58a5b853531699829443da160b9984d41dd68e072975d418c1da5cb81ca5e841db07981da59850535e8858a66a502b02c9075301c5726ca8c0507bc1ee4d44f273408f253bade9283444473ba8446110962927bd3be27b98b13a9c0a63a94f971b99a89021c0861824e0b2f6905231c910e05a8d9e1df81b9352cd4a3824d7f56e968e0799845352cabe7484bfb352821255748e72b09d6522ed6ce57a81e665245ab1ec955d032c0ca35f459f796859d105c64272340875069555004c086004847200488e65eb801202188ba239841679f8d7616a9d4a2fe8e2516acabe2b38ad616a8329105d7ae10548e722e808600482ae2398f9617f86a656f4f971818cc250284cf19f84cd330cc2a63a48e71059f0667948bb00480861849a0a67948b3826995d1f5cbda6d2473357f962e1439599021c73202197ae004473300480861f587322c5944e08788e62b4865243947331cc87d610580860048fce3309062087944d1f5c08680d80111ccde7e02145ab08788e63f38cc241840871cc82ae16a80120219b626a28d761ec9eea2af9f5d1ccc2ae16a80120219ece3288f961cc8b167be8d1230487d617e8a0a7a188e60879e591f5c9e61f58212352473302186c600480867b38fce3e589e622c821a418873222e9ae122cc2ae16a80120219ece2798fce3e58d4a304902a08798da71688b22128bd658285ca6d2502b0219ece66889e51f5cb161f54f970218012312c6c61844bbf8368c4a83747d7814859f7ba9a89021c01210583da1e99e821ec83221f580865fe983e167975d1f5c41600487d677783da678a0d11f5c4160ab85aa06a9ae67a19daa3e59e821dc960e58445ab00485aa1f59d4a5028abe2b587ae0ca47d70ab85aa7b383ca00498661f58d76752943e53f8abe2b38ad63738dca65884e60ca8bbe18489e6084821e35298da239999a3f3908222c4bbf1568d9610c8c5640a995262099566539e522ef9e466df45ab0ab8012105953277783da8349e8282680fe1039b0665596ba65085aa5dd5b071eb97f954cc4160ab81aa3e59ae67a09f360f795316b9de7a2c68d356a5d2b6686d2ba38d92a9682c696667539782693953bbcc2a19b999e109877a36380ce3898ace3268eed679c7a644659e31ec99a1636d8da58959a35fe95ba10e97dd506c7ae506599b4a784163168c52631995b45d915638f911d64ecb160cb80462b28fc9587d5fe161961d461d93a46158db636843a65255a7589959a07495a55e6d93a688918720e962122cc8b268988b24614593164979964ec82e20c9629583c59e58358eb667842600c960a6a248bb64e9c5a63a843e22e98e164eda3222e973163ad6aa10f9731614d6625dd97a63109769557d7de5fe843e612553b03a953a162955d4bcd84a56e97fa30292f1164c5925dd85865e045931678592643579b5e6994216299a1608d89e620858a5da57c768d99ae16697a5156c55a5b357af19487b20c8576f5ce96ce16396e15b1c16a453d10e0b9914d418c8b268b90625cd518722d973540ad7ae40a44cf411841e10884ce53f8b62159502b156902a5b18c433028bb23109e3e5db4d4b4618d495ebd02a10f96c768d85a65e956bb6a59999584d7aa59885325da560f6349a1614c972556fc41e108803271b5533156902a14c9a3a16997a950fce2253f8ca5509da963298e294ebe0c65b14f973e59951461d18610f844a57452f32ec84566df8dd54bbd5fe58c859a5695187637962a10e994d435c9be435514f61497f9443d14e443995616199b5453d9a2686858e650511b55e9f5a38b8a2a7de510f1688596643506322d9a2540ad8e616997693e5d6ce14c9881156d73a16996610abc55a0ab4f6768b98da14c972d) (ReplayFast.packedGroup 6 0x6c584066b3808a77a822913acefa0e787b6450822d135c3c222a8c8a0b681ba3439fed0f5ce8e5c1428f004807e32286be1ad9ee20a38ce68348be610d428f00486be01f86b67b8828e8399c2a03f83d610d934246c93824dd93664b18a6246f43d701f81260a3a0e622a801232283c22f987160b681ba34395490b6c1ee02c91d90a3c6be049807e00481c61ad9ee2341843655593424e0a0d24dd93661cf877e38687721de8a622b892c64d680fe35991466128d9a08b817661f834a3b48ed61ae901a3138ebe3d792324dc89d236f9cf20a397de13a8f49049c01201f8c8a1af8c560b686b604985721ed955610d844613582de0f545733158c8a1df9c3213584363c78c8683444d715c8be63388c8610181ee02284464d041271ad82da004807e1af8c561e48c8a26a9e223438d7e10d81264d087721ea81ee13584e617b4d7f004807e3228be635f8ce63878009368da662718b1a3464d7f01f82da26a89163439e2226c86b60048c8a0f08be61c58ce641681ee47690f20759a6602282d221c98bd346ce1a3fd4c87338875915cce4e07b9e810b6c01201f86be3158c8a0b689822348d123089b5e1ad8d0610d8f1e5559a8a1ea9ee90b6c01201f86be3158c8a0b68d123089b5e1ad8d0610d85721af801201f8c560b68c8a3448c227da86b634184364d0800a6d781ee6a2814e1ea9d310b6c01201f86be3158d0e247898a1ad8c8610d81264d0877207b9a8a00c87aa088857a0b69619340da6633189c64094c87004807e2478d0e32283c22f98716339905a07b800a43c8e1e7fb863e17c4c573048e6915cd87e3c742cb35d9861077c1de0b2985215c994e5b397ea6524c37121969d156c2e635f42830a08559301cda20c84587161961d2e8d6ce54b966276c9419244c7ce0b2471b68a962620d9a1d17cdc863469a650ecd5fe13f95d10a0ce8e17c8fae3ce9b0a0ec988263782825da40b302c8c8639945ef612975e60c8c065fe41ff07f871a60c455b5c196ce2449731130c4f25cb42cb5ca99466358c42688429b2c59fb9077c4c25c1416b1f087c66c440b3077966101fc01205a807e7cd9ada02c412755595b210d40b305a80123258ba201f9f3613583ca1d195a63c9938a2e88f2605a8012325807e7cd84d615080b210d934102ccba23c9874605a8012325807e7cd84d615083ca3829d4a24184e24d0803200889ee1b4812501fd57a05a801201f85421c58e4e2c48af501fc01205a83ca01f814640d9ada3749d4a17b83f101fcba2004816a32583ca1d180b201f83f23658d7675294fe3728c56619902e340855a1398ee901fc4321d18c960f295de5699c1606a9dc601f40b31d18ba255e801205a8c960f290ce27983f210da10e27b8d767528bce2418abe2b39bbe306893e0a68c36306822e23782ca02390de02c81250a6c29a02389ae23750cf2e89d4e7a4843641d407f3dd8bde01f8d9a410501732583ca70594fe6b64e675e381d26744ba3004816a325853e2e89f361354ba3004816a325853e55e9e4e37493ae4b98b1a0fc4af73258af640b407f3dd8ba22f79042399807e64799de5e380aa4d4407f145807d077d706077972d3cfcbde6f54eeb10d991e62c8c426754e675c196ce3999661244c28259841537ab89120544e8f62c84c25e399ce01c83b277f96a1321c1ea07397a130dc2165834b772c598052d3d552561851654b4af737192e505ccaf62d399d205c96252d3c1e607a96052bdd70605c9599179c08a405416b05a9ef24ef444711185e664748a32c6861f55f8321159cd3e54f44c367388b6674449b2c496da3f8416b4ef84c212480124ef816a13088a22bd849a7c485667a081ee2dd861d159c08a2f984060f095de33395a615987be03d8b4e04948a313093be124816a2bd93be130808a0048be60f084062289e824df861e72a85ce83248a383988a23ba4af74ef84c202280122f98af612484052bdc3f20f085ef56985632bd9121126c4c24ef801212695b231c9f7e21a9e926d6969283344c305a8c3615885e63a381c6321879217b84c13a3cc861ad8e8d3bad0f25694e8f05a8c8630d856217993be0f080125559342834877e2284c8730d816a15885e60fc907636e8b1a5f84563647998267796061118c85130c5e615884c1179c4461794c3705a93be30d8e8e1258ee93a3c0122f983c210c95b231c9f9a7a49f6a29083f21eaa065382de927a048a307b88a206b95a606a4c374ef849600493be7a483f28338e0a7a045e73a395e9158c5f21798f3a3c18c3665599b668d85620ed4e1759d972a273973d30dd51e55a45ef22885ee3ce8f063cf84f255b4b7707f90cd228c61e5db84f25c944c35c18e165b341c32c69aae0ff9d320b58f3105ac0124ef8be60f08546453816a083929e1308602101801e0088a421df81c22048c922258ced130d5be05ac0124ef914e57c85462f983c21d1816a61986026c59e822dd9aee5778c361eb8a3e13088860898cca22889a1453d3be)) (q (ReplayFast.packedGroup 6 0x150811707b92a5043c9c6372855503ec08603e81071b183f103ec0fa021807e004810604597ce05b860e1518ce228e849e18384e60439cc20b98d964bc97dd05bc0fa17e81aa045820600497ce30d411703e849e05b801203e8086045860e3368ce214f8dba01f80ce5ae9cc21b586ae2c688a238187fa34a8daa41f819a79693d61e3419b2c69cc235d8dba33f83ae0c68352066953a1358a4a2b689226bc419b47391d613a91ca18891d105bc0fa127807e00480fa02181161838ce226a89162438d0e14f810636e802a4a996ba164953a31a8e1e0b3812764b83ad00acce226c8cda35d8bbe83782ca6f987be6d48d2a00a9a65045c0fa004807e32285fa06a811657c8212417969d045c11605a80fa17e810636e801201f8c8a04983ca76b9e8628280220538cc605b8b1233583167569ad2309888905bc0fa17e812601f9e860048f3e416412702181264a9811603e85fa06a81c6041843201f801284584d605b8be24168b122e8848660883b22ec807213f883a560990d05bc88246194865308e4252f412736e801201f80fa17e811635d812641693922f790f604ad6f640f411701f801204580fa17e93922c4821e04a954276c412b04180fa086821e01f801217e81164e488ae233975e612981e5fe95ba610858a3e4411703e821e17e8982004807e4168bde7b0410f4a996ba22e855a161410712880fb36e8432021801201f8c8a03e81060438efa0a381163048d0e308952623a8e2613980b25ae91fe4768d962c681de2f18451045c10e3be83ca004807e3228dba0a3810603e816e61f9daa051812a47881167e284ad04ac08600496ba17d81723609d0e7e2411700489c201f9daa336987e3228d1224981b60f28dde35d9cc204586fe2d78d1a04a8dfa17c416f04180fa02180b21b196b9043c10603e8dba004807e32283c22f9810e03d9c16389816e2c48ce2381865e0669242301419b64e82d905bc7160b692424f581b9043c0120f0810636e807e3228d0e0438b122258e060bf8fe1043c07e34380122f983c204180fa36e80861c5905a0fb810e5ae82da17d81722e48d8202b81c2389410f004871601f8d0e04180fa0b6892a249816e0438492847410f041801201f8c8a0f08be61c5905a0fb8dde1fc810d05bc01201f8c8a03e81060f08be61c582da7308dde3189b1a2d7810f04a8565041c0fa36e8086004807e32281063be828e0f289aa78889b2343890e04596ba075810e0408b1a3818bde26d905a75e8ada17d8b9205b41170f29cc231882ca37e89b6346410703e8dba021801201f8c8a0f08be6041905a2c488c6233811603d8d1226b9c163048e260f4819a4a996ba07b87d206e95860d68ad9066ca8e1248809045cdba01f80124168b1238180863228d0e24789b64b981ee4a990f23d197f5041c3c203e8086004807e3228ce215089aa78889b234381ee4a990f23188d3e0b240fb36e801201f8c8a08280fa3be828e0f2819a336810603d8d127058c1238984ae04585ee5628b1a114419b004807e3228dba03e828e3be81aa7a18b4e361410701f8d0e03e8efa0f280123228dba0a386c608280861398cda17d89c62e48d822c88e26041819a249862637e8ff5041c1c610c822a045982612a83d60a08fae16a8e4254540fb08280861b192a636e801201f8c8a0f0810603d8d123048c2615a93922c48e0619797e203e8b7515acce2150856a17b8116220888a29d8bf117bd4b652f94d225194e115ac56a674410700483c236e807e3228d0e0418b126b38e060bfc7be7fb410701f801236e80861b192a60828d0e041892606681a22f983c241683ee17d89c62e480562c682fe2b641070f0816a08a81ee04187161508e562c49d467a1420b36e801201f8c8a17b8d12304820a0a39ed212b420b01f801232285ee34480861b192a636e8c2238983d207b820a30143d336e87162c488c638183d234645ef02186c64a98dba004807e3228d0e260890e247898a07b9fce0f2871612b821617b8e26360905e17dc56269945ef00480864a981ee01f8c8a4178086158801201f80864a981ee0f28da116ad4d653d8912530428f3be8b1233881aa2d392e504ad136284913245787ce31f41272c49c69021c28e049807e00486b6182854604a80867b885a904ac012049828e1ad860a17b807e322860217d85463399d6284390721ec812a33e460300481260a385ee5c385f71e98d763898ad61ec9ec917bc1261e9800915cc5f606a80120029dbe79396fd13ad0f242197f5135d052652428f004807e04985fe4ff812600287ae004807e0a385fe06a8c8a1d6969d0a3c5fe1808be655d4127004807e04986b60a384ea1b484d63be85ee15c46d37b8843683445ef6d886d23e5457327b817246c44eb135828e1ad81260048e4e1af82da4df817202286ba7d944d7049807e34184e90a3c28e049801201f8c8a36e8b123218e0615c8efa3228c8683984d515cc28e004807e3228c8683986b60498efa3358ce2) (ReplayFast.packedGroup 6 0x1d985ce05e992266197910b8c6be0b8856b1ec841d0b8c2e215a85661ad93022b9830672386424398e3677891e650d89667af456b15986b60b88a667ce8e3615a91b64d192ca013936915ac2e21ad83067ce8e361ea8dd27239fbe1918642439801237a8572103856a64d85ce46745734fe91c2477456b1d997d50b8c2e2159c39e107c41e72342e31ae8306723864243982e238d92690b8dc8e19187721ae82e27428a2a1dd882a38d922649691be4a545431e09a7a3f540430128032008804215044eb6d884ea4ca455b1f7a051155d45250594de1d991be1c3839e486454381a9f4900dcc3e4a3402700d802513ad33238d932d135e05a6aa8dbd133ca3e57744af256949112ad47a38d947d120dff2198419b429819a0c3447f2ba897909ec94609e41f325381f1111c43e310442b120842910ddc9a203420b251820910bc05e645442311a8cb9107c6420c8441332886250fbc44a56043d711295110a9d98610782a671443d35f299f227399fd0ecd5ee525436f3549be10bfc2f60bf435f2c59c4e6ce435b17793990c5c40e64a42db1d782f605e82da1be42ff1d886f90b8ce3646442db72483490a3c8927c342831d29a7d09ec7ce2948802104420b1f38aea082421b7a1942507dc1822539cf23ad8ec23d68fb63a7812a787857607d41f305f9b463a6815a07c420b2009069080c89209e41ff285810907bce3a51e412704992b9077c99a19241132bc82f604441c32d9836d066ddaa78e412b3599c9d049ce3a4ad41231d59a81043c21e26b407f2f3905a30493b2632402b06ea032052892d004c07e00a810e01f847201f802a004810f19b998619f9119030cae26ed401304386c600a807e0048efa6b680c20fc9d567cd40c300a80120438efa6b6807e40e80c2336960a75590162df842d043c46601f40cf5e6871900ac07e043802a03384760498611033c12200a810e01f80ce65a995e30a8c32049812a4f98f4e55e98761b98c5e67b412b01f802a033996a30b8c2a02d991a657810e1ac85e61b998763be412701f802a033996a30a88b1048c07e00a80ce0489969033c07e11f802b00a8126033810e01f8d26446402b04980ce00a810e01f81c24118f4e07591d9049c0ce00a810e049812a4df4127033807e667810e04986a61844127033807e667802a1a981c1033c07e11c81d600a810e0fa81d600a810e1b3937d00ac02a043807e033812604ac1d60598c69049d6ba70a869d033c02a043807e0f1801204a819a18396ba36e86920338c6a0498746569412733889aa26c880636e83c630a890e17d89c63608a4a2a48125066c07e04a846215c416f1eb800904ac02a04381d61ad96b9048cc2a066402b01f802a7309246066402b01f83c600481de00a816a7538c8a30a8d12048816e04a402b077807e11c810e01f83c600481d67538c8a30a8d1200a8f4623c8efa2f990965fd41df120807d070c10e07583e906dccb6482416f34f96f504ac08624c410f04a810e01f801205b81c25b18606619819a14f854606d89e619f90fa65797c611592ed070d57a17fa09a4e5819a1088abe2b58b626bf41b7639976a166989d05bc12a043807e05b98663d3911a06683f213393ad066c2e2577416f04a810e01f911a82687aa56d412b01f8012043812a05b999e36392463898dba1a883f105bcc2a66798ca17f9c2a3bb898233c412b01f810e0048c8a04a8c2a344996a82c412b3308efa2f98c8a5738c2a667862e63b410f043847201f41175e084fe5da410f01f810e045847e088839e5b183f219f8d7653f91c5045c10e1d1807e0f180127538dba57795a67f78c2e1ad92a610b8f4e00c9035043c10e041807e004847e30a8c8a344839e7e8410f01f8c2a0048c8a0f18dba1a486b6344847e04588f2088822a336898a24389161b1856217d9c16271810e0b38ac2340411701f84663be40fb74e9499021ca2628f90f501fc08603e812a01f861205b407f04a808603e861201f801203e9b8e32281168438c122f3808604a83ea0fc995a06d8d122478fee2258b92066839906dc0b221d81d504ac12a05b80fa0218116279801218185462fe416f02181160fc8d7603e89e600484361118e4e17980ae07b8ca904ac08604583f235d80fa656801201f8c8a2f38c128439b8e6c689962a3812a6328fee2019aa27258b9237282020e6887e369868239b87026d3412b01f801203e9b8e322811684380866568c122f383f22798d123fb9aa22e4839a04a8efa27b8bc2583412b6a881a2201812a21a9bb104ac99621f865223587e20ff411703e80860458612004808603e811604a9ba27a48bfa41d412b1518605048c16a3448f8a34f8129045cdba03e8086004807e322816e6e89e9241d84361118be602284064068ce21508bf20459e2202b9f660488a924b68879066cd763228c126e39b1a3448a8e24a9c962d7887e0d79efe0b4416f03e80866e89e9241d844607f80fa0219ba27a4907610d80122f984460228406))) (q (q (ReplayFast.packedGroup 6 0xd81aa7619a3e13699c6141974d08bc02e05a90b645b41ff257986906bc02e457917e05a8e3645b411f0be838274b40531cf96021d0403f2bf8fe500bc16a03d87be00b8b8a0148b9a0128b7e2db803e047916e44d9bb229f978a42591166d981aa07f915e7ad90f20da81ae05e84b62a8975507fca7e44587be03d9bb2425816a45b897e6a49bce07f95d644c90a2448a10642c41ff03d8b8a2db80360e99c6625f8cee42e9d2d047c8ae08b80f6457914a2bf8fe644c87ce2db8b7e05a8c6645b8a5603d87be00b803e6b79bce425811e4288962038963e3669cba3f68fde3ea8bb607f93a108bc16a2e28b6e2ca856200d8cee0f6416b05a822e4578e3e69c422f1af912105ac0f62a19e9e08b80f62e28b6e2638a86739816a4a78ce635d83aa72c96b2081987e13d422f08b86ca428422f42587be03d858608b9ff644c80e21af91222c090f215c88620e09cfe42c894205e87560af422f2a186ca03d802e00f811a0478986318822d161d096457859a259896a44d858644c459b45786be448859a38f8a11166d15e1af91226158ffa06f859a45f8a7e4459b9a7ad90b1166d15e1af8e3e448458703d87be1f18b1677b457b1e7801115cd0f25fc803606a85c6425456b2c38d2e39f43770be83767044567511964237d95d9157c55e59585365dc455f14b852a59a4557155852e14a9699155d67e14d97ed152c4ee59b89ce5ba44eb14785065ef89ce66244e35a2968e144967d12ad6667a3969d11fca6a7e7438f2aea04d0e2dbee03d898a4a743877da8d110a9c2a678592090dad0b255242e37219e550a9c6860a942c700e81ae63042bf80fa0a50aac04e53742a752f8962534429737a8011092c24e092801909ccb264ee9a6908bc7c21ef8879088cae22b794cd00dc036039d146764865a6a1404309f9e0269e833d00dc6be74a869600d822203f80360da80e64cb80421ae80e64ad822e0bd9d3e1ad8ed63af8272483937a3f58a063d5940509cdd3e299a0ca0e2921108bc4aa51d40e700d80e6088c2727cc40e703f80360da82224ca86b608880e60a1804248293767739471088c0368308aa255640e71ae9a1900dc042088803603985fe0e79f321949ec615295023258295039c0361ae80e61ad8042479926a51094224d592fa2cf87624f640e700d86ba4cb86b601092124e092b651e82e253d40370399f321949ec617f854a325839e010829600d8222541403703f80e67cc86527b185fe1528c960e7822200d80420a5932900dc6ba1ad82220399f3209180360a18d662c9822e4dd93726ba9c22208936108bc0e67cc86527b185fe1528c96091839e088804208b82972c09d6908bd4ee70e9e820aa8fd100dcd6600d40e703f82221ae80e64cc86b646693264ca92c648880de34883a62c08b422d18d427ac886e31d90e259440e701086b61ae8222359822e0b182be09186ba0888d6608b8a6e1ad80420a980e60e994720a592090a9de064d640e70af82461ae8222359822e29b80420399eca0ba82a6734946d0a9c28a0a942c748594fa51f82e24e142bf1ae8222359822e1ad80420c883a651c920a4dd82970b894ed039c6ba0888d6608b86b603994ee4818b022d08b463509eb2037886e0e394b9039c6ba0888d6608b86b60108d220af8b022d18d427ac894203980de57195ba7d08295039d1fe47d8c3e039847d0afd4720b8920908bc6b608b82464ae80374a88d222bb92aa48c9c2e0e98d4200d422f21492a9088c6ba1ad80422ca882a0e184ea17f839e7cc82461949ec61528c9683280fe1ed9df61cf9e826b684e2103822208b9eea15e80d60b18ab621588722928d6219d8f623b182be4ad44eb2ca882a83284aa03f937e0e29d3e4cb438b2ca8ed63af8fd66a543872ca86ba1ad80420e19f320918e3612a80fe6a59bca4cc43872caa0ca38d84aa03f9a964df933253e82e31d78b3d0aacf5a6a6404376f969601042a72bb9c090a5cdee57040431af80420aa876e1ad82a60df9bea0e182e27c885567bb8b6e2e480f643190fe426916243c8296357838a103908a0b480de57d441729689d9010c5661dc86be1a586b6555804270f86b610582b218f8b0e20a8abe7ef856a6d78e2a358855e7b884ea2c744171ad82e215c85a9010c7721a584160b886b61af80424b0933e4de934e46b827e35987661e08ed63d786721869c8d010c4160c1a0961af82b281a86b63749c8e6d78e2a0109dba7ef8632190864628a8a4628d8a3e35880564398776327882a03484eb03584ea09f82c23ad8f5a03f8f2e7a0441758282e21ad85721059e0915cc3961ec922e4629252487857249842e329782e1155c37e1db823a60242e358282e2161859a4bf855a29987726d885562a885ab15a87b5166c5860b883061ad9c8e15a86424399f3216691a24b391c24c7459b6d8877229985562a887b5161c2e216186ba49b45870b89c8e16186427cc458772387721ad9d0a3588642586925e48d91963c8922915cc40e) (ReplayFast.packedGroup 6 0x4959c2a03f9dbe49c803616c9e9a7a595de3248a3e17c834a3b58f5e6a686b648c45f305d818e24f929916cdba24ad8aa2427866e7648d3a0f68bde3479dbe00d8b1a21c927249584b669d92a2002873e36e8cca17c8602206832238886d2091865e33f929a53c906e06385b23f4490f39080d91f8cd464ad479352384d652144e713987e1152c4e6152477f139879116ac4e61df457313985a903dc4e603d4313139831114bc4e615c41ab139852d00dc03606a448312081a9066c4e6066421b1398219241c4e64f7407f139807d109c4e610948f3139942523ac4e62bd48e3139943d22ec4e641748b354c81a922ac4e623c488f13995a91c0c4e61c0488b78a81a91aec6ba06a487f1399afd21ed83a06a46b31ac81a921dc4e666e48731398d3521bc4e6549475b139875921ac4e64b848571399ba9214d88e06a46f713986f5175c4e6175482b1399f71208c4e640e48131399751203c4e64f4480b1399779200c4e682747fb1398ca50f7c4e60f747f31398a091d3c4e673b471f139902d1c3c4e65c746ef1399a4119ac4e66cf46471399e85183c4e676b460b1398e51181c4e623845db1399b15151ccd206a454333381a914fc54606a453b14e81a9137c53e06a44071398405136c4e618144d3139860912cc4e61344437139860d105c4e633d42e313984dd0b0c4e6136426333781a9093ccda06a424b1398ce907dc4e63f240e70b881a9036c1f603f80e654180da00d81aa58285da51c41f7036824a4ca837e0be81f648280e6541803606a83227b294d233c8cb205697361ca94721db8239092c0e65419402036803606a81f648282da51c945653b8aee093876605e824a4aa82860d18ed23138306171801237b8dea10582460cb8b165348cf2056966a5c682e65d0424f500876607d920a0399506036803606a82da1c39471092df1203641f70368036039950606a80121ca947207d932a50087660928646723424b036801200d81aa03995061ca94723e88cf232c8dea1dc9a4507dc012036839e039950600d81aa455872a51c959e1db819d039c0e6036418b1de8ef9036c24a54087f206a80da062932a71e920a0be801236e8b1a52891560dda0964aa879610d83da40c9e2a40686b203f8cda333a08634e94d253b862e35982861a4940226e94e226a8a1e30481f676d94bd092dba2036418b092818a00480da36e87f206a94a2455857a09883da78a947233686b253482f633f901a34e94ee18b9402538818e24686ee579424b76480d9062d4a21d59401036c0da4aa81871b283f1036d50652887fa20080fe1d3828654187f25289156454915a51c83063749402202932a0fc89f253b8a5a2bb86c64dd9b1e769854212c90da81e8a9e538818a06182ee0368f867188dea752900e342999e343824e09286223a1815e5b540db0a18ebe3d782c219a86760368d6a39844b33748ed63b68f5e09d866a186871e12c9d49202c7c651c474f528874e500480354194a258294721fec72600447f352887f2541872e00447f31fc84e6528826258593291fcd4a251c872200447d31d28ede6db426300487966f58b1a69d8d4653b95025828a5603f94020a287d248287823b58ebe79882460989de64aa47d369d94ee6f58d465408a563478b1a1f492aa798824627f8aa640347e36f59e7a2f7905a55e8d851f4c39270347c747883f11f0e08e06a47bf49d872a4af45235a285225a647b71ed970213b96dd1edc51e141997d1d8c76214784ee56447937dc95651d8c762565477f31c9a925c7476314195f90f4c7620f4851e14897465d389ce59e477b194865623644eb1b084ea7aa8e1613c97c227399a50f4c3d214d9671152da9233b44eb13a854a59c47637aa8e1614997d268989ce68f43e368483e115acca2177402f00b85690b8c02e0b8474700b88111c6c02e290470300b888d1bec02e63146d300b9bfd1b3c02e6ee46bb00b98851acc02e56946af00b95491a9c02e35e441300b84111a7c02e5fd439b00b83991a4c02e7fb436700b83651a1c02e6c9423b00b823919fc02e241466f00b9f0118cc02e79b423f00b823d0a8c02e0a8419f00b819d18bc02e75f462700b9c85188c02e6e0425f00b825d180c02e70545ff00b9bbd0ffc02e0ff45fb00b9aad17dc02e6ad45f300b9a6d177c02e2e7405700b8055176c72a004452f2dca04911ecf6611e852e14d96b5173d9fa67585365c545ab76b82ad166e08a528458707a951d15cc02e4f78cea2e38c8a631456362b852a5be45570ea9e4e12a414f0539ec911ed90614a97490eac5566bd436b20d83d5032c47a03241b70da81b6253895a534436b5388cb625994c90afc30651e422f66496f214799ad06bc3ca0f090d23bd416b00b83ca77240f73718ca5012ddfa1eb84a900bc04a00b9a7645f404b0128e364578a0e00b404b05a916d00bc16a01285da00b404b012802f00b917d012c22e012913606b912a03d404b4488b6e00b88ae2e28ce62e4816a357804a)) (q (ReplayFast.packedGroup 6 0x35d90f60598d4614b42970a58b4e147852a553416773786c605984fa5d882da7529b8e1f585190b6c16613e97623748dce1288a862af88623738dd22b58ac605984fa5d89b961388e1a1ea85c614482d9171c7aa5ed8bce21f9b8a19b9df20d4878d0b6c2da1e38bda44145130d482da77c8bda1be44a35029b8e1f582d9059d76212885122af816621845133499c5d13ed7621388c5a318839a3498d765d88c5a31484e219f839a1be84fa2a19b966a497b613d44fb6ae84120519645138ca860f083ca1389a9284284f9138de3237f83ca0f08a861389e9e13ed7b60ab44e32a19ba66f3812642390ae44e895644b442728c8a222659fa903ac21e0ca404b03a804a54b84ee54a404b14184f2561400b08e8cca00d87120128009105c8f2628852a13e423b00d88de08e941e7e09bd61c742971448b4d08ec6b6171823a2c682961969bd10a5c8de1c7803508ec8de00d871e00d88fa08e87aa138423b1b4803623e88de32584162f790422f385c608e86e60e983960e7829610946e700d88fa138423b0df82391b4c6d223745c700d88de21a941d109c1461b984262c791ba4db934a4b3815a171486b72d8b1a804832e2b2886923ec8de32580362f9877a10548df2378efa19588f923fc3a600448fb2378efa2f9803623e941e7a58b1a23f890614184f25619b320c69831241c03650788de23e8efa2f99e962c6890654a9b320c69689241c0362378efa23e8be623f941e7a58b1a13b952e6cc831a5a348ff00d941e23788fa3be8be67a58b1a03a9b320c696862378efa23e80365078b1a2f99e9603a9b320c6981a147981d08bc22e14184f267548fb00d9cb640c941d237c036237832223e865e7b0941d23ec8de12c48f312e850613e48df1eb800a5078035226d57213c851e669489755c84ee5ba475b5bc875a5cc44fb12e96e613e96ad222c7b23be47931ec8791171c5c6597451354a851254847931e48035130d9aa13099d1206c0361ad8405158dd02158850613e96c1205c5c247b44b312a80350c0cb0274b9e5a0c084b1200c40602483211e8d74a14199c1045c1161e847fb2f9809210147e338b8e2a28a8fbd1f6cbde7a647a3596965613e96611d1cbde6e5421b23c821a389860e28d91091c2c7f21c287451e4d0423668f751dbcc962f984151d6c4ee5c547471fc87fa56884b11cbc9067f346d332586d1157c55e584430b0de830919ec2fa4ea454f224894a1d5818e19e83461f68a1623f426f2e5826d0b6cb52153406b01a82d911fc28611f456b0f285691c4c75a00d46d30b08035106c5d2536429f106829d18dc7461c6450325b80ea563850255440276a78026205426f1888635015c26e0968055138c6d2138851e75446d3138983214a97d91a9c0a63bf89091a5c792526456b304856910bce8210b467b06f8ffa3b68fc22cb8a026fc444767a970a62d8446648467720b80762eb88b61c4466f19e86826d398aa1ae42df0b782160eb462b2a389a116cc5f216c8b5917cc0da25991ed16cc0da12b8d9e52344af12b91ed0b3c2ce0eb454b53a895a48543ef0369f2a52343634cb8e424ca435b35b8c0a19d434b23e820a3ee8de6770433b2f982490c3c99a2be82ff19288de2f9889a09242eb1a990d50b6cbae20d83ed0b1cf8e105412704992220478012066c12648882c60b692ba1ca872e49c92821db837e06642db0b18126488a0e64a0872249c88020c342c700d928204992220b192ba1c98e3a49c91e24ad42c700d9282049922236e8b1a22c8e060d880da39087e1049c2c60ba9282049985a03641270ba92820b6918e0b183a22c0886204942eb0ba92720b192ba00d872a0b6918e1a580fe49582fe3da9b220d2818e4a69ade00442eb0b6918e0e782c66d893a66a542db0ce82da1a580fd0b6c2ea036833a00d82c64ae8b020e99f1e49c82da495433b0b192ba4a092561d5817a0ce872649c960a03f87823b6827638e92b635d94fe33f85b61b192310ced25605e92821d59ac21e89aca3e082f606f927281e98b90bacb2a0b192ba0ba80366a580126d89f150bac2c661692810b1cdba2c682c63558e050b1c5b26e892b64a0835a33f82c6463890e6e892b62c69b967bd9eda6b785d234792a24a3929a7e992910b1d09e0d683da322860233f85b22c6928236e833607185f20369b961ab8d3a34382c64959ac24a6924e0ce888a4a488922539d063b8828a0ba82f603f862a49c433b49381c610d854a54d978e80a88ea0ce85065df45f316c9ba24ad8e424a0435b16c9ba24ad928236e909e7f783da577957a03f86b228a860237692721c88e420369ba60d6918d16cdc2a03f828a76f92720bd800a1cf92564279d920f68bde34e85b2036939e0e9928e73590aa2508cfe18b9e0e4a645b369d9ba24ad9f527648d3a0f68bde76f80362c6887249c925612d9c2a03f828a0bd92a2002873e0cd909e2a885b2463904a46f817a3b397564a6929225082c6225874516cc3da7648bde6e892b6) (ReplayFast.packedGroup 6 0x626842e3c04073146806618c84a60b4406714698e218c9a32019843211582d258b40670199a2668c98e22ec973601c80aa58b81ca02888360f840ab146863202a84760b4c612064c6327ac801102ad8e268c8bb25cd8072790406768c851a18c806658b885e1278e8a613406718c973607298e21158bb204d851a61387b202a995211c861601940ab01c9759023c3ca5ea973633f9a2e07488f61a3962e02a9a3219d808e689402700991a9023c08e18c958e12782d200991aa10f9952558886640440ab1a3962e5ea973668b81d223d807204d8ef265480aa16981923a48e821829a2622d8161182c60a572468f5ea9a2e23d9736074813633f86da68c868e5ea973668b81d218c9a2619291f222d9a9e47e468f68b958e2f586e210c843a6548c1e6c0991a1a2868e007860a21393ed1b8d7aa563866e03299511b6cbb22ff845620e90211b4c83222d96a67dd45cb0f28ca23049b4a15a859e172469f02a85a62d5466f02a85a652c4633613860f0e88011003c5765c885ea00397ba3ce460b6af8011179da3210c8c0a01a83b66898f0e3c58fea20786563118baa68f45cf110845a65493f268c45bf0628011159de1a2bf9b921f69d19086cdd208645571978efa325874e152c65e3be8dfa14fc29623a45374dea0ca00d84d20e7877a76f855500cc53614f803210d453f38083f2146854a17686520f489f66cb413300487220e1403338083f214f851a7bc8e020fc853e14681c635d8ca222a8caa183880a00c813203f854a21d89e61768bda16f840e17985ce57896ca64c8ba6649454b380810514fc6c6136453713d82ae12184d9142c0964fb435f0d79d49138c96603644c704e805e25c84c5114c0860fc439b10e99650e4c53e12384d9092ca2a75b42432bf8451084cc96092408302087a214d850a5bb419f15982125f9408706780360218392182419f0679c5e0599cc218c94ae499945a0218dca2b58abe0048dee37a9a461b8832e68186a209042a319f82c9067dcc205980da65686320e695ee7178ad62af92660e18e3e067933213886c627982a20fa8b3e1b298590a8e0e2616943a0cb419f73081666569c5e2b58abe82582a20de819d0a8c1667309c5e65686321b189e62b58abe036a096732985a38f839a57b8ade2b38ac635d83ea03786a203f82866f68826250854a17882a2848463371786071969cb5111dd420919cb50e6dc5e2af8d762f4839a6f843931549c5d021dc5e0599cc218180362b58abe0e4832a0cb82d6091801202192660e184e2036819a6f084020c28c490e4c16618180120219cc21e784e25029c5e3728036656863236586c672d86523be8cc211143875ff9471021dc5e2b58abe63c940a7178dca0599cc2181803665686322b58ace2af8c9a35d83920ca832e27ca0961288a8e312821e081808665b83850e4d40a7178dca0599cc2181803665686322b58ace2af92660cb8efa61f839225080861a785990e4dc5e2b58abe181832e091832a0599cc200d8012499866e0c2839227c86d237a8df21b69d4257b46db49f930a71194951b4d4a651793124a1949e0bd827e3b3875e1a8942919bd40a1818efa7178ad62af832e37281667308036656863219b970e098862e26b869f19682c919bd40a499987e7178dca0599cc2181803665686322b38086731866d18ccbce18c408724c808618b466f0599cc2181803643a86471b189e5181dc5e5028c9a73081660ce8605182d40a49986460ab46071af8d7614b90f62a5940a2049c5e326874e0b28abe5078ad62b39eca1bd86c61a89ca627986060878615181cefa1818b1d17ec9be2c287090f7c0360f7876a182450766385065c4422f08b8759148c52261398361479699148c5fa14d852117ed832149968d12bc4ae036459f2de86850adc2860ad44bb0e884ba2c0832a7968aca2b5859e1949fe5171c73e38c8741167d99675e851912ecb020e8832a2b59fe6174859e12e8b720f083ca2e382ae339865a6e4459f0e89eed12ed8122c083a20ca9fe60e39eea6f385fa7f5865219681661b684ba0ab859e61d44bb6049bce05986da0e88b026e585d20ca8ad67da98ca7f7441710584b914acc8a180451336596b913ec89a22541b328f81b1138c79600444cb72d901d128c65a36c445379e877d062c7ba062851a06280361e987b21f886b60ab845228a8d8a2d29aba26384d1062c3a608e80360629b962be8b427c78a2228a84a22f984ca38b864612a44cb00d87a606ac70a3be418b08e80360598bde06a907a2038afa2d08a2a1ad9f1e78680367018872349818906ac03645187aa06a83121c644a309283123738e21114db5e00d864623841676de81667378c490b6cd0e1884167059851214641670b68a8635d90f605984e27a797b634a869d0b6ca8605984ca13e82da14499961148c96128445332597b636e845273044cb2af84ca7524513195816513ec166195957a2a1816632282da13e8d465ed44fb66584a319690090b6ca86)))) (q (q (q (ReplayFast.packedGroup 6 0xfa80760499cce3fe8ffe0c181be3ec9c8a7008aae05d88c20e39cf61aa80f901dc0260fc9d4a58284521e1802e2a597b61b5802600494ae37b999e212980d01cc02603684521cf83f2004817a1e091be3b68a6609d819a16d86d6279402f009960a03f93ea343930e03683f265680720fa83ae77583062a5949a099802d01cc0265828d0e342801252b8dee37a83f2656862224e862e1b1999e4d7884a65d997a08782168438be62c7406f00994920fb9dd1016c0260fc805a36b995a1b1806e5ed8bce14b854601c8dd26d6868501cc0260fc805a36b97b61a884520fe878d01bc0260fc805a36b80721dd9eee01b40730098fce0fc805a36b87767bb80766d480260fc86a203f86c6279807211440770098fce0fc86a203f86c627984522f5807332a90fa103980260388be5a0406f7b29bde2398bd6216405f00983f2016801237a95461b186a227980fe10a98161038ca9016c0260fc8d760b29be236c8a961b186a203f80262798012036812657b8ade0a1805a1788e3e030895220992163f394ea7bb9d5d016c0262b794ae5218dea11fa0ae61c8eba20b92f500dd40e4cb818e539402701b80721ec805a1468c9608e818a00d8012009837e0c18b160cb85566f590422158dea1e486be0174073062841e009404f796804d01bc05a00d84aa016888901acb663204067152a011017d50a1f79335016c05a1ee80267db80361ee8026016944e08680260c7863e1ea84c9016c18a1dc8025013c14e20a402b2c592160c29331009c0265eb802a0098be608e88ae00d80121ad863e195865220685da011805a20a84fa1ed86c213a8d1637a8f99009c04e0098ef9013c0361c78029009c02a00d871e1ad84b2036837e0e78396004802a08e8036009872a013402700a823a00987ae02180120df839e0e585ba00d93322a885361ef921a4cd80de01782a9013c1264c1804e47a402b00d86b600a80361ec97ae0ea405f83a815a07e402b13d866a146402705b8c06002c01a00282ad007c89e7eb401b00787c22c4867a3be8dba38184da196869a7988019007c7c210d8ef9006c78e1d08415003cdba0034017174832e0ff829a27587e62a6400f15990a9001c0f22f988ea08440030018012000863206291ed001c00e38e80060008632484400f0048b0200086327469215001c1660044003004800667680025ea81ce5cd400300083826134003003800268e863270c400f001800e676400701c80060009a3a00597aa01d973618c81e668b861255784be0ab40175cd81ca001c0aa58b400318c8066000801a0058006118807218540170068002019863200584620b44017006800218c99da005858215b857e20597aa66c83de685401b654806e676800615d801718c91d9001d9da001800f68b81ea5cd40030019a2e01986325cd801600081e6046962d000c0160198632563800e58b808a000995211a84224049b422a4829e7de4003019800e58b801a18c800214e848a66c858e46940035cd801a676857617a8f3a3cd8f063a0988a0008c01003d7360019a2e00680660178026654801e67686a6003881e20c88ae3c59a25007c06614e801e66c40270058006006806633f863200999da14e84626d099b2469998630c859600a878a6854027005863216e84f667d91da15f9a160d5984d005d7360019a2e006806633f86325ea813623d81d21a79952005962e028813e66c853a676858278d8e9664f40170f0808a11a8025001c00658b806e6769eba001962e01b99da006806602784961199a32654806a15d890a6898f023c28e823aa8e76179973622b86520178ea605897d220780160958eb1027c01a18c91b1001c07201b84f601b99da0068066027973602d9952303813a5ea90ca07381363c08e82001413b18c811b02b83d102dc0665cd808a01b99da0068632563846a02d8422404846e2a4881e2179a326898bae6298fea3d08cbe5ea816a0a49561027c066124806e18c85d6676407718c843501bc066121806d001c006019406f61388fe0e9401f00683ba04e9735001c15e001807622b9766689401b0ed8066007962e02281925ea99da5cd81ce10c86320dc865218f97d268082360ef806e073909204d8c7a3a18eae006825202782b204643d31e6984d0dcc65610c863219485da0f489fa481401f67684f610c806633f845a1109a326548bda30790fa5af86520dc84061c0801e38c99bd0dcda1610c868a064806633f803618f84ca72d8372171419310c819258b83b617399d90edc06610c86325eb86110b4c5be185419310c806618c808a7d9808f6f38011019d8e201982d210c808e58b851a06483a5023c456113843a02342d3146984e0b4863223f84350b4c6320b48bee68c42d300d82d258b98e23758ee66cd806618c86120ed847265443b70ed85a244343a718c86110b4c5be02ac6321278611023d9da68c8f1a654407300483a661340675ea98e25cd851a0ab808e019807258b85be18c8436184a0ba10c9952) (ReplayFast.packedGroup 6 0x21c02600b8b1a36e8e060f68bde036805e44785421808dde004873a3de8f7e1ac92a634e862e01d8e460fb94924c38a624014077009802e2c68dba3818d3a69d80da4478d1e0f68bde0be83660dd807618b81b62288246750949901dd57a3889b32180406f009802e36e8b1a3818d1e036807601b869501dda7600b407300994a901bc02e6e880da390802e36e94d65308b1a3818d1e135901a53d405f6e8802d015c026136402f00b90e2016402f0098fce01784e20fa80560fc8d76114995a0de802e036894a2578e3e53a85e201b9cae36c82a231686a2752862e1e38d0a167405f00983f21b2805d018c026061405f009802e15e80563f383f2114801201887861e2838603f8caa1c989f202d9b860a18aea0178d1e01b900e0918e1226a8076279924a1848315017c02601583f235d8db2016805e0de807101bc0260fc8d4e34c8056656808618b806e01c40d31a880a9018c0263f380560fc97b600b806203640c30878519018c0260fc8d76114873e65680122b88e3e066917a45c84022999cce09f8ffa4009ab206f8ebe0d1833e69a82ba02882ee0bc83860188caa53f8e4a1538f6e53a8d0a3438736188803102ac0261e3405f00983f2036805e27c95ed017c02600b80da15e8fce2b883f2369805a01597b600c8c3a1148076017924633f89e61cf8a4e6158ffa40081be3ca8f1203080aa0c780d21b7960a1e18caa03f840221291be65c85ae11784c65b440d300980da114873e0fc83861b286a204980fe7609a6a0fa8e1210040c300980da38f83f20c182fa0e184026db86ca1a8a04102ac0260fc89ca00b80565ed805e01d8fce63c80aa2f589de0cb40ab00983f203698564008fa62938c3a1149246279809e17887ce211839a63f409f0098c5a0ab851a1728611017c0260fc80566569d4a2af8ad6017867e369908279a855200983f201597b63f38012036802e17895ee07f87ce41598fe0f99a51017c0260fc8d76752805636c8d1e00b89f20179b8501dc026041405700983f235d8fce2a38a7a01d960a32a94fe03f805626885ee3059e8a1fa80260fc84521b19246279840e5b4997222f9965015c026015845201d960a0fc8d7653f8d0a6568d0e188826e1b1999e27985de1e18a262888dae01682ce02780aa2f9819e43a405700983f235d807653f8d0a6568d0e188826e1b185de1148a8e28989420a988a6016809e2f980561989e621bf8aba3be82e624c405700980760fc83065828d7653f999e3748a2e2898a2265682460c7805632780d203580da00983f229e8a8e2a58fce00495ee0668842178802d027c0260fc80766568d7653f8d0a3438622030826e1778a7a2a380320278976798923e2fd40c30098dae0fc40873538d3218b9d4a2b3863501dc0260fc8a8e02185ee01d82a5021c0260fc8a8e29e80de0218d763f3801203080fa7a28be62f38d4e1b186a2279811a03a8dea6429a5610f845665d995e593411b63f9a4a10f8456659995e58e40c300983f22a38a963f3801237b802e02d86c61a889e603f80da03085e103ec0260fc8a8e29e80de0218fce0049a4e03a8dea36a9a5903ac0260fc8a7a2a3948a6e187ce17840df2fc9d721fa923e1fb86622da86a218e40b761692b102ac0260fc8a8e2688d762889ce200983f22a389a235d94fe3438d0a1148786582a0da656826e188862e1b189e6667809e8438be601682de0878b1d027c026114803221489761bf86620c78059021c0260fc8a8e268a0da01dca2e114906601d406f00983f235d845275294fe01b8a2618a80262c181a601dc6a21e3406f00983f275297b62b58abe03a806d01cc0260fc845265689aa26c807201d9d4901cc0260fc86ca01c407700988062af8ad60a88b061b293c501cc0260fc8d76114995a3428d0e1888db2316805a17783ae0d489c6809406f72d8652146402f01da0e2009807601c802e3f3806e516802633f949222480da2b894ae0fc808627c8a8e0ec834a521406f00981261148072386802e0fc8d763f3960a1e18caa03f930e0a1806d021c0260fc89f20ec89ba049801252b8de2114873e656808609c930d021cd766b18e120c28b863058056128819615a815501dc02601c802e0fb949200494ae37b83f235d84520fa89aa4fa8c160609e8a5ec924261b4073009802e0fb801252b8dea0fc9d4a27c83b2017c446036402f00980da0fc8fce656802e7528abe2b589f282583b20179cb6091825a415838a521405f00980120fc802e27c83b27528ad62b38abe52b8dea11485b224d86ca00980da3cc9cbe0c9402f0098fce0368ae20fc845238693ea01783ea17c802e51689f20ec8a4e440930e1b2878a04980fe7608645017c0260fc86a20098d0e3428452386801252b8dee37a80da3f383f2656805e00b895e5219cae2a3999e21297b61889979017c0263438d0a11494ae0fc995a1e386220de805d00bc0260fc9d4a4fa8cfe00494ae37b8fce0368ae2114873e582878600b80fe4c38072)) (q (ReplayFast.packedGroup 6 0x47860e08c41431748011047c08e2f38c967a5899a006408f018814e00481720478992007808e054411f018814e05081d605c811e13d814614880122cc81f5047c11e01881d62088ef9047c0620538142047941d050d586078952d047cbe60189e96323886e075801263d8afe6e49b321558d46050811e3199ff6749834e06e411f004806205381d605c811e6f383222cd81520079b7206c8885054c0e2049414f0758172581951a566814e14584f200095d257f8c9605182e206381521db418f2319eae393418b3f9801d061d5ba6128836610416f4189605053d606149959904ad7a620d979d033c882033801d042c53e3be4063053812a018908e042414f04a814e484412b6e88061042c12a056406301892126fd810905aca82007412b6e59d8a2f792d604a816a042412b36e8e2255e812a376860105adbce04992d6466827e4768dba2c08e1e05a8a823f99a92512920247f8942774416b47692d64669bce0499212007816a47a80aa81f869a46c416b0078cfe6f381264b5919a09f9b967628bde29b960a03f8d6605b816a480416f2aa9b9d05ada6218b41630ba87f5057c72212d85c2660415b7629b962f79c0614a9aed009c0260e441570099281053c0261444053009805104fc026166413b009848104cc026430412b009982d046c026447410f0098435042c02647b4107009949103ec02652b40eb00993e9037c0264c340d30099499030c76220d84f901ec762566960657f858658c405f009948d010cdba7719fd1007c062530805e007931600692d6030401f006801e531805e05998f9007c02600794620bd805e1d2833636e8b1a00681666f39b9676294c20498d1e4ed964a44f827e6e680d63b58ff23d7804203f8d6604a918219c840a0d6844a4d897e216e87d21c886ea01e84be137878e62840430079462017801a6f381261d282f605994c244f82467f991f6010869a4d840c338e94c5007c01a00780760179ffe4c591f605993f653080b701b8ed63af9e5e027c246624401f007801901dc11e006406f1d59d9d018c166006405f0099485016c2860424033674960620c99cd00bd62222f959900ac02612e401f6f38125006c02600b801e0fc802a016801900ac02600c801e0fc802e36e8f727158cca00a86025779c062c488b21fc871e346870617e82c201782961368436109883e0879d31017c02600783f200b805b36e8b126724033009801e0fc8dba6d6802e7158cca2c48e061a4802b00983c20f28019007c026007802a0168d4e2f38031016c02600a801e0178d76656802e004852e00c8d320168132018872a011405b2c5830637494fe6d6856a1b385f61938501011c026516402b009805e35d801e114802e2c5802a00c8db214b86c62888be613681a900ac02e017801e353852e0098b1635d86ca0db865a011832e72d861e2b49c4a75288ee3ac8571007c026007805e114802e43982fa49e80d1007c02a017805a009824600a805e656802e0b5809e01d801e27a83b24a2806d007c02600b805e656802a027801e02d409f0b282a23189d4a194809e0b28c520a886ba1908d7101dc076007c026017831a00b8b1600a84526568a324ce8c1a037801e0988bda7d180c2192401f4ce8c1a28c8b1635d865217f86fa846801e1048ef9037cbd619485fe8468e6e14640770b5824600a807602dc9f20098096017831a00b802a35d84523ac850a1fd8db22d88262288851a0b9835e7658b060434077017802e27a9b864a28076021ce3e0364077009802e11480b601d867a1e283ea03f9de63af90020369aa6615407702d80da00984521cf807610092d251f406f00983b252b802600b801237c8dea2768fde2ed806e0eb9bb21669d42036406f009845200b867a1e283ea2d680fe75094820ad927d018c02601794ad00ac02a1819d4900ac0260178452386802e02182623478d7665680da03794ae01b947e27c8d3257b862e2b78a4e53a8caa00a818e0bd89020d089423b48c4e1f2402b00980da00b8b16100802a19e80622569cbe187406f00980da00b87c601b40df009805e00b8086151995a0b680260368e3e00b805e11480ea10086a203740eb00980da00b8d1e017867a0be84ae43989f20919d420ec40df0098336156878d021c026017845200b80861968b160c890e672d8aca2b488e67528d1a08784f5021c02600b8b1602186ca1874087009865e312851901dc02600b806f1568401017c02e21e802e7b38d4648e86c623687fa1c7800900bc0da009807601b802e0048e4203a80de01794d645a9c7e2c680860f682fa2b880fe3819c7a1ac8c8a09396ba2599a7634ea0961a4837618b90be304812626a88820a19f2d03acdba00b40df0379ea200b40df01d802e0d88b1a381802601d8e4245a802e0f6801202186b22f794d634e862e4a9854e5394087139872251e4077009802e2c680da36e83da3818bde347805e69d822201d8072526930e0218aa27a69fde03f8a1a0c8828a7c98125) (ReplayFast.packedGroup 6 0x683fe0c880ba02b81022cd902a0108c8a009404300b8efa2f981ae1804033130850614784ee5bb402300b80021bb8065002c02e00240076f38019000c02e000806614640030008016001871642e987a38040070069a9200680020059b96197802221a8d49000c03202480060008d46236400700b801a00c809a13d8be60059e967a68dc23818d4600183f62a0870e133888500cc02e13d8be600584061b180027a58dc267240070138031000c02e00680021d884f63329a92007800601584fa20d804208b40070069a926af8eb200140670058109015cbe22339e95013c0020078f161c580c100ccbe61c59e96070822d00bc10e003c00e00640273329ad5003c3a200340233568eb1005cafe0064013261801d002c0666f540070a696922c582fe1979031000c09600880060008012009802e5da81ca04d8062013803203386f22f38016620800a158866e10c80f5005c006025802e635802201380321bc8832007801200080ce009976a0728062005808e413403300b8006013801200880265da81ca0188032005404f0048022009800600b976a0728062005804e000402f005810e000802e005804f015821e32588ba50788d2013405700980c500bc01600b801200880260018116072806213f80966698bca45980161b486f200cc21e599402700080165f38012001810e0819665004c096005801259880263c68031009c0160049662025802600cc0ce083810d009c02200196aa5b3843a0298002005801259897ce5b880965ca8bca45980265ce8c0e1638e5d009cbce7a683120438c126b398c9004c01600481c6043400b7a6800a0c44013005806200c802200180965ca80024598016033972e20c801e2f380a205d952e01580ca10c8c625b380ee01f8e726449739000c02202580064598016000802600480ce11e912620c8f9e39e806a01e81da15780a200b80ed01ecf1a015810e5b3843207180a603b406b00091263e78e7a20c8532079806a1578f1a015988210c8ea501acbba00b86d1004c01200180f20ab4033087968d00bc43201540275ca8532635400700b809600580da001811e033400700b800600880965ca813e5cc883601e801d001c02e00980220058006020848e134813e0058096008802600b8006020806a12384d200c808f2a3808e004403300c801101ac48e1348be631c806a064833a351849a083821e5d7408302580160338082036820e04a40832f9801e04381c608389965e797a65dd9da27a6836a0cc9781001c02200b8be6009809600581ca018800604b80ce087808200789967a697fa05085a616299b5050c1ca0f593cd020c016018809602080cd04bc022072806200b812e04fc0162f9848e01e814e064412f00b80220728062005811f12380f700485aa2a1808d001c02e3938146001402f00b8011020c21e061402f020802e02580ce03cc016043821e0c04083005848e13480960049cde00cc48e31c92ae2678a823d4402f005802e12384d22f68032087880100cc01600b848e1348096008800203c808220c8032007402f0258016033802e04340f35ca850e669402f0879431009c0161188055008c0da008a0f61cc8096005802e00980cd008c02232580f203d885503cc022005809603380da08780f103dd51a05188e903cc0160049e1a5079f8203d9b91036c10e005402f08795b9008c016566800214c95d2025802e58880122ac80da1238bda1348406077802202494ce09095ae27396367379ca1036c012025800200b8016033962a03684d2077899e087a02e6dd94d5036c002005959a14c84865744097005810e03680961838321036c0da00c81421fb40db1839559031c60e08940bf221801d023d85e512941d00cdc220044017004801602384f60e88301005c0f23be801602f9e2e02f801e03c803208b816e066883604b40bf005807a0234033005808e00c807b267801100cc08e03c80163be8be600c81c2054403303c8efa00c8be601e9b4a753407b03c84963be4033005808e053941d005c0f23be808e08a811e01e80320528eb200589f21cb401723284c233280be3be8eb209a88d606b9c3629e89e200540bf3be8eb2007809a2f9804a06b81a202f80c60589f9229c813e7ab989605793c2036414b00c807a2358172023403303c807a0238efa00c830e0044033023807a03c8032063801d01ec07a50740331308032066883204bd59a13c95fd01ec11e22380f2130812e052801e00c819610c807a20c819b5ca84f26694197052811e03c8efa2f9819321b8c6d052c08e05c81472bf801104bc0f23be8f1673e8bf1047c08e08a80f23be8be601281ae033809a0478f162fc824a29d8e5a04b81460648eca08f825e0528cc5064c11e50741472af8c8e18982c5047c0ce03c8efa02388d600481726af8eb103cc08e325811e06480ce08a8be20519e96084882a2329eae03c8b4d064cc9602380122669e961d1941d063cb1205cdeda00441537a5814f2668011047c08e))) (q (q (ReplayFast.packedGroup 5 0x19bce2c081261e08ed63af9a5e50b816a0918b3a004810600c9e62011402700a80fe0598072001802603a87666f3812600b87820118ed63af809e50b40272be80260078b4500bcafa69a8ed63af9a5e05a800a2ce402b00a800203e80065828046008802e6f38155008cb020078b422d1907a05a802200980d20418202017402f00a960a011800203e800600b8106255816a00c805e0029a8d00ccdb6044402f001816600a807229b960a01182f6000813205ea0462c080e2062402b3638166000800600380165439bce2c0812629b827e582947e0bd964a1d289fe038824605a8b3a250801200294ea536817e2249cb674140272668061008c98e018401f0e88061005c0165828e3a03f8166001800e0078782503401f0059bce0498b02059800e0718ed63b68ebe3f0805a0079a923f994d66be94e68018a020279de5005dbce0498166001800e07181ee1c98e3a4b78281003c06200180020069ba66b7a05e2c0816670883a228a801e003950e10694ea53e827a0ca8cfe736400f0068062708801e0e88b02174a05e6b78e3a53994f6535832a08082bd001c0de000933238e932e0598085000c006000806200a8019001c006008811a006815a1cf801604980263b68fc20468afe0038cfe0009d8a09388b201780ea00b817a18b81062539e1d009e0a605e80e9008c01600880fe1d493ca006800202a802a05680620f383c60f290ee444803a05e85925e186ea5e540230068dba0059bce04993ca2bf80027f7802a33f806200c9b9a0088ed62e08ebe0094033059800222c946651e93e205e812201b80e23b6801e3f08a8200f944a51a89427874023006800200a806236e9fde0f6824e05980166f381262bf802e039862e00c944a2a08022841801d00ccdba005801a6f38126000802a00b82f64f2805271083da093816622c8afe2698a82008913e091832e2b28682364402f34e9b95009cfe6697801d008c00276285422bf88b236e801645a94d600386026f3862e049802a539803609f828e01840170069a764c990ae2c6800e33f800276285420938cae22c931a059932e6e58dba03792ea00a806234e86ae18b9b5a3099322060820a224894e787801e3ee8fc62a08fb23138ea23839d1680e400f00086b2746400b264801d000c3da002871e0088002003806200b80163be822e022802600c801a2ce9abe2a08a8a0079d123ac882e13e80b1009cdba00b8efa2f98002022840601281ae0038016381865e) (ReplayFast.packedGroup 2 0x4b480d60388ed63b6824605a8ff23d78fc219c861a2ce8942002801253694ea05f866678781f21ff8cfe04e8d1e4608c3a02f8bea02a8719008c002059801e005950e6f38126003800602d9411007c00200180fa00980222c0801e7968045009c0ea009805e00a80fe059807200080fa)) (q (ReplayFast.packedGroup 1 0x760068b02001801e003802a03f87520a2816600080226f38016049950e45d947e29b964a6e68d66) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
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
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24758 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 Z927 90),(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk49.2.1.2.1.2.2⟩,⟨⟨Z177,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z177,Z177⟩,⟨Z1102,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z2020,(zp false [17,39,51] [] 0 0 (by decide)),Z2020,Z2020⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z385,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨Z1244,(zp false [3,20,39] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,28,31] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1504,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z1504,Z1504⟩,(R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z995,(zp true [26,41,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1859,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z1859,Z1859⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1128,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1128,Z1128⟩,⟨Z2049,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp false [3,39,51] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z1573,Z1573⟩,(R (R (zl 47 1 [46,45,43,63,15] (by decide)) u111 111) u128 128),(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 63 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u92 Z1024 92),(zp true [31,35,47] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1886,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z310,(zp true [59,61] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1158,(zp false [20,57] [40] 1 0 (by decide)),Z1158,Z1158⟩,⟨Z2079,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2079,Z2079⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1392 92),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),(R u92 Z1392 92),(R u92 Z1392 92)⟩,bk107.2.1.2.2.2.1,(zb 5 1 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 Z1611 127),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,bk113.1.1.2.1.1,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,28] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1065,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1065,Z1065⟩,⟨Z1964,(zp false [17,23,53] [] 0 0 (by decide)),Z1964,Z1964⟩,(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨(R Z352 u87 87),(zp true [7,21,47] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1203,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,39,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.2.1.1⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,bk109.1.2.2.1.2,(zb 11 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,47,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk49.1.2.2.2.2.2,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 47 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z953,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z953,Z953⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z185,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),Z185,Z185⟩,⟨Z1106,(zp false [20] [40,46] 1 0 (by decide)),Z1106,Z1106⟩,⟨Z2026,(zp false [18,20,30] [] 0 0 (by decide)),Z2026,Z2026⟩,(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨Z396,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z396,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk43.1.2.2.1.1,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,31,61] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1514 u94 94),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R Z1514 u94 94),(R Z1514 u94 94)⟩,bk109.2.1.2.1.2,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 57 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1002,(zp true [26,59,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1869,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z1869,Z1869⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1144 u70 70),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2054,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp false [3,51,57] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [33,39,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z756,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z756,Z756⟩,⟨Z1578,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1578,Z1578⟩,bk49.1.1.1.2.1,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u92 Z1029 92),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk45.1.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z323,(zp true [7,11,59] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1162,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1162,Z1162⟩,⟨Z2086,(zp false [20,23,51] [] 0 0 (by decide)),Z2086,Z2086⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1403,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),Z1403,Z1403⟩,bk107.2.1.1.2.2.1,(zb 6 1 (by decide))⟩,⟨⟨(R u78 Z814 78),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1625,(zp false [6,23,30] [] 0 0 (by decide)),Z1625,Z1625⟩,bk113.1.2.1.1.2.2,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [21,28] [16] 1 0 (by decide)),Z139,Z139⟩,⟨(R Z1089 u87 87),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1983,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z1983,Z1983⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z357,(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),Z357,Z357⟩,⟨Z1209,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1209,Z1209⟩,⟨Z2176,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨(R u92 Z599 92),(zp true [14,21,47] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1458 92),(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),(R u92 Z1458 92),(R u92 Z1458 92)⟩,bk109.1.2.1.1.2,(zb 14 1 (by decide))⟩,⟨⟨Z883,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨Z1754,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z1754,Z1754⟩,bk113.1.2.2.1.2.1,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z984 u87 87),(zp true [26,28,59] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1840,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z1840,Z1840⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z190,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z190,Z190⟩,⟨Z1110,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1110,Z1110⟩,⟨Z2034,(zp false [18,23,30] [] 0 0 (by decide)),Z2034,Z2034⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z400 u70 70),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1276 u26 26),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1521,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z1521,Z1521⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 59 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1016,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨Z1877,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z1877,Z1877⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨(R Z269 u14 14),(zp true [47,59] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1149,(zp false [20,23] [40] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z2062,(zp false [18,30,57] [] 0 0 (by decide)),Z2062,Z2062⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [11,26,47] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,bk43.2.1.2.2.2.2,(zb 0 4 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1586,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1586,Z1586⟩,bk113.1.1.1.2.1,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1033 92),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z333,(zp true [7,14,61] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1166,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1166,Z1166⟩,⟨(R Z2096 u120 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,bk45.1.2.2.2.1,(zb 7 5 (by decide))⟩,⟨⟨(R u78 Z818 78),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(m.sepC 49 (by decide)),(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Z159,Z159⟩,⟨(R Z1094 u87 87),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1992 u70 70),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z365,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨Z1218,(zp false [3,18,23] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2196,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64)⟩,⟨⟨Z609,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z609,Z609⟩,⟨Z1467,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z1467,Z1467⟩,bk45.2.2.1.1.1,(zb 14 5 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1770,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z1770,Z1770⟩,bk113.1.2.2.2.1,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z989,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1850,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z1850,Z1850⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z194,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z194,Z194⟩,⟨Z1114,(zp false [6,20] [40] 1 0 (by decide)),Z1114,Z1114⟩,⟨(R Z2044 u111 111),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R Z405 u70 70),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1286 90),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R Z1541 u26 26),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z1541 u26 26),(R Z1541 u26 26)⟩,(zu 47 1 [45,39,15] (by decide)),(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u92 Z1020 92),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1881,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z1881,Z1881⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1154,(zp false [20,39] [40] 1 0 (by decide)),Z1154,Z1154⟩,⟨(R Z2074 u56 56),(zp false [18,39,53] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1383 u28 28),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,bk107.2.1.2.1.2.2,(zb 3 0 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1602 127),(zp false [6,17,53] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,bk113.1.1.1.1.2.1,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1042,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1955,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z1955,Z1955⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z348,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z348,Z348⟩,⟨Z1172,(zp false [3,9,39] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R Z2101 u120 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z565,(zp true [11,47,61] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u92 Z1449 92),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 9 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1668 92),(zp false [6,39,53] [] 0 0 (by decide)),(R u92 Z1668 92),(R u92 Z1668 92)⟩,bk49.1.2.1.2.1,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),Z166,Z166⟩,⟨Z1098,(zp true [41,47,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1996,(zp false [17,30,39] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R Z377 u16 16),(zp true [7,35,37] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),(zp false [3,18,51] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2204,(zp false [23,33,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,26,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1477,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z1477,Z1477⟩,bk45.2.1.2.1.2.1,(zb 17 3 (by decide))⟩,⟨⟨Z922,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z922,Z922⟩,⟨Z1780,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z1780,Z1780⟩,bk113.1.2.1.2.1,(zb 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 47 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z932,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z932,Z932⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk49.2.1.2.1.1⟩,⟨⟨Z179,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z179,Z179⟩,⟨Z1103,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1103,Z1103⟩,⟨Z2021,(zp false [17,39,53] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z387,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1249 u87 87) u120 120),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk43.2.1.1.1.1,(zp false [24,53,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z1506,Z1506⟩,bk109.2.1.2.2.1,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 54 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z996,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1863,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z1863,Z1863⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1134,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1134,Z1134⟩,⟨Z2050,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨Z459,(zp true [11,21,59] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp false [3,39,53] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [30,53,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u63 63) 64)⟩,⟨⟨(R Z749 u16 16),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1574,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z1574,Z1574⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u111 111) u128 128),(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 Z1026 92),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1887,(zp false [17,18,30] [] 0 0 (by decide)),Z1887,Z1887⟩,bk49.2.2.1.2.1⟩,⟨⟨Z314,(zp true [7,11,37] [] 0 0 (by decide)),Z314,Z314⟩,⟨Z1159,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1159,Z1159⟩,⟨Z2080,(zp false [20,23,30] [] 0 0 (by decide)),Z2080,Z2080⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,31,61] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1393 92),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),(R u92 Z1393 92),(R u92 Z1393 92)⟩,bk107.2.1.2.2.2.2,(zb 5 2 (by decide))⟩,⟨⟨Z809,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨(R u127 Z1614 127),(zp false [6,20,30] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,bk113.1.2.1.1.1,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1067,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1067,Z1067⟩,⟨Z1972,(zp false [17,23,57] [] 0 0 (by decide)),Z1972,Z1972⟩,(R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56)⟩,⟨⟨Z353,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z353,Z353⟩,⟨Z1204,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,53,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z593,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z593,Z593⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,bk109.1.2.2.1.1,(zb 11 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk49.1.2.2.2.2.1,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 48 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z959,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.1.2.2.1⟩,⟨⟨Z186,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z186,Z186⟩,⟨Z1107,(zp false [3,20] [40] 1 0 (by decide)),Z1107,Z1107⟩,⟨Z2028,(zp false [18,20,33] [] 0 0 (by decide)),Z2028,Z2028⟩,bk49.2.2.2.1.1⟩,⟨⟨Z397,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R Z1253 u120 120),(zp false [3,24,39] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 109),(zb 20 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 57 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(zp true [28,31,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1870,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Z1870,Z1870⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1145 u70 70) u94 94),(zp false [17,53] [40] 1 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2056,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [39,51,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z758,(zp true [19,26,59] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1580,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z1580,Z1580⟩,bk49.1.1.2.1.2.1,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [31,41,47] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk109.1.1.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.1.1⟩,⟨⟨Z328,(zp true [7,11,61] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1163,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1163,Z1163⟩,⟨Z2088,(zp false [20,23,53] [] 0 0 (by decide)),Z2088,Z2088⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,37,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 (R u90 Z1440 90) 92),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,bk107.2.2.1.1.1,(zb 6 4 (by decide))⟩,⟨⟨(R u78 Z815 78),(zp true [21,26,47] [] 0 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u64 Z1629 64),(zp false [6,24,30] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,bk113.1.2.1.1.2.1,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [21,28] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R Z1090 u87 87),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z1986,Z1986⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z359,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z359,Z359⟩,⟨Z1212,(zp false [3,17,33] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2177,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u92 Z603 92),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1459 92),(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),(R u92 Z1459 92),(R u92 Z1459 92)⟩,bk109.2.1.2.1.1,(zb 14 2 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1756,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,bk113.1.2.1.2.2.2,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z985 u87 87),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,bk113.2.1.1.2.1⟩,⟨⟨Z191,(zp true [31,59] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1111,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1111,Z1111⟩,⟨Z2038,(zp false [18,23,33] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R Z401 u70 70),(zp true [11,14,59] [] 0 0 (by decide)),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1279 u26 26),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1523,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z1523,Z1523⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u92 Z1017 92),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1878,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z1878,Z1878⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z270,(zp true [47,61] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1150,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1150,Z1150⟩,⟨Z2064,(zp false [18,33,39] [] 0 0 (by decide)),Z2064,Z2064⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1371,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z1371,Z1371⟩,bk43.2.1.2.2.1.2,(m.conC 4 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1589,(zp false [6,17,18] [] 0 0 (by decide)),Z1589,Z1589⟩,bk113.1.1.1.2.2.1,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,61] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1034,(zp true [31,47,61] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z335,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z335,Z335⟩,⟨Z1167,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1167,Z1167⟩,⟨(R Z2098 u120 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1446 92),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u92 Z1446 92),(R u92 Z1446 92)⟩,bk45.1.2.2.1.2.2,(zb 9 0 (by decide))⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u92 Z1656 92),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u92 Z1656 92),(R u92 Z1656 92)⟩,bk49.1.2.1.2.2.2,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z161,Z161⟩,⟨Z1095,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1993 u70 70),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨Z366,(zp true [7,26,59] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R Z1223 u56 56),(zp false [3,18,24] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2201,(zp false [23,30,39] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R u92 Z610 92),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1468,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z1468,Z1468⟩,bk45.2.2.1.1.2.2,(zb 17 0 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1775,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,bk113.1.2.2.1.2.2,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z990,(zp true [26,37,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1853,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1115,(zp false [6,23] [40] 1 0 (by decide)),Z1115,Z1115⟩,⟨(R Z2046 u111 111),(zp false [18,23,57] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,19,61] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1287 90),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨Z724,(zp true [14,59,61] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(zu 47 1 [43,39,15] (by decide)),(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1021,(zp true [28,47,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1882,(zp false [17,18,20] [] 0 0 (by decide)),Z1882,Z1882⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z300,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),Z300,Z300⟩,⟨Z1155,(zp false [20,51] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨(R Z2075 u56 56),(zp false [18,39,57] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨(R u90 Z505 90),(zp true [11,28,59] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1385 u28 28),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,bk107.2.1.2.1.2.1,(zb 3 4 (by decide))⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1604,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1604,Z1604⟩,bk113.1.1.2.1.2.2,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,61] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1044,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1044,Z1044⟩,⟨Z1956,(zp false [17,23,30] [] 0 0 (by decide)),Z1956,Z1956⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨(R Z349 u87 87),(zp true [7,19,59] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1173,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1173,Z1173⟩,⟨Z2102,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2102,Z2102⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,bk109.1.2.2.2.2.1,(zb 11 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [9,17,39] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,bk49.1.2.2.2.1,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [26,28] [16] 1 0 (by decide)),Z167,Z167⟩,⟨Z1099,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1099,Z1099⟩,⟨Z2006,(zp false [17,30,51] [] 0 0 (by decide)),Z2006,Z2006⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1238,(zp false [3,18,57] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2205,(zp false [23,39,51] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1489,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1489,Z1489⟩,bk109.2.2.1.1.1,(zb 17 4 (by decide))⟩,⟨⟨(R u90 Z923 90),(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1781,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z936,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z936,Z936⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z180,(zp true [28,31] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1104,(zp true [47,59,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2022,(zp false [17,39,57] [] 0 0 (by decide)),Z2022,Z2022⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨Z388,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z388,Z388⟩,⟨(R (R Z1250 u87 87) u120 120),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,31,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1507,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z1507,Z1507⟩,bk109.2.1.2.2.2.1,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 9 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z999,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨Z1864,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z1864,Z1864⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1142 u70 70) u94 94),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2051,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z463,(zp true [11,21,61] [] 0 0 (by decide)),Z463,Z463⟩,⟨(R u90 Z1341 90),(zp false [3,39,54] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [33,39,51] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 0 0 (by decide))⟩,⟨⟨Z750,(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),Z750,Z750⟩,⟨Z1575,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z1575,Z1575⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u111 111) u128 128),(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1027,(zp true [31,35,61] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1888,(zp false [17,18,33] [] 0 0 (by decide)),Z1888,Z1888⟩,bk113.2.2.1.2.1⟩,⟨⟨Z317,(zp true [7,11,47] [] 0 0 (by decide)),Z317,Z317⟩,⟨Z1160,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1160,Z1160⟩,⟨Z2082,(zp false [20,23,33] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,35,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),(R u92 Z1394 92),(R u92 Z1394 92)⟩,bk107.2.1.2.2.1.2,(zb 5 4 (by decide))⟩,⟨⟨Z811,(zp true [19,59,61] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u127 Z1617 127),(zp false [6,20,39] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,bk113.1.1.2.2.2.2,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1076,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1975,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z1975,Z1975⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z354,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z354,Z354⟩,⟨Z1206,(zp false [3,17,18] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2155,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨Z596,(zp true [14,19,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u92 (R u90 Z1455 90) 92),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,bk109.1.2.1.2.2.1,(zb 11 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1731,(zp false [9,23,53] [] 0 0 (by decide)),Z1731,Z1731⟩,bk49.1.2.1.1.2.2,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(zp true [26,28,31] [] 0 0 (by decide)),Z971,Z971⟩,⟨bk107.1.2.1.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z188,(zp true [31,47] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1108,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1108,Z1108⟩,⟨Z2029,(zp false [18,20,51] [] 0 0 (by decide)),Z2029,Z2029⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z398,(zp true [7,59,61] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1254,(zp false [3,24,51] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨(R u78 Z698 78),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1516 u94 94),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109),(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 2 (by decide)),Z35,Z35⟩,⟨Z1008,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨Z1875,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z263,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),Z263,Z263⟩,⟨(R (R Z1146 u70 70) u94 94),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2058,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk43.2.1.2.1.1,(zp false [39,53,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z764,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z764,Z764⟩,⟨Z1583,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1583,Z1583⟩,bk49.1.1.2.2.2.2,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1031,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨bk109.1.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.2.1.1⟩,⟨⟨Z330,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z330,Z330⟩,⟨Z1164,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z1164,Z1164⟩,⟨Z2090,(zp false [20,23,57] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,(zl 43 1 [41,47,35,59,11] (by decide)),(zb 7 0 (by decide))⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u64 Z1634 64),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk113.1.1.1.1.1,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z155,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Z155,Z155⟩,⟨(R Z1091 u87 87),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1990,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z1990,Z1990⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z360,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z360,Z360⟩,⟨Z1213,(zp false [3,17,39] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2178,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u92 Z605 92),(zp true [14,21,61] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1464 92),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u111 111),(zb 14 3 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1768,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,bk113.1.2.1.2.2.1,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z986,(zp true [26,31,61] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1847,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z1847,Z1847⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z192,(zp true [31,61] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1112,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1112,Z1112⟩,⟨Z2041,(zp false [18,23,39] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R Z402 u70 70),(zp true [11,14,61] [] 0 0 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1281 90),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1528,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z1528,Z1528⟩,(m.sepC 47 (by decide)),(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 8 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1018,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1879,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1151,(zp false [20,30] [40] 1 0 (by decide)),Z1151,Z1151⟩,⟨Z2067,(zp false [18,33,51] [] 0 0 (by decide)),Z2067,Z2067⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R u90 Z501 90),(zp true [11,26,59] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1381 u28 28),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R Z1381 u28 28),(R Z1381 u28 28)⟩,bk43.2.1.1.2.2.1,(m.conC 5 (by decide))⟩,⟨⟨(R Z774 u111 111),(zp true [19,37,59] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1599,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1599,Z1599⟩,bk113.1.1.1.2.2.2,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1035 92),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1939,(zp false [17,20,53] [] 0 0 (by decide)),Z1939,Z1939⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z341,(zp true [7,19,38] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1168,(zp false [3,6,39] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z2099 u120 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1447 92),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,bk45.1.2.2.1.1,(zb 9 1 (by decide))⟩,⟨⟨Z821,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨(R u92 Z1657 92),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u92 Z1657 92),(R u92 Z1657 92)⟩,bk49.1.2.2.1.1,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z162,Z162⟩,⟨Z1096,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1994 u70 70),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z369,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z369,Z369⟩,⟨(R Z1224 u56 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2202,(zp false [23,30,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨Z618,(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z618,Z618⟩,⟨Z1471,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z1471,Z1471⟩,bk45.2.1.2.2.1,(zb 17 1 (by decide))⟩,⟨⟨(R u90 Z920 90),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1778,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,bk113.2.1.1.1.1,(zb 42 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z992,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1856,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,(m.sepC 51 (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1122,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1122,Z1122⟩,⟨(R Z2047 u111 111),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,21,41] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1306,(zp false [3,33,39] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u111 111) u128 128),(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 7 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1022,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1022,Z1022⟩,⟨Z1884,(zp false [17,18,23] [] 0 0 (by decide)),Z1884,Z1884⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z308,(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120),Z308,Z308⟩,⟨Z1156,(zp false [20,53] [40] 1 0 (by decide)),Z1156,Z1156⟩,⟨Z2076,(zp false [18,53,57] [] 0 0 (by decide)),Z2076,Z2076⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z512,(zp true [11,31,41] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1387 92),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u92 Z1387 92),(R u92 Z1387 92)⟩,bk107.2.1.2.2.1.1,(zb 3 5 (by decide))⟩,⟨⟨(R u78 Z805 78),(zp true [19,47,59] [] 0 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u127 Z1605 127),(zp false [6,18,30] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,bk113.1.1.2.2.1,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,26] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1063,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1063,Z1063⟩,⟨Z1959,(zp false [17,23,39] [] 0 0 (by decide)),Z1959,Z1959⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨(R Z350 u87 87),(zp true [7,19,61] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1201,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1201,Z1201⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,bk109.1.2.2.2.1,(zb 11 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.1.2.2.1.2.2,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [26,28] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1100,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z2017,(zp false [17,30,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R Z379 u16 16),(zp true [7,37,38] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1239,(zp false [3,20,23] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2206,(zp false [23,51,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,26,59] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1490,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z1490,Z1490⟩,bk109.2.1.2.2.2.2,(zb 17 5 (by decide))⟩,⟨⟨(R u90 Z924 90),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1782,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z1782,Z1782⟩,(m.sepC 50 (by decide)),(zb 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z941,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z941,Z941⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z183,(zp true [28,47] [32] 0 1 (by decide)),Z183,Z183⟩,⟨Z1105,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),Z1105,Z1105⟩,⟨Z2025,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2025,Z2025⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨Z389,(zp true [7,47,59] [] 0 0 (by decide)),Z389,Z389⟩,⟨(R (R Z1251 u87 87) u120 120),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1513 u94 94),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u78 (zu 45 1 [44,41,13] (by decide)) 78) 109),(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 57 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1001,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1001,Z1001⟩,⟨Z1866,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z1866,Z1866⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [41,61] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1143 u94 94),(zp false [17,23] [40] 1 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z474,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z474,Z474⟩,⟨(R u90 Z1342 90),(zp false [3,39,57] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z752,(zp true [19,26,47] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1577,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z1577,Z1577⟩,bk49.1.1.1.1.2.2,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1028,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1028,Z1028⟩,⟨Z1889,(zp false [17,18,39] [] 0 0 (by decide)),Z1889,Z1889⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z320,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1161,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1161,Z1161⟩,⟨Z2084,(zp false [20,23,39] [] 0 0 (by decide)),Z2084,Z2084⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1395 92),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),(R u92 Z1395 92),(R u92 Z1395 92)⟩,bk107.2.1.1.2.2.2,(zb 5 5 (by decide))⟩,⟨⟨Z813,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z813,Z813⟩,⟨(R Z1619 u87 87),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,bk113.1.1.2.2.2.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1077,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1077,Z1077⟩,⟨Z1981,(zp false [17,24,30] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨Z356,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z356,Z356⟩,⟨Z1207,(zp false [3,17,23] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2175,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨(R u92 Z597 92),(zp true [14,19,61] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1457 92),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u92 Z1457 92),(R u92 Z1457 92)⟩,bk109.1.2.1.2.1,(zb 14 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1742,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z1742,Z1742⟩,bk113.1.2.2.1.1,(zb 39 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z983 u87 87),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z1837,Z1837⟩,bk113.2.1.2.1.1⟩,⟨⟨Z189,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z189,Z189⟩,⟨Z1109,(zp false [3,39] [40] 1 0 (by decide)),Z1109,Z1109⟩,⟨Z2032,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z399,(zp true [11,14,47] [] 0 0 (by decide)),Z399,Z399⟩,⟨(R Z1275 u26 26),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2225 43),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨(R u78 Z710 78),(zp true [14,37,61] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1517 u94 94),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 59 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1014 u28 28),(zp true [28,31,61] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1876,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z1876,Z1876⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2060,(zp false [18,30,51] [] 0 0 (by decide)),Z2060,Z2060⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u78 Z492 78),(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u90 Z1353 90),(R u90 Z1353 90)⟩,bk43.2.1.2.2.2.1,(m.conC 3 (by decide))⟩,⟨⟨Z767,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z767,Z767⟩,⟨Z1584,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1584,Z1584⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z88,Z88⟩,⟨(R u92 Z1032 92),(zp true [31,41,61] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨bk109.1.1.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z331,(zp true [7,14,59] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1165,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1165,Z1165⟩,⟨Z2093,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,41,47] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 (R u90 Z1442 90) 92),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,bk45.1.2.2.2.2.2,(zb 7 3 (by decide))⟩,⟨⟨(R u78 Z817 78),(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u64 Z1640 64),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),Z158,Z158⟩,⟨Z1093,(zp true [37,59,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R Z1991 u70 70),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z363,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z363,Z363⟩,⟨Z1215,(zp false [3,17,51] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2179,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u92 Z608 92),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1466,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z1466,Z1466⟩,bk45.2.2.1.1.2.1,(zb 14 4 (by decide))⟩,⟨⟨Z906,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z906,Z906⟩,⟨Z1769,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z1769,Z1769⟩,bk113.1.2.2.2.2.1,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 53 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z988 u87 87),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z193,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z193,Z193⟩,⟨Z1113,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1113,Z1113⟩,⟨(R Z2043 u111 111),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z403 u70 70),(zp true [11,19,47] [] 0 0 (by decide)),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u90 Z1284 90),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1534,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z1534,Z1534⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 59 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1019,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1880,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z1880,Z1880⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1152,(zp false [20,33] [40] 1 0 (by decide)),Z1152,Z1152⟩,⟨(R Z2072 u56 56),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [11,26,61] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1382 u28 28),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R Z1382 u28 28),(R Z1382 u28 28)⟩,bk43.2.2.1.1.1,(m.conC 11 (by decide))⟩,⟨⟨(R Z775 u111 111),(zp true [19,37,61] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1601,(zp false [6,17,30] [] 0 0 (by decide)),Z1601,Z1601⟩,bk113.1.1.1.1.2.2,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1038,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z1943,(zp false [17,20,54] [] 0 0 (by decide)),Z1943,Z1943⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R Z347 u87 87),(zp true [7,19,47] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1170,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1170,Z1170⟩,⟨(R Z2100 u120 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨Z559,(zp true [11,47,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u92 Z1448 92),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u92 Z1448 92),(R u92 Z1448 92)⟩,bk45.1.2.1.2.1,(zb 9 2 (by decide))⟩,⟨⟨Z828,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z828,Z828⟩,⟨Z1659,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z1659,Z1659⟩,bk49.1.2.1.2.2.1,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),Z164,Z164⟩,⟨Z1097,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1097,Z1097⟩,⟨(R Z1995 u70 70),(zp false [17,30,33] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z372,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z372,Z372⟩,⟨(R Z1226 u56 56),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2203,(zp false [23,30,53] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨bk45.1.1.2.1.1,(zp true [14,26,28] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1475,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z1475,Z1475⟩,bk45.2.1.2.2.2.1,(zb 17 2 (by decide))⟩,⟨⟨Z921,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z921,Z921⟩,⟨Z1779,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,bk113.1.2.2.2.2.2,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z993,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨Z1858,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z1858,Z1858⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1125,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1125,Z1125⟩,⟨(R Z2048 u111 111),(zp false [18,24,51] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,21,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp false [3,33,51] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨(R Z747 u16 16),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z1572,Z1572⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u111 111),(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 6 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u92 Z1023 92),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1885,(zp false [17,18,24] [] 0 0 (by decide)),Z1885,Z1885⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z309,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),Z309,Z309⟩,⟨Z1157,(zp false [20,54] [40] 1 0 (by decide)),Z1157,Z1157⟩,⟨Z2077,(zp false [20,23,24] [] 0 0 (by decide)),Z2077,Z2077⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,31,47] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),(R u92 Z1391 92),(R u92 Z1391 92)⟩,bk107.2.1.2.1.1,(zb 5 0 (by decide))⟩,⟨⟨(R u78 Z806 78),(zp true [19,47,61] [] 0 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 Z1608 127),(zp false [6,20,23] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,bk113.1.1.2.1.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [19,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1064,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1064,Z1064⟩,⟨Z1962,(zp false [17,23,51] [] 0 0 (by decide)),Z1962,Z1962⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R Z351 u87 87),(zp true [7,21,35] [] 0 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1202,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1202,Z1202⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,30,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z589 u28 28),(zp true [11,59,61] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,bk109.2.1.1.1.1,(zb 11 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,47,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,20,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.1.2.2.1.2.1,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [26,47] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1101,(zp true [41,59,61] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2018,(zp false [17,33,39] [] 0 0 (by decide)),Z2018,Z2018⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z384,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨Z1241,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1241,Z1241⟩,⟨bk43.1.2.2.2.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,26,61] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z1503,Z1503⟩,bk109.2.2.1.1.2,(zb 18 0 (by decide))⟩,⟨⟨(R u90 Z926 90),(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z1784,Z1784⟩,bk49.2.1.2.1.2.1,(zb 47 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
