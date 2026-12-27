import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s39257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 8707800041680603316260) (lf 57349)) (node (lf 10805829787) (lf 16643981347) (lf 10805829787) (lf 10805829787)) (node (lf 67624059232299) (lf 105565330604086) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711884953) (lf 127557509644344) (lf 16711884953) (lf 16711884953))) (node (node (lf 40134925950983) (lf 3162407) (lf 8560226102284798001212) (lf 40134925950983)) (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222010417) (lf 116007603994632) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 765686706665242632) (lf 1925351) (lf 1925351))) (node (node (lf 43431850270727) (lf 3391829) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304812884139) (lf 11543085084) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 1004396185324437524) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 1062926485121597452) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283269) (lf 756683906732064784) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 102265856147496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 950362886608748582) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 765703206855852070) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1138823) (lf 3285391) (lf 8707709970787567370278) (lf 1138823)) (node (lf 1008911880453079184) (lf 6198817656675055681552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 102816351084699) (lf 7600959383852160712768) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 1071979319478042684) (lf 2056415) (lf 2056415))) (node (node (lf 110512261111943) (lf 3309873) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 9371720692151699734552) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295834821) (lf 1004384090159480844) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 8560136001704948105224) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040419471) (lf 954868679756480540) (lf 16040419471) (lf 16040419471)) (node (lf 15906611341) (lf 122606687879206) (lf 15906611341) (lf 15906611341)) (node (lf 16040943819) (lf 78069084061710) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 878307491057238046) (lf 12282175639) (lf 12282175639)) (node (lf 134702859460757) (lf 9371954888128416448552) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 116009885696042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205941) (lf 114359947362352) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 8781496949281563050026) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 7600833256674315042832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658617006051033448476) (lf 136352864600136) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1826911) (lf 1099009165123027054) (lf 1826911) (lf 1826911))) (node (node (lf 2885787659) (lf 3326265) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 7379562404179991855128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 1004410478438940684) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 738678309214519308) (lf 1892455) (lf 1892455))) (node (node (lf 88520417976457) (lf 3244397) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 6715389548831227346974) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 950350791846445092) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 6567779561946705330196) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388647) (lf 8265069181109560524844) (lf 12282388647) (lf 12282388647)) (node (lf 2023641) (lf 14160429104) (lf 2023641) (lf 2023641)) (node (lf 16712130791) (lf 7674593222366639472676) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1062977062656868400) (lf 1105927)) (node (lf 10846928731713944436742) (lf 116557896908816) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114341559) (lf 1004379691844468744) (lf 17114341559) (lf 17114341559)) (node (lf 843877) (lf 846764700003172360) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 810740295393411100) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 116008006647822) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 765688906225369100) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 7822194198753371848744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448465) (lf 1044951123033391140) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 9002812830075578630164) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 122607492333618) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 801730897383931940) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 90119) (lf 17114783983) (lf 91263223595046) (lf 90119)) (node (lf 106113677910169) (lf 17046986878) (lf 106113677910169) (lf 106113677910169)) (node (lf 11585104749883086422042) (lf 9150593966940080570422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007709) (lf 130856044576824) (lf 1007709) (lf 1007709))) (node (node (lf 40134926082057) (lf 3309863) (lf 8781713131959281877052) (lf 40134926082057)) (node (lf 57727649128487) (lf 7379454317788934766616) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187618913452080) (lf 950367282642059272) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 74770549178376) (lf 1990891) (lf 1990891))) (node (node (lf 9961376916589078724614) (lf 3359063) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 1116991671687872540) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415693) (lf 116008409301012) (lf 14027415693) (lf 14027415693)) (node (lf 136904835670185) (lf 8707709956493916209164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822230218758660702340) (lf 10939924496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 8265006128515753967656) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 1004417077253636134) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 93469226172458) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 3350935) (lf 846770192460939306) (lf 1204363)) (node (lf 319523) (lf 6715371526736136437776) (lf 319523) (lf 319523)) (node (lf 35738222026805) (lf 8265069192104676802624) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728667) (lf 1062965523690389572) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3227955) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 7822230218754297856024) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 1004393985764278284) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 1958031) (lf 13422362652) (lf 1958031) (lf 1958031)) (node (lf 1062970472298791052) (lf 14966587440) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9224444023324234301610) (lf 846754799298215950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 1144021518340046878) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319574676) (lf 7084360466799689891884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002017000365523092) (lf 950367284923760682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027414004498612) (lf 97867272749106) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 4630814725) (lf 3424531) (lf 1062947375842476080) (lf 4630814725)) (node (lf 125905692598437) (lf 98965710602256) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665325) (lf 136353267253326) (lf 103916399665325) (lf 103916399665325)) (node (lf 778271) (lf 6936606350433440595976) (lf 778271) (lf 778271))) (node (node (lf 5033517067) (lf 3506491) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 8265042148516679974936) (lf 15772115115) (lf 15772115115)) (node (lf 44535120453701) (lf 1071979316256817164) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 846764700271607820) (lf 7449927719) (lf 7449927719))) (node (node (lf 720655664502898824) (lf 3162479) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92484965266054652776169490) (lf 100066161770526) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125265038) (lf 116009482977316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740300103782) (lf 9002749779680795328532) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 119307817394313) (lf 900827140072210486) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 116559775957036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728663) (lf 116011630624816) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 6936741473815424745508) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 1098976173398360114) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 139647641436176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1532087) (lf 116009215262728) (lf 1532087) (lf 1532087)) (node (lf 827427) (lf 6272631650169745866760) (lf 827427) (lf 827427))) (node (node (lf 9887652997286160605188) (lf 3342661) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926672416805) (lf 900812289282998300) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 936826793389326350) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 8707628891700623392780) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 7379508369780556333096) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206729) (lf 1071972720797663268) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 7231970434992514236436) (lf 15906709713) (lf 15906709713))) (node (node (lf 837756402512576650) (lf 1144021520621748288) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119897) (lf 116560312827956) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 1044951123972915250) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 846766893926121508) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 548875) (lf 8523620417) (lf 801731996895559718) (lf 548875)) (node (lf 123708011454623) (lf 83572547584016) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 950367286131720252) (lf 614427) (lf 614427))) (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 92369177608216) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 1004417075240370184) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1062924286098276360) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3359067) (lf 9731956871) (lf 9731956871)) (node (lf 1062944631225090188) (lf 1008906378532012060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906513093) (lf 950373880517230612) (lf 15906513093) (lf 15906513093)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 10939990040) (lf 2080579607) (lf 2080579607)) (node (lf 103915996995749) (lf 9150485872852442087464) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 1062972118746890278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272185396) (lf 882798996190953514) (lf 13724918087124272185396) (lf 13724918087124272185396)))) (node (node (node (lf 1597587) (lf 3227913) (lf 1062942977795948586) (lf 1597587)) (node (lf 1368227) (lf 7822176171160722800656) (lf 1368227) (lf 1368227)) (node (lf 33539064504349) (lf 9150593972437638709312) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956932425629850) (lf 1062977069569114216) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379382255801213173892) (lf 3408183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044928033423917192) (lf 7084369463003828371480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 122604942131212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 639588116121894924) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3178857) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 15033171996) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523139599) (lf 14966587448) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639370194860933164) (lf 8707709957593427836942) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 31337759285257) (lf 1008898686447255592) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 1044951123436044330) (lf 680007) (lf 680007)) (node (lf 1117027413064843444) (lf 129753110380600) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 882808885621522480) (lf 13221568645)) (node (lf 125906229502117) (lf 102264245534736) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916332548268) (lf 136353669906516) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826975) (lf 6936615357632695353352) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3326269) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 116558433779736) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 950349690858405902) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 6567779557548658819084) (lf 15638257863) (lf 15638257863))) (node (node (lf 936836693155217544) (lf 3482023) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 102816619602099) (lf 109961766567966) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523123217) (lf 116009483042852) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958123) (lf 801722100888240148) (lf 1958123) (lf 1958123))) (node (node (lf 972861642219094152) (lf 13087719478) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279136309) (lf 139649520484396) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023623) (lf 127558314950704) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 801730896981262372) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 882808885621522488) (lf 11208302727)) (node (lf 127005875314855) (lf 864774695634042904) (lf 127005875314855) (lf 127005875314855)) (node (lf 2089147) (lf 950350789967396872) (lf 2089147) (lf 2089147)) (node (lf 942187) (lf 7674584199774221926408) (lf 942187) (lf 942187))) (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 1116985074618007580) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 1071972719321268238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 882782497342357516) (lf 15638257865) (lf 15638257865))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834773) (lf 98967321215016) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101206673) (lf 950352991003951142) (lf 15101206673) (lf 15101206673)) (node (lf 15973843152) (lf 9002857866071852417044) (lf 15973843152) (lf 15973843152))) (node (node (lf 10478164998020038606868) (lf 13825761358) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524279021593) (lf 136351522422836) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 1098994319501459506) (lf 14564368585) (lf 14564368585)) (node (lf 8523833451) (lf 1098968476816965668) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1044926379994841126) (lf 1138821)) (node (lf 123708011454609) (lf 1008885487810871312) (lf 123708011454609) (lf 123708011454609)) (node (lf 12550824107) (lf 9150593969139103825978) (lf 12550824107) (lf 12550824107)) (node (lf 1810635) (lf 1044957721713770556) (lf 1810635) (lf 1810635))) (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 7822194189957278826520) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734143692805) (lf 1071972718918615048) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 1044909887320424456) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892837519) (lf 3318163) (lf 13892837519) (lf 13892837519)) (node (lf 11476983951) (lf 1116994970222805020) (lf 11476983951) (lf 11476983951)) (node (lf 15906513037) (lf 1062972117538930708) (lf 15906513037) (lf 15906513037)) (node (lf 16040960235) (lf 846764700405825550) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573477) (lf 113260972589096) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 116009885630506) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641320661) (lf 97867272699952) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 7231970447087142141994) (lf 1409359877)) (node (lf 29140078370853) (lf 9371702673355143708688) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221912093) (lf 8265069196502723313736) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 1071986467847127148) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793767399556) (lf 3211577) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 58827831861259) (lf 100065759117336) (lf 58827831861259) (lf 58827831861259)) (node (lf 13893181639) (lf 846753701330124812) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 6272559594774731063308) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369121227708629008) (lf 7600815249972386922526) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 61028197556239) (lf 127557510103144) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941739) (lf 87970862727188) (lf 1941739) (lf 1941739))) (node (node (lf 10330573028832560988168) (lf 1144021519011135528) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11437512781245968695318) (lf 105564659515436) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038938879508502) (lf 1071972721200316458) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800679) (lf 6272640672762163413028) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 1071960072789655600) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 105562780467216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953542815) (lf 139653010145376) (lf 12953542815) (lf 12953542815)) (node (lf 1013431976714764496) (lf 738678308946083848) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624500363) (lf 3506497) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 756691601501437980) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 950352989393338382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133603213615283) (lf 136350046027806) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513262256791027728) (lf 950367284521107492) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114718415) (lf 1062930883168043028) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 130856849883184) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 936838887815643172) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 1071960072789655608) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 6641539518842936737816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114259615) (lf 116007603929096) (lf 17114259615) (lf 17114259615)) (node (lf 1925349) (lf 747672308692598792) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3457359) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 819749693805658140) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328513094792527882) (lf 1004392886789505044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608430249) (lf 1098955282677366796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136283283) (lf 3277185) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412501) (lf 9150404808059149271080) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206673) (lf 950357389050527782) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 90170691354660) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94300641436780481642561560) (lf 102266795671606) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16711950553) (lf 116011630624824) (lf 16711950553) (lf 16711950553)) (node (lf 17114816699) (lf 8707709969688055742500) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 90117)) (node (lf 10805829775) (lf 16644333688) (lf 10805829775) (lf 10805829775)) (node (lf 32439015923739) (lf 109963377180726) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187708924056) (lf 127558314950712) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 22541666230281) (lf 3211559) (lf 8707800054874742849596) (lf 22541666230281)) (node (lf 57727112241189) (lf 6715371531134182948888) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575929) (lf 122604673761288) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 765686707202113544) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3424597) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 1144008871808172060) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 116008409235476) (lf 13893197963) (lf 13893197963)) (node (lf 16712016073) (lf 7231970430594467725324) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 810727101253836816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864357) (lf 9371783751342576058408) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 1004406082137194534) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 91270202916902) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204359) (lf 3293443) (lf 8781496947082539794470) (lf 1204359)) (node (lf 8265006124671624741008) (lf 6346391609265000529936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 138001260109995) (lf 8265042170506912530496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 1098994320172548156) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432581) (lf 3326257) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 6715425574329711493144) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369576645) (lf 122606285062156) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 8707709954294892953608) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 1368207) (lf 1008911876090232860) (lf 1368207) (lf 1368207)) (node (lf 1062970472298791108) (lf 116009886548010) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943787) (lf 846754799298150414) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 136350717116456) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 122606955462698) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 127554087092272) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 9002857878166480322602) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499183001628) (lf 139651399532616) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 794719) (lf 5239505895649074839560) (lf 794719) (lf 794719))) (node (node (lf 5033271307) (lf 3359035) (lf 5033271307) (lf 5033271307)) (node (lf 12550774955) (lf 7822284261949826400280) (lf 12550774955) (lf 12550774955)) (node (lf 15503777927) (lf 1044957718492545036) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 765699906978791436) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697043081) (lf 3260781) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 94568603549726) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 1004393987374891044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941677) (lf 738671706507608084) (lf 1941677) (lf 1941677))) (node (node (lf 88520954912905) (lf 1144021519816441908) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 113261241024556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777815) (lf 14965735472) (lf 1777815) (lf 1777815)) (node (lf 16712130743) (lf 8560036937906308562980) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1099008059235991600) (lf 1006706695)) (node (lf 10847144912192706764834) (lf 123154966773776) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1581215) (lf 950337595827666952) (lf 1581215) (lf 1581215)) (node (lf 876645) (lf 936836692550746120) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 819747494782369820) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 122605076414478) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 6936741460621285212172) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 9150359772062875484200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448521) (lf 1044957720103157796) (lf 14027448521) (lf 14027448521)) (node (lf 16040960233) (lf 846758097833099284) (lf 16040960233) (lf 16040960233))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023605) (lf 109963242962996) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 950362887414054962) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 6936777502612443775012) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 846767993437683750) (lf 155655)) (node (lf 123705863954585) (lf 17047249022) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685107379) (lf 123157516910646) (lf 12685107379) (lf 12685107379)) (node (lf 761883) (lf 130856849883192) (lf 761883) (lf 761883))) (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 9003074060844199149628) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 7822176175558769311768) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559201) (lf 936823494854443016) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 846751500763267080) (lf 1925315) (lf 1925315))) (node (node (lf 9961593089371192508422) (lf 3424599) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304812884109) (lf 12080021532) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906463941) (lf 122605479067668) (lf 15906463941) (lf 15906463941)) (node (lf 9150634525732254580904) (lf 8781496932788888633356) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954862087049461892) (lf 13087408144) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299797) (lf 9150449844055423057960) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 1044951123167608870) (lf 64327672045637) (lf 64327672045637)) (node (lf 64329148440629) (lf 801734202898137130) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1335435) (lf 3547567) (lf 882798990016774186) (lf 1335435)) (node (lf 352291) (lf 6862945479326081286160) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 9150512907644345892928) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 1062972120760156228) (lf 2056395) (lf 2056395))) (node (node (lf 110512261177481) (lf 3277107) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 8264952076524132401176) (lf 128104447385737) (lf 128104447385737)) (node (lf 15369674949) (lf 950352989259120652) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 130853293572238) (lf 13825064988) (lf 130853293572238) (lf 130853293572238)) (node (lf 1062970471896088716) (lf 116010423418930) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941613) (lf 7231970431693979353102) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 878307491728326696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 1004410480452206634) (lf 729159) (lf 729159)) (node (lf 1117027414004367540) (lf 846774597218435122) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 103358120001584) (lf 9463472261)) (node (lf 99517145063557) (lf 8264961079325340647440) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557138605) (lf 139651802185806) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3178813) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 109961363914776) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 1099000914021089292) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1062937482385784844) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 3211631) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319406406334308386) (lf 102265185058846) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 122606552743972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648378493627318350) (lf 6936723450620822208532) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 720660063086346376) (lf 1008906383028650038) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953558581) (lf 123156845821996) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827015) (lf 122608700391472) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 7674611236765148987428) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 7231970451485188653106) (lf 4765048839)) (node (lf 12282306727) (lf 756688302966538264) (lf 12282306727) (lf 12282306727)) (node (lf 12550856863) (lf 122606285029384) (lf 12550856863) (lf 12550856863)) (node (lf 876647) (lf 738665108900970504) (lf 876647) (lf 876647))) (node (node (lf 95117487743115) (lf 3408201) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350157) (lf 927833887449874460) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1044957718626762766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757367775272) (lf 9002776796880513089548) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 7822230227550390878248) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712329) (lf 1071979317867429924) (lf 1712329) (lf 1712329)) (node (lf 130857723298000) (lf 8560136008302017871892) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 33537050976269) (lf 13423108168) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953443865) (lf 9150593965840568942644) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 1044957721042681906) (lf 5973286937) (lf 5973286937)) (node (lf 136905708339416) (lf 936838887815708708) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 548883) (lf 8120967233) (lf 6936777503711955402790) (lf 548883)) (node (lf 106113677861009) (lf 756683904920027152) (lf 106113677861009) (lf 106113677861009)) (node (lf 138001394393267) (lf 109963645616186) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 950373883201585212) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869320014209030) (lf 3260715) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 9371702677753190219800) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674647250169005228040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671497359) (lf 3391835) (lf 10671497359) (lf 10671497359)) (node (lf 1062952877763674252) (lf 1116992771199516700) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027366541) (lf 1044951121959649300) (lf 14027366541) (lf 14027366541)) (node (lf 7449960523) (lf 765699907113009166) (lf 7449960523) (lf 7449960523))) (node (node (lf 3691192343) (lf 10201096216) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995733) (lf 109962437656616) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 1071972720931880998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434528969722038816768052) (lf 1044928582776586282) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 1098971775351783466) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 33539064438813) (lf 123158187999296) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1062977070374420584) (lf 1810525) (lf 1810525))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127554691580040) (lf 7822239225953552613400) (lf 127554691580040) (lf 127554691580040)) (node (lf 1630279) (lf 1004400582834143244) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 6936615359831718608908) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389073414974177288) (lf 3211625) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 16643981340) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028331806791) (lf 103364831109180) (lf 61028331806791) (lf 61028331806791)) (node (lf 200118431989804) (lf 8781496933888400261134) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 10330428896601853558792) (lf 1008913530189774888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 1044957720505810986) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 936852087324147772) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 936852081955274800) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 7379562399781945344016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105565801316524) (lf 139652204838996) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 7674485120582419595272) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3350935) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350187) (lf 123155503644696) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 1004392886386851854) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 738667308461096972) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3178869) (lf 1204243) (lf 1204243)) (node (lf 100617462112403) (lf 113260301500446) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 122606552809508) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 81367618945044) (lf 17114718439) (lf 17114718439))) (node (node (lf 972865490711134344) (lf 1144021519950659638) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953558569) (lf 7084369478396991160372) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 129756532932656) (lf 1630359) (lf 1630359)) (node (lf 8121131113) (lf 90163711967268) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 936852081955274808) (lf 13355786375)) (node (lf 12282290311) (lf 900803493189877784) (lf 12282290311) (lf 12282290311)) (node (lf 17114292383) (lf 1004393985495842824) (lf 17114292383) (lf 17114292383)) (node (lf 942147) (lf 8560027915313891016712) (lf 942147) (lf 942147))) (node (node (lf 9731940485) (lf 3342667) (lf 9731940485) (lf 9731940485)) (node (lf 59927477723173) (lf 11274616860) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 1071979316391034894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257833) (lf 936825693676109836) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299827) (lf 6863008542915004121128) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712273) (lf 1004396186532397094) (lf 1712273) (lf 1712273)) (node (lf 15973810384) (lf 765702107344224292) (lf 15973810384) (lf 15973810384))) (node (node (lf 10478164998020038606860) (lf 13826023502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94298575369917379513745432) (lf 139650057355316) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16711885013) (lf 103359663538232) (lf 16711885013) (lf 16711885013)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7231970444888118886438) (lf 1204357)) (node (lf 864779649745617040) (lf 1116971880478375952) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12550824091) (lf 123157785346106) (lf 12550824091) (lf 12550824091)) (node (lf 2056413) (lf 1062965523153518652) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499207) (lf 3211569) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 8264916047727113371672) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 1071979315988381704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1098953083654176776) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040419495) (lf 12482723868) (lf 16040419495) (lf 16040419495)) (node (lf 15906611397) (lf 1071972719723921428) (lf 15906611397) (lf 15906611397)) (node (lf 16846266603) (lf 6936714440123032567822) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 756691601501478942) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573461) (lf 9150539916047970631720) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 122606955397162) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641320629) (lf 10737877040) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 7674692304856976687146) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 6641602564839673528336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33538661785629) (lf 113263120072776) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305045) (lf 1071986468652433516) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3227961) (lf 1138699) (lf 1138699)) (node (lf 10994520700901422022666) (lf 7379535382582227583000) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503794375) (lf 950362884863918092) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 666609713886167052) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 3342697) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381414416) (lf 7822176178857304195102) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100948774286038799349235726) (lf 129757338665068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 801728704534691860) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573028832560971784) (lf 11544059948) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104703966975552176150) (lf 7600959372857044434988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777875) (lf 1098994318964588586) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 747687701318516772) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 1098981670956531760) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9371810759746200797200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341563) (lf 139654620758136) (lf 17114341563) (lf 17114341563)) (node (lf 1013431976714764448) (lf 765699906710355976) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 819741997224149020) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 1004396184921784334) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 139648580960286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448521) (lf 1004410480049553444) (lf 14027448521) (lf 14027448521)) (node (lf 2089199) (lf 801722101290909716) (lf 2089199) (lf 2089199))) (node (node (lf 3959676955) (lf 954870336271843392) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 9371765743541136310324) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 134154579509296) (lf 6510288981) (lf 6510288981)) (node (lf 8121032761) (lf 1044925280483147812) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 1098981670956531768) (lf 7305658333200028598407)) (node (lf 1384489) (lf 6715326495137909162008) (lf 1384489) (lf 1384489)) (node (lf 2089119) (lf 122604673695752) (lf 2089119) (lf 2089119)) (node (lf 1990885) (lf 6936723444023752441864) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3539279) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 837764092583575580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 950350790772703252) (lf 1695947) (lf 1695947)) (node (lf 16712016101) (lf 6936777489418304241676) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190661) (lf 878288798419763216) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538930286629) (lf 100066832859176) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1004400584578973734) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 846766900637040676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081172555055126) (lf 15033720928) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1531963) (lf 9371783759039157452854) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 122608700391480) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 8781496945983028166692) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 155653) (lf 17114816759) (lf 765703199339659302) (lf 155653)) (node (lf 8191075032088930599054) (lf 16643981379) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11585104750433446281242) (lf 113261912113206) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 761939) (lf 129756532932664) (lf 761939) (lf 761939))) (node (node (lf 40133852274697) (lf 3227943) (lf 8707908141265799938108) (lf 40133852274697)) (node (lf 31339370061863) (lf 6862945483724127797272) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575921) (lf 950362884595482632) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 6936741458422261956616) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 3490133) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915460010125) (lf 819754091852234780) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 122605479002132) (lf 15772246155) (lf 15772246155)) (node (lf 16712016041) (lf 7674692288364302270476) (lf 16712016041) (lf 16712016041))) (node (node (lf 954846693886673028) (lf 878301992559493136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864341) (lf 7379562412976084877352) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 950367284655325222) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 91270202982438) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335431) (lf 3318163) (lf 9002857875967457067046) (lf 1335431)) (node (lf 1008911880453030032) (lf 8264852992934283558928) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9224218816401005428890) (lf 9150485886046581620800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 950373883738456132) (lf 1728715) (lf 1728715))) (node (node (lf 92918464454789) (lf 3162419) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 7084360455804573614104) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495621) (lf 950349690724188172) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 8781496930589865377800) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 1958055) (lf 12885426204) (lf 1958055) (lf 1958055)) (node (lf 990906280788394124) (lf 122606956314666) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846250155) (lf 936826793187737614) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 10940039198) (lf 12282159251) (lf 12282159251)) (node (lf 846776247694688404) (lf 139649252048936) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002018649834406036) (lf 950362886877184042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 129753110380592) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 97860293378096) (lf 2483200005)) (node (lf 99517413531813) (lf 94567664025616) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187765) (lf 116562057658446) (lf 106115557187765) (lf 106115557187765)) (node (lf 778319) (lf 6272523563778688778248) (lf 778319) (lf 778319))) (node (node (lf 2885804043) (lf 3391803) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 9150449835259330035736) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1062965519932293132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 87970325856268) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817677) (lf 3309933) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439150206995) (lf 6715425577628246376478) (lf 32439150206995) (lf 32439150206995)) (node (lf 8191291231262545068174) (lf 950352990869733412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 6936714443421567451156) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307817394325) (lf 878304194132918326) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282290327) (lf 8265096202707324796972) (lf 12282290327) (lf 12282290327)) (node (lf 1728711) (lf 116011093688368) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 765702099828031524) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 846774590507515954) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 9371954874934276915216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 2089153) (lf 1004380791356112904) (lf 2089153) (lf 2089153)) (node (lf 942181) (lf 1044923083607834632) (lf 942181) (lf 942181))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 837761893560287260) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 950362884998135822) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 7231889365801174908940) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 94569274638376) (lf 1482805) (lf 1482805)) (node (lf 15101206735) (lf 1062965521542905892) (lf 15101206735) (lf 15101206735)) (node (lf 16040960209) (lf 1062930883168108564) (lf 16040960209) (lf 16040960209))) (node (node (lf 12550627475) (lf 12885450816) (lf 12550627475) (lf 12550627475)) (node (lf 31339638497305) (lf 113261777895476) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967257) (lf 950367285460631602) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437736) (lf 8707664933691781955620) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 548871) (lf 8523817057) (lf 936839987327270950) (lf 548871)) (node (lf 106113677910161) (lf 6346364587667236257808) (lf 106113677910161) (lf 106113677910161)) (node (lf 12685107371) (lf 136351656640566) (lf 12685107371) (lf 12685107371)) (node (lf 680011) (lf 134154579509304) (lf 680011) (lf 680011))) (node (node (lf 79791760533807327459983364) (lf 3162411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 8264898033328603856920) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953551008) (lf 950373879711924232) (lf 12953551008) (lf 12953551008)) (node (lf 1925283) (lf 936823494652854280) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3473751) (lf 87420906365067) (lf 87420906365067)) (node (lf 846771849111306380) (lf 1144013269854748700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624713357) (lf 950362885400789012) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 9002857861673805905932) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 819744752580083736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 105564391079976) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 1044957720237375526) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 93469226237994) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1597579) (lf 3383707) (lf 936842186350526506) (lf 1597579)) (node (lf 417827) (lf 7084306408210998558736) (lf 417827) (lf 417827)) (node (lf 35738222026781) (lf 113262583201856) (lf 35738222026781) (lf 35738222026781)) (node (lf 1663131) (lf 1044951125986181200) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3506485) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919873962120) (lf 9150395792063801491480) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295801989) (lf 1004396184787566604) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605737) (lf 1117009263874179100) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472298741900) (lf 122607493185586) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 200118431989860) (lf 7674692289463813898254) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1253401) (lf 900812295390167080) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974937) (lf 950373881993625642) (lf 974937) (lf 974937)) (node (lf 9150688575524852891828) (lf 103364830920760) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 114354578456624) (lf 10000343173)) (node (lf 125906229469349) (lf 9150404794865009737744) (lf 125906229469349) (lf 125906229469349)) (node (lf 105565801365684) (lf 123159530176596) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827023) (lf 639585917098639368) (lf 1827023) (lf 1827023))) (node (node (lf 10403029131) (lf 3244349) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 113259898847256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 950340894765252622) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 6272631652368769122316) (lf 16040927463) (lf 16040927463))) (node (node (lf 936836693155233932) (lf 3285391) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 950357388916310052) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 765693303735009300) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969714099905612644488) (lf 1008913531129298998) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 9371954890327439704108) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023647) (lf 122609505796144) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 8560054952304818077732) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8707709977384637136946) (lf 9597689991)) (node (lf 11342766215) (lf 774702701744455704) (lf 11342766215) (lf 11342766215)) (node (lf 17114292407) (lf 950349690455752712) (lf 17114292407) (lf 17114292407)) (node (lf 942183) (lf 738665109437841416) (lf 942183) (lf 942183))) (node (node (lf 9731940491) (lf 3424585) (lf 9731940491) (lf 9731940491)) (node (lf 59927477755949) (lf 954855485616750620) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 1062965520066510862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757233557544) (lf 76969572433932) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864371) (lf 8264952085320225423400) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 1098994318561935396) (lf 14027399313) (lf 14027399313)) (node (lf 15973843176) (lf 8707709960891962720276) (lf 15973843176) (lf 15973843176))) (node (node (lf 10478020865789331144716) (lf 13423370312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901657) (lf 1062965522482430002) (lf 8120901657) (lf 8120901657)) (node (lf 136905574121688) (lf 1044925280483213348) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 211114286383168) (lf 846767993437749286) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 774698303697944592) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827037) (lf 1004417078730031164) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 6641602569237720039448) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 1062965519663857672) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 846751500763332616) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 3440987) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877763625100) (lf 12214255644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611409) (lf 1044957719029415956) (lf 15906611409) (lf 15906611409)) (node (lf 7449960491) (lf 87970460073998) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691175955) (lf 13087473688) (lf 3691175955) (lf 3691175955)) (node (lf 134702859460787) (lf 7822347321140702724136) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 1098994318696153126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 1062942981286101034) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1089541) (lf 3326217) (lf 6936777505910978658346) (lf 1089541)) (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 35738221977645) (lf 136352327729216) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321749) (lf 1071984269629177960) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127554691563656) (lf 8264961083723387158552) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302198343) (lf 116007872430092) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 17046683676) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028331806735) (lf 122608164274236) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639370194860933164) (lf 738678309751390228) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330573011789929414664) (lf 11275624488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424767508531) (lf 100067101294636) (lf 65424767508531) (lf 65424767508531)) (node (lf 778311) (lf 1062965521945559082) (lf 778311) (lf 778311)) (node (lf 8523817079) (lf 1062952876890751036) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 1044938474622779440) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 8265006115321614434320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953542839) (lf 136354475212896) (lf 12953542839) (lf 12953542839)) (node (lf 12986944728738600517712) (lf 6936642379230459625480) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 136349643374616) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 950350790370050062) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 6936714439023520940044) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3195253) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 116558836432926) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750363153) (lf 950362886474530852) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 846758097833033748) (lf 16040911055) (lf 16040911055))) (node (node (lf 972865490711117960) (lf 878307492936286266) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35737953558553) (lf 8264961099116549947444) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 129757338239024) (lf 2023575) (lf 2023575)) (node (lf 8121131097) (lf 846766893926055972) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 1044938474622779448) (lf 11208351879)) (node (lf 15503646887) (lf 954846689523630104) (lf 15503646887) (lf 15503646887)) (node (lf 1499295) (lf 950352988990685192) (lf 1499295) (lf 1499295)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11611021453) (lf 3359055) (lf 11611021453) (lf 11611021453)) (node (lf 59926403915789) (lf 1144006672784883740) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 122606285127700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 1044912086343614476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 7084369471799921393704) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 116009617195046) (lf 15101206729) (lf 15101206729)) (node (lf 15839592656) (lf 90170691289124) (lf 15839592656) (lf 15839592656))) (node (node (lf 10478164998020038557708) (lf 14228414548) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94300641436780481776877608) (lf 8264979114614571089974) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14564368537) (lf 116011093688376) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 7674692301558441803812) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 7674692302657953431590) (lf 1335429)) (node (lf 1008894837821472912) (lf 9663905808) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12550758555) (lf 136351925076026) (lf 12550758555) (lf 12550758555)) (node (lf 1810587) (lf 1062972120223285308) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 9150359763266782461976) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 1098994316682887176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7231970428395444469768) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1400975) (lf 1144016568389681180) (lf 1400975) (lf 1400975)) (node (lf 14832672909) (lf 1098994317488193556) (lf 14832672909) (lf 14832672909)) (node (lf 15906726059) (lf 6936723447322287325198) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 116559507521576) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 950357389318963242) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706483601589) (lf 103364830920752) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 8560136020396645777450) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 6715389541134645952528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 95507501207548606221221916) (lf 116561655005256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843421) (lf 1099008065611399276) (lf 1843421) (lf 1843421))) (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380184383522) (lf 9150422813661565763608) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512007) (lf 846753702135431180) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 6936642381429482881036) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369129474381381648) (lf 8264898036627138740254) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100949364644900102929465358) (lf 130856850292846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 87970862792724) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520954929301) (lf 13087637548) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512781245968597014) (lf 8265042159511796252716) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827033) (lf 116010422517808) (lf 1827033) (lf 1827033)) (node (lf 16712130803) (lf 747687701855387684) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 1062957271447273520) (lf 13221798021)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 1581239) (lf 116009886015530) (lf 1581239) (lf 1581239)) (node (lf 1013431976714698912) (lf 87970057420808) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 1116979577059786780) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 122605076348942) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 6936723446222775697420) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3342709) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 6862963506918730334248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101206735) (lf 950373881590972452) (lf 15101206735) (lf 15101206735)) (node (lf 1958095) (lf 6936777493816350752788) (lf 1958095) (lf 1958095))) (node (node (lf 3959644179) (lf 1008913531800387648) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136281) (lf 102266661453876) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 134155384815664) (lf 5973385289) (lf 5973385289)) (node (lf 113643491687329514818043960) (lf 1062939679261065252) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1122313) (lf 3309861) (lf 8707746011679214305340) (lf 1122313)) (node (lf 26940786663461) (lf 9150296712871999160344) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019870952112286) (lf 950357387037261832) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204107) (lf 3211601) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125925) (lf 954857684640038940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 1004393986301149204) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 8707664920497642422284) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235077) (lf 756683904920084496) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538930286613) (lf 7600896320263237877800) (lf 33538930286613) (lf 33538930286613)) (node (lf 696403) (lf 116009617260582) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 1044925284241702948) (lf 16846332147) (lf 16846332147))) (node (node (lf 1288081172555055118) (lf 15033172035) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 33539064487979) (lf 7600923349557583544374) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 116012436029496) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 9002857874867945439268) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 286725) (lf 17114816751) (lf 6936741474914936373286) (lf 286725)) (node (lf 88521357598865) (lf 16644595832) (lf 88521357598865) (lf 88521357598865)) (node (lf 11585104750433446215706) (lf 116560447045686) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 761931) (lf 129757338239032) (lf 761931) (lf 761931))) (node (node (lf 40134926016521) (lf 3260711) (lf 8781695117560772362300) (lf 40134926016521)) (node (lf 26940786663433) (lf 7084306412609045069848) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362543153) (lf 1004406080123928584) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 7674611221371986198536) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794823) (lf 3539285) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304812884133) (lf 864790088797028380) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513099) (lf 950357387842568212) (lf 15906513099) (lf 15906513099)) (node (lf 15638012073) (lf 8560136003903971360780) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087250813074) (lf 878307490117713936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 7600923341861002149928) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1004410480183771174) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 846768000148668454) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597575) (lf 3326211) (lf 93462246850602) (lf 1597575)) (node (lf 303139) (lf 86871082516496) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1044951125180874820) (lf 2056403) (lf 2056403))) (node (node (lf 92919001391241) (lf 3195187) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 1004392886252634124) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040386703) (lf 1117002666804314140) (lf 16040386703) (lf 16040386703)) (node (lf 1062963874826322060) (lf 10738098224) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15772246187) (lf 6936777490517815869454) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319574692) (lf 6862999537914772619308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9002984002601856041108) (lf 1004406082405629994) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004498644) (lf 134151156957232) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 846774590507466800) (lf 4630683653)) (node (lf 95119098552453) (lf 8264952072126085890064) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557187757) (lf 123159127523406) (lf 106115557187757) (lf 106115557187757)) (node (lf 1040479) (lf 630578717843881992) (lf 1040479) (lf 1040479))) (node (node (lf 5033287691) (lf 3440955) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1062972117002059788) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 87970325921804) (lf 7449927751) (lf 7449927751))) (node (node (lf 114909770817673) (lf 3342701) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439284424723) (lf 98966650126366) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297806) (lf 1004396186398179364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8707601874500905631764) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 878307492667850806) (lf 119307280490633) (lf 119307280490633)) (node (lf 16577388711) (lf 9150539918246993887276) (lf 16577388711) (lf 16577388711)) (node (lf 2023635) (lf 122608163455024) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 765702100364902436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 1062947375842525234) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 136349106503696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341535) (lf 950340894362599432) (lf 17114341535) (lf 17114341535)) (node (lf 827459) (lf 6125057697579801018376) (lf 827459) (lf 827459))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 864783491727163420) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1004406080526581774) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 8560054939110678544396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286643) (lf 7084360464600666636328) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027448465) (lf 1062972118612672548) (lf 14027448465) (lf 14027448465)) (node (lf 16040927441) (lf 1098959680723943444) (lf 16040927441) (lf 16040927441))) (node (node (lf 12550627467) (lf 13087801408) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 9150539922645040398388) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288921) (lf 950373882530496562) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437720) (lf 9002812838871671652388) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 155659) (lf 8523817025) (lf 1044926379994775590) (lf 155659)) (node (lf 123705863954577) (lf 7084234350616960499728) (lf 123705863954577) (lf 123705863954577)) (node (lf 16845873339) (lf 139650191573046) (lf 16845873339) (lf 16845873339)) (node (lf 679963) (lf 134155384815672) (lf 679963) (lf 679963))) (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 9150341748868272947224) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 936823495659749384) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1044909887320358920) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3539287) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763674276) (lf 954863182198259740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906463885) (lf 950367283447365652) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 900827138058944536) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9371810772940340330536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1062965521677123622) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316468) (lf 846770199171924010) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1044928579018031146) (lf 1335443)) (node (lf 1351843) (lf 7600815242275805528080) (lf 1351843) (lf 1351843)) (node (lf 33539064504365) (lf 116561118134336) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056347) (lf 1098994321514725456) (lf 2056347) (lf 2056347))) (node (node (lf 6198790635083801870468) (lf 3359031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580068) (lf 98966247473176) (lf 127554691580068) (lf 127554691580068)) (node (lf 15369543813) (lf 116007872364556) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3342691) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941055115281) (lf 14227767324) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523139655) (lf 14161281080) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639370194860933164) (lf 8560136005003482988558) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 31337759301641) (lf 900827139132686376) (lf 31337759301641) (lf 31337759301641)) (node (lf 1098981675319459988) (lf 6863008545114027376684) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729111) (lf 1004417077522071594) (lf 729111) (lf 729111)) (node (lf 1103514964915290292) (lf 127554087092280) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 127550328602672) (lf 11074084997)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 105565801365676) (lf 9371954912317672259668) (lf 105565801365676) (lf 105565801365676)) (node (lf 2089183) (lf 639585917635510280) (lf 2089183) (lf 2089183))) (node (node (lf 11476770955) (lf 3277117) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 122606285078542) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 738667307924226060) (lf 16577798375) (lf 16577798375))) (node (node (lf 936836693155233928) (lf 3342703) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 92487031319405306755432466) (lf 8265042151815214858270) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 1004400584444756004) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 6936741465019331723284) (lf 16040943823) (lf 16040943823))) (node (node (lf 972865490711134356) (lf 12215148598) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339772813337) (lf 136350985551916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826967) (lf 127557509644336) (lf 1826967) (lf 1826967)) (node (lf 9372063017957968363702) (lf 8707628904894762926116) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 9002857882564526833714) (lf 10134560903)) (node (lf 15503532199) (lf 810731499300290584) (lf 15503532199) (lf 15503532199)) (node (lf 1532063) (lf 1004392885984198664) (lf 1532063) (lf 1532063)) (node (lf 843843) (lf 6936714436824497684488) (lf 843843) (lf 843843))) (node (node (lf 11610988683) (lf 3457353) (lf 11610988683) (lf 11610988683)) (node (lf 59926672416781) (lf 1008898681950502940) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 1062972117136277518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016103) (lf 846753699786522636) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834789) (lf 9150395800859894513704) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843409) (lf 1099000915631702052) (lf 1843409) (lf 1843409)) (node (lf 130857723298000) (lf 8781496937186935144468) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524816023577) (lf 9371954894725486215220) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 1071972721737187378) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 1062939679261130788) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 936839987327336486) (lf 1106053)) (node (lf 123708011454617) (lf 864770297587531792) (lf 123708011454617) (lf 123708011454617)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810643) (lf 1044951124644003900) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 6715389545532692463640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1062972116733624328) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 936823494652919816) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 1400999) (lf 1144014369366392860) (lf 1400999) (lf 1400999)) (node (lf 14832771213) (lf 1062965520469164052) (lf 14832771213) (lf 14832771213)) (node (lf 7181262891) (lf 801728704132038670) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080563207) (lf 1335324) (lf 2080563207) (lf 2080563207)) (node (lf 99517816152213) (lf 8265069178910537269288) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1099000915765919782) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724918087123332661300) (lf 1098971778305130538) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 872488965) (lf 3178765) (lf 846770192461004842) (lf 872488965)) (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 139650862661696) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321693) (lf 1099005866588143720) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793767399558) (lf 3178809) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 122604942196748) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992845) (lf 3260777) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381414440) (lf 6862945487022662680606) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 61028197556295) (lf 122609506451536) (lf 61028197556295) (lf 61028197556295)) (node (lf 200118431940652) (lf 765699907515662356) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 10330573028832560988180) (lf 13087604776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 65424767508519) (lf 102266124582956) (lf 65424767508519) (lf 65424767508519)) (node (lf 581655) (lf 1062972119015325738) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 1071960076145508412) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 1062952873400696880) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 9150449830861283524624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581243) (lf 9372063005305799114848) (lf 1581243) (lf 1581243)) (node (lf 123709622460577) (lf 7674512142180183867400) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476885643) (lf 3440961) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 139648178307096) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 1004393985898496014) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422773267) (lf 3228021) (lf 3422773267) (lf 3422773267)) (node (lf 102816485367955) (lf 123155906297886) (lf 102816485367955) (lf 102816485367955)) (node (lf 1513254010252492816) (lf 1004406082002976804) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958119) (lf 1044916484390125588) (lf 1958119) (lf 1958119))) (node (node (lf 2080612379) (lf 12483584058) (lf 2080612379) (lf 2080612379)) (node (lf 66524816023607) (lf 9150404814656219037748) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 130856044576816) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131065) (lf 882795691481890852) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 1062952873400696888) (lf 11208417415)) (node (lf 15503515783) (lf 10200776728) (lf 15503515783) (lf 15503515783)) (node (lf 2089143) (lf 1004396184519131144) (lf 2089143) (lf 2089143)) (node (lf 1892581) (lf 747672308155727880) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3440975) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723149) (lf 810742494416699420) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 950349691261059092) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1062926485121531916) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 3178881) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412517) (lf 8264961092519480180776) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 122606686961702) (lf 14027399313) (lf 14027399313)) (node (lf 1990771) (lf 801730904363253796) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 94300641405253634983526424) (lf 9150422830154240180278) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272265) (lf 122608163455032) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 8560136017098110894116) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8560136018197622521894) (lf 1597573)) (node (lf 1008911880453079192) (lf 1143993478645252112) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16845856939) (lf 139650460008506) (lf 16845856939) (lf 16845856939)) (node (lf 1827019) (lf 1071972722408276028) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 3260721) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728186064937) (lf 94568200896536) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940565910645915652) (lf 1004380791624548364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 7674692286165279014920) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 1958059) (lf 900825483422728220) (lf 1958059) (lf 1958059)) (node (lf 15906414733) (lf 122606553661476) (lf 15906414733) (lf 15906414733)) (node (lf 16846282987) (lf 6936741461720796839950) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 878301993499017246) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 123156577386536) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1004400584847409194) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 107762877497392) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 8707709972986590625834) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 7379472327789397770256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658630518499585720364) (lf 123158724870216) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1810645) (lf 1099008066416705644) (lf 1810645) (lf 1810645))) (node (node (lf 1812045835) (lf 3309881) (lf 1812045835) (lf 1812045835)) (node (lf 10994736873683535806474) (lf 102264782405656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15503843527) (lf 1004406080392364044) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 8707529812508821061644) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114909770817679) (lf 3195245) (lf 114909770817679) (lf 114909770817679)) (node (lf 11215908654132547092496) (lf 92369580261406) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100949364644900102929432590) (lf 134155385176180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941733) (lf 738671705970737172) (lf 1941733) (lf 1941733))) (node (node (lf 84122774184073) (lf 12080930868) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 109962706092076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777863) (lf 122607492284464) (lf 1777863) (lf 1777863)) (node (lf 17114800375) (lf 6936723459416915230756) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 1062963868517138480) (lf 7231862348606289805445)) (node (lf 56628540137479) (lf 113259361976336) (lf 56628540137479) (lf 56628540137479)) (node (lf 12953510047) (lf 14965956656) (lf 12953510047) (lf 12953510047)) (node (lf 1013431976446263456) (lf 87970057486344) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 15944059559941) (lf 3178821) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 10603446300) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 950357387439915022) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 765688905688498188) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 7084324435803647606824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712335) (lf 1004417077119418404) (lf 1712335) (lf 1712335)) (node (lf 140203773485263) (lf 8707664924895688933396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579283) (lf 1116999922857476160) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 9150449850652492824628) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 116010422566962) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 1098968476816900132) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 22541666164743) (lf 3326245) (lf 8781532987974186729532) (lf 22541666164743)) (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 1004400582565707784) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 43431850270731) (lf 3375445) (lf 43431850270731) (lf 43431850270731)) (node (lf 103915460059277) (lf 1116987273641295900) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663115) (lf 950352989795991572) (lf 1663115) (lf 1663115)) (node (lf 15638241449) (lf 846753699786588172) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136316053) (lf 756694357259911184) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524332597) (lf 8264979106917989695528) (lf 64325524332597) (lf 64325524332597)) (node (lf 679955) (lf 122606687027238) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 1062939682751217700) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081172555022350) (lf 15033983072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 33539064422427) (lf 9150449851752004452406) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564270233) (lf 122609505796152) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303654074) (lf 8707745998485074772004) (lf 1144052310303654074) (lf 1144052310303654074)))))))
set_option maxRecDepth 524288 in
private def p39257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec117842707fa0c4c74980550732096241fce870d7608bc1838e9f107e0fec1fe8e93073243a400d8258907f0c2472583071d3e3a1c11588251d1a435c1d1883ea1af0c2472583071d3e3a1c11586bb104a3a34117825900b220fe72b8485220d2096117836521b6443c1fd90d922260b3c41f82590036435c757882521d20bf41838e931d0e0ff474f50d786ca4364117883f04b2016472b80551c9600d488982cf22623a9c24790db0d4a0e2c74f82f9060e3a1c88f80c1057e43ec86b483fa2261aec757883f1c960c14890483fa2260b3c86c86b7107e3a1c755911f0d2a436c88ec0c122331cc449e8819111a0afa889d0d906ca3a34117825504a61adc02a8eab2276446286cd0db221e0fec1b2822f22263a5c8948e9321b23abc1c2911ca1b308bc86c511d9cae01640af825b0cf60d82866c22f2199444e74b91331d26436c88783fb06ca08bc8898eab060e3a7c1be837f1cae3abc0af90e8a227448c74382cf22663a4c88e8e9f060a392c060871121b6444a899d0db059e448c8878e8707fa3a7c1828e4b01820c1c7558e971d0e1c44889d113057d448e17c8e9f223a44cc74949479052251a88ed12302be4472891d0db221e0fec1b2822f224544e64b28880a1b70d94117822b045a3a1c7498e9721b60be474f837d06fe395c757815f083243a286dce97045a3a4c1158e8706ca08bc86d8e5700b2057c12d867b0d760d84757841106fe3a7a41fc825223220fc757510f86ca3a34117910f22720b3c12a82530d6e0154755913b85de392a89cc365221e08bc89c86b704aa096418380591d3e447688e8e56a273443c4128eaf223220fc7438eab0d3e426c49e8819111a4442898c22f00ba1af412c5119904a3abc1b2822f04a6016488c8e56a23f20947578eab06ca08bc3888e87107e439c12980550a4d20fe17c9120904b3aac1b2822f0d76095412c803500aa017402c8e4b1d4e395c4128711223d209675586a1091e1cc44a08945103e2094471883f093e05bc07380c1223f447c743510f9d1a09ec8878e931d2e0d9c89891291d3e3a1c167830722223aac446888f0e22206440d8899127a220c19b87310796198434b82631d520a9c73e4885903e2212497c675105224ba89bc05504b544d61678e8d045e0064067825b1c961adc1778eaaa2530d94117836b06da395c8948eaea2673a5c898c365045e0d9c1b5836d1d3e395c75782f92253016435d825aa243448474f510fa21e395c117836500b244a412d867b0d763abc0af8361224244c2894d1291d2d44be446912b9032226419b5129a2523a1c888888d10322264895912f2263102c74f512f859e09ec746912d89020cda888c2cf22223a32895d10f1cae057c1b2822f21d23abc74b837f1d3e057c117835b00b2060c0c581a10bea074c245844ca253443c72b815f06ca08bc17c8e9f0832448e8749122a24f0cdc892c88112ca2262891ceaf22430dfc74b510fa21e3a1c86d911f85f23a7c88ec37d1d2d436e117836521b5446e02a8e4b00323a3411782eb05de3a7c75590ff882243fa88cc3851d2d445e11786bb0efe096c00d835ea22b121419b510fa21e445474b5111a2220af4725871106123aaa88ac2cf06fa3a7c18283071c963aac06087110582444e4468819113209ec7468487066d443e74b837d070a3a7c8878eaea223030416a82baa21f0d9411786bb04b6006c20590e8a21b220c885c967111d44260aa834891572084455510783d6030416f843d0576441687d88ca906f43ec41b50cf845e0e4486751038b12163c75391018922017435e84b0a1ff1c7416650fd8be6169a429c82510a543ee4b2888ca1f3220c87bc967114d43d6116800b00c20d341d8827889eb08b414683b309e943ce86590f19102206449886e489eb13d4296c00b0699149e29686190a4d43be27f8528a1db246441f50eb92be238a874c77f06c1439e117805d0d7a095a872c58f1531438e1d98e96a1c3250486fc95f10f14376351804504851c9e39380d90599436e74b837d06d60e1474f8e931d5e104486cc6bb0efe0d8400d825aa1af20dc46f80e702de127a86ac81f125a19d2869c6b70edd434644689651279433e20590cd86b60d7400d867b04b5432e115806704c943264b68868a18f16e44368963121543161f683d707de2a0a861c3db07e22ac2860c0650d8a099285fc77f0d5a1e9a32bc64b0cae202c315854291df254447750bd8c9617e432d4dc98c96157427d8544838b014c0e285f103091f3e6e58dc90bad1e062eb86310f021a4c3fb87ce8ffb1ff43fd8692a177078401950b989020d9c1f944f58d8a099a277c4f50b7e13ba390c7210e3e18c285bc5ff03a142d62ff81d28ddb25a448046eb8dda198437550b39206258c43150b18c6e07bc32a90af90c225a448e48058c9e175c4028630a15b05fc0e845698c9615a431e8658a15713ec29150a99cee3a241468e8ea14f06e4852c86912da215a851c60103a54286438892512e5427e0ec84310809075684e82cd082e18c20e5c1d50b86072a84ec41501ae0b322acc4cf0936156447ec8e112ce23f284dc7110e5d426632481d72121425e1e5909586860ee2849c0ad09e12ade55b909317fe0f3c5ef4ab7958a2adc1e58aaca1270f841ea8bd6a12306640fd40d1819a0344318508f82be0d7a846c227047d) (ReplayFast.packedGroup 6 0xb4c1768e4b1d0e3aac02a80cf0e3a096c16683fb03aa3abc1d183991cae3a5c749815512aa08b41ff827b104a0ecc1a488a5914e206c4418263082b1b2418f8eac83ab0b3c0038e9f1d1a0bb475582d31d0e0bac7258e97019e1c7411782cd07f620940ea8819114a105420c8e92882f14843184415845a1de484e834a83ab3a3424080cf00aa0ffc13d889901f2047419e4007859e3a34117882b1cae105c0028007006a00fc023825b1c963a9c28f8eab05ae3a1c1cf8eaf07223a4c3bc8e9707fe09ec4128e8d045e323464880cf01f2047428e850d03aa1c943188415191e0cf444c8819114a0d3484ec3b312ab0c5c73e4417859e20ac72b8e8d045e105c75582ef05ae392c7438055019e096c07c811d07223a4c1cf8eaf1d561a7c74b80cf07fe09ec746822f191a32444aa858f1d4e147428681d50e1a1c943188415191e0cf444d872d903624fc39649559d561a7c06783ff04f62094746822f191a324442888cd1d4e147428681d50e4a18c420a8955067a323e23f844e9917257c4a0495582aa1de411688991136206440d88a5109a255486c4b6192aa259c49948dfa24a0cf220bc22f059e105c725805504b63a5c1c88e93073e3abc4158e5712b605543bc822d07fe209446f8b6110323aa445282a7069a0ecc73e495b8b1e256a5b0c699104a21445b048df91be2d86466895b8a3e3a9a466c48f0d4a163c24f4417859e20ac72b8e8d045e0b54743871d082e3abc1cf913510bb1034166482b845e01641ce825a882f0b3c74682d51d0e08bc38e909d104a3234648882b04b60e447498e97223a3a9c20b850a907f1f643754417882e398a285c51b0a1618c220bc4170916113a415ce8d05aa3a1c1678825045e006402e911b059a3a9c74983fb091e1a942c7822d0ef205541a788a51032237c24f43ff904a3a3411783ff059e439c753848f1056095c12a803500aa01647258e5705aa0bac7438e9f22360e7c7498eaf22263a5a415c3ff059e439c753848f104a3a3434a86b70d763aac75782ef05da392c74f8b5f073a0e4472b8e931d2e163c023910e904325944524735905621721ffc3ff1d2d19a631585288b1b214c4ad443d9152257c44843ff907e3a7c21e8eaf1d1a12041ff8e4b0e6a208433186690d4a3a9c873913105fa3a1c06082bf111a2064465883d1cae0e5c2c6483d9c963a7c41281eb0885208639a86b707fe392c746883f1d3e1204412822f0b1a23345b0825905fa0e5c7438e57018207ac01f8443119e208441e80e6919b0ffc7258e8d107e3a7c240843d1d5e209402e80591d4e395c0f5858f0886233440f89570fae1e5a2c6c7350d6e20fc21e822f1d2616345b0825500b20ea22c6c22d0e6a3a3441f8e9f0902209417e858d1d0d2d8e03c85d68e6b1cd48988e8d107e3a7c240843d1d5e3aac34f83ff1c9620946458e93072e395c0f5844316c6233a645c43d1d5e3aac34f88250ef2322c4a0881f12ae2392645c43d1d5e3aac34f87368e6b10f47578eab0d3e1cd45b1c82112b3250c39b47359d4e0ffc7258eab087a3abc34f8e8d107e3a7c2408b63104a1cd472b822f00b209641cb8e930ef22564472c7d70f1d210e472882d929a256239ac043091e1a7c0f5858f0886127c87588cc87ff3a3441f8e9f09022094117805516c20bec1848e8704562d8c12c83ff1cae0e5c749858d87fa4444200d105087d0ffe746883f1d3e120402a8b61061210f47578eab0d3e0bec7438711045603746478c8b2242163439a893d127e206440d888d1136444415f83ff080203240628613122220b4421813306754486746883f1d3e120402a8b61061210f47578eab0d3e0bec743871104562094890872f127a250440c881f111a213c4ab82bf0f2e000c00783f102e5448621e8eaf1d561a7c3888e8d223f1cbc86dc33716ba24fa5b1c6b10ee92d8611782570d621adc3ba483f887a3abc746822f191a20fc1ce8e571d2e436c02a830504ae439c3588ea71d52163c14f87d916c243f45b150db907e3a5c1c88e93073a395c21e8eaf104a392c01f90db21ce3a9c88ec48f22271a942c7910f893e21460aa8779045a237c472881910422294428895921b343641a650db907e0e44749843d1d5e08b417c83071d0e3aac38880c10d3e0afc4468819127a435a86cc79307ba05ca86bc7311d5520fe898883f0d6e149c5afc22f00aa0c141294a298e2208ac88e483f887a3abc8988ea70d4a123c117825504b20be41828307006a01647438e4b1d56395c11580c10e22163c15f849f111a259446f443d845e1aec41f843d1d3e0e7c17c8254887b20fc21e82fb05fa28a489885269453392c74683991d2e3a4c240831d062e394c0a58e7d02420a141d98a2908ba28b241cc83916bb259c44d443d907e1aec4128e8d045e439c12a825707460e6400c803500aa395c74b8e931c9607ac240843d045e0fec166871d0a4d10f61168155087a232c4668819103e2294427910902e20f645ae845716bd20fe35d88251d1a08bc743822b107e095412b83a307320e7c02a8e571d2e3a4c74f8e4b09020ff4883483f9d0e08ac35d8825045e20fc755871121b23a7c18990d700aa444412c888d11220e8c1cc8819103e395c749893d115205541a786650e614366743883f1d561c44115839f060a44c47258ea701821a8488c50d79d0e)) (q (ReplayFast.packedGroup 6 0x3a3474b8481114a3a1c00388251752054c74983fd08ae2e9a0a9ce8d1d2e120400388250cdd00364528e7d1d0e08ac00383ff04f6209474b82b30d62054c0068e930766098c441881b111e229c12f8e9f07fa427433882bc84bf097c4528e870456001c412822f1056395c0aa834d0ce21de415f8eaf01820e7c89b8e4a84bf2294743822b222224b41fe80c11d3e0c14725400d87fe0acc3588e971d1a08bc12f82b9001a120474f839104b60ca402a8a3a801b097c0a9800d114a39f4743800707fe09ec4128e8d0a5a3a7c337824b072e395c4a58eab0e22207c40c889911960cd441e84428cdf19bc5d4494b87fe0acc3b182b99d5a3a344528e9707fe0ae4003827b1d0e39f40a987152256207e1158881111a099400482be8cdf117422b90cc8a5b0e44867845d17510ae62438e8c84bf054c74b88a51cfa3a1c115800707fe09ec74682b91d5a1c5412f826304ca432c1d880091ca60afc446888f1032206c44c894b21b211fc2408e9f1cc6102c101847d10021d2212fc8a51d0e3ab438a822b000e0ffc13d8e8d1102220c40c881b1132223c15f80c11c960c1412f42b9914a3a1c115852d222219bc15c895a8cdf0ffc4528e87045614b41598007057e1c443b18eaa8a5b443c74b425fa25a3a7a0a9ce97114a39f4743822b1d1a19ac33786c91d5a14b44aa83b10766097c749895b111a224440c881f1132207486c84811d3e0c148898e4b02a6057c0608015007e395a4adc8a51d0e08ac003898292ab0ffc2968e7d1d2e2294743822b000e09ec7468955001203041308e4b11020c1440c91291d3d25561ff8e7d0d923ab433588a51d0e08ac003827b057e223c40d888304c2019c88d452d9cfa1b2475683ff0a5a01541258329147514b633683ff05661ac44528e7d1d0e08ac13d8825045e096c4ad8c911d3e0e444158e931cae14b40aa800912a932464ad83ff1cfa19ac74b88a51d0e08ac003827b1d1a120464882bf0012449c1304c919d1a3a5c240895b045e0ffc15986b104b639f44528e87045609ec412888d111e206440d88b711060fd413080090a5a3a4c1cc87d71d5d256e452866b1cfa1b247568e870456001c4ad8819111a260e15f80c52235256e7468e97045e0ffc15986b104b639f41d98e9307223a7c24089831cae0034003827b1132232c19a90e3107b04740f580f91c95003641e866d19223a4c00680191cfa001c1ff827b1d1a08bc74b82b30d62096c1cb83910732395c74f8eaf0902448c4468819113224f44a98335226620f433086c91d5a0ca472981211c96435c412895aa1c73a342408007104a110a41ece8d1d2e32447498019045e00341ff82b30d62096c1c88e9f09022294003827b2246223440c88cb072e395c8718e7d107a3a1a899c019045e00341ff82b30d62096c891888d1032232c7468e9719223a4c1c88e9f09020e5c72b90e3114a39f4743800704f619ac41ed0cb1ca6032c41e5123a1c602ec4528e7d1d0e08ac00383ff04f60afc335871521964482871cc911d26003405d8019114a3a1c1158007104a3a3411788811106206440d88cb12a6223c15f86630ce21c4475586b704b60e5c1c883991d2e395c74f8eaf090220f44adc95b0f29324600680bb114a39f4743822b000e209464888831036223c45382bb057e0ff433887111d3e3aac35b882b1cae3a5c0aa83b30699324605d852d114a3242296c8a51cfa3a1c115800707fe09ec412866b0cda0afc44788911036207c74b8883115214b2006c0bb114a39f4743822b07fe09ec412800d1d2624b444788911036207c44188a921c619b474b852d876614b413050e3914a02ec0068e93125a223c40d8883192339f4743822b07fe09ec8718262925b2294743822b000e444415f83fd0e223a7c1838eaa801b02ec4528e7d1d0e08ac00383ff04f6448c899800d1d560c4c38880cb057e394c069c891110a432a006d13322463a7c1ff8245017600a44528e7d1d0e08ac003827b045e323464883091c9644d4131826521960ec40068e5306b60d7c06983fb0ff61ddc3bf82bb06523abc4488ead103e1c5449686750d4a142c753513587fe2294743822b000e09ec74688811106206440d8899111e0afc38a8ead06523a5c7298481220944ce8918e9f01762294743822b000e0ffc13d8e8d0cd60afc44688191d2e44a644c912ca2470ffc05d8029114a39f4743822b000e09ec1838eab0e220afc447881b1106444c1d8826304c21b2403391219d5a446e1948e52a2270ffc122822f08160d6a887c88d10322264746848721b3001c1ff827b066e3a324c1c39721c63a4a4aac34d21f2098240bc817002922961ff827b104a3a3474b898321b209344aa84811d3e20ac1cf83911cae3abc74981550ef208b418b8e7d076622941a6495592aa08a400383ff04f63a3418e8e53224e1052882c121066943664c1822f21b21ac412d8055063a28ee7258007104a3a34729814b024228ea86cc3ff05660c6c3b9509d84520ecc1a54983863a3a3474b82f91d3e120417d8e4b07fe091417e800704f62094729814b0242260c19a88991032220420a8e7d054e0c6c3b7441580ce1054132485d9102259444c833483ab08a41328067063a394a003ce8d000e1adc75582ed1d3e0b5c7438679059e08bc1778e4b019e2172003c2cf1d1a08bc0038e9f05d6) (q (ReplayFast.packedGroup 6 0x6da0c0c18102f200ca8c9c1d90862059c0f84b5d82de18e43c68eac911f223c5ae8334a32306842fa81cea303192c8c0518f815242d28c6c64b22e5462e0518097006546260ed91878772461620288b19162460e4b488c4915f25b445751818bf6196a484c96d121216e28bfc7c50f921a4a8bec341077145ee32585750bee196246dc8dd11b523e64a888f8a2f315cc2945177810a06e28bac169036d42563db83d1212945ce2bc865ca2e30d0c84f45a582fe16928b7c5850c6145b60688032a2d7159c2a451698f861f9a8b3c63d0ade19628b2c5b70369458e04281b4a2c31ac412a515f8bc6155432a487391ba21ca8aec86d077222ce4b188b2a2b7247c42dc96310b545663f191578f821ef434951558b72215c4b6890892af257c4ab51538eb2150a890d12110d145462f3864303b644f40fd514f8fee1fd4349514d8b0a1fd43c350fd8b0243f28a5c5810c7e16928a4c5810b49168625085a0a28f03740f951458b0216828a1c1d9085a07c28a0c1f1227f218442c4e5383ae064472981faa27b42940db40b98322438a05bc0b7002e02e274bc6fb1d2d44ee3cd87a10d2544de0b48ead8afa3ab289ac6ad0f5d44ce1a18871213e2494464512b8e9a1d4c34951298c02073a891c3cf077144864b6891aa237180474941e183c2043410250d98bc215f486c49239246236649288d8a2271f0c888c5fd0e061faa4b5c96d12d5443e3818774a207047c0f750ff83720df40da50e98e061dca871c64903b607ea481c963120525be4b4896ea1b316540db8901920225a442c50d7920225a44354ead8b2a240c4b1886303e13aae366880a9d2f1efc32786ef0d261fdc3a6880a9d2706840e74e8d8b021e7c39086929d0f2494438486192d2218273ec86912da2352738c1d72132394e0f88e4b90d225b442f49838f7e22363d188818be61f9a43cc5e70ca908fe024823e905318fc25085a2904b0fbc2f681b88db71b6c36c85d6903f1a643e986e4801b08c436d800c90371a8c39847e5858e1a4a20ac0cf01f10ffe410887483ab223c4b3889b06750046008800707fe39c2008c4151d26001c7388227002239f418b832506463a347438ead1ca60b445d3889112be21e43f24011882a3a4c0038e71104a00440ea8e87000e39c440d8a3b10ea394c4b28329103e3ab2412c1d51d0e001c73882d11d1907560038e7104660c7c7468ead0d920754440896510ea209417382e505d2392c74f8eab081a434a412c4151d26001c73887e58022206a20ac0071ce2089c74b8e8d05221f944c18829104a21d44b28881111a39f486b8e87063a105472950d7911a39f43f289831052209443a89651d2e001c7388e8d0522207c51d9120975317f43f3488d8fca260c414882510ea259444680071ce2089c18b832506462ea474348299d1a001c73882e510523a7a869c71d019e0c0c16650cf866a395e5ae8876904b433c74f8e97000e39c474682911cae2092867ce97000e39c4746829106f6206a3f2c3fb1d2e001c7388e8d0522089c20c840b1d0e3a7c168837b103621d44b2888d0fca3ab438a82bc8fcb3a5c0038e711d1a0a4474f837b1d0e0b4440d887512ca089c19287e51cf943363ed86e49d5f035c3184ea9830a06b41fc4ea78c020742412c0071ce2089c11e823b0d4e20947574e638f061f9a72bc0071ce2089c1ca83931d5e395c35380450481260e74b80071ce20e041c18e571d5e08d44c14c918d721ea240fc715103d2ea67568e53174f1c544ae481b800e39c4113881a9477019c1138a3b04ca1984335823d12aa257251dc2271102220c4b2896710ea223c11e866312b9206e11e823b0d46206c75546578b7e170432b48cf929a233a4c1c15f073643a24aec0c5057d207e364881e92b71b243a4449f891e127a4aad0fb10e9239e48c88e6929744e443a44178a1e105a25dc4bb09e524d63678692925b12f401948a7891e163c24e48a5844e0b4406282bb1122257c43c8242907b21dc5ae8336905308d40038e71059e0b9c16882e91c963a1c75580cf21fd20960038e71006a01240228ea71cae167c0af818a9037001c738804900823a9c28f8e4a90331c3c39747ed817a048407147e5911a220415e82bb0cd6002413243ff9d1a0a4474b425f80b6167c0c540798e761a4a008c3691d2d003603c8278800f3a341ff800d1d2e1f9474f848100220a9c75488a51d0e001c13d825f1c960c2475587110d2e447a12fce8d07fe3a5c3f28e9f09022294743800704f60304897800d114a3a1c115800704be0afa3f2c3ff002200344528e870456001c13d8e8d060e0c147558e4b0e22030415f888d1032226419c81210646394a008c00d114a3a1c008825f8e2a097a337c82912b900461ff800d054e3aa400886c304bf0c9475641538fca17043f64011801a054c74f825f1d260ffc153822f00220c8c1928a3b00aa434c12d401187fe00341538ea9114a3a1c1158007073a0e7c72b8eaf0ef21a643378819111a24a415f80110ce919be1ff800d1d2e0a9c75487d90d3209ec412893112a61ba43c984c72205097e1e090ce82a70ffc00682a71d523a5c003827b1d1a12040a9825f07323abc34c87d90a5b0cdc3728443913a0ae64af893484bf22947438e9307fa0ffc7468e9709022294743822b000e09ec89782bc83cf079c0f2803282a7) (ReplayFast.packedGroup 6 0x17540e95241833a074a91ed23d0b2948fe8e0923d8dda48ee48e8654a473076c84846118c2207e232dc5ef0cb548de03882ae8bef17dc2ba865ea17b18f485e515ba2b6479a91ac19307ba45d2919c85b11ed48c63828152a45f12d4081922f11ed480e9018594a45f237426c516591ba135a3e6c4db09b2163c8b2427184e21f3436e520fa41e2302916c823114147e68fc81b2a45701b405852298f461f9a8d3c789234d489e02980f8a44b16e447784d8a44714043a78542a4271a0c3d341a5834a484a47bc86d11ee42b2910d17f1015487e27f8524a43b064c1ee81b8a4371b944878932a18313f431841a98352430290cc19103ae07e290bc39f0569485641389711005484e1a98160a42321fc907c9150dc946ce37688dd10b616540da87890b6e46ca906c78f07ea19bc46047b189f6150a3d5c7b10cf61eaa905c5f90cbd433e867908ca413184429d5207a1be4232902c70709dd480e48081b4a40318ec2f78658a3f31f5c2ca51f780ba1af412d51f5872e0a9c1e451e78c6e47fa8eec5d10fd5474e40b88b6a36747e426c516b8ba21fa28afc5070c61454e31e86588cb718ec32d513787b247d288ec04d00a2168a884c1a9220f01cc2eb50f58956451286ec6b30d6a1f8c2e884eaa18701642d350c1834a00ca858c36d22393a363cc8e8ca15b19148fb4e538bea47722acc48f0ab125e630091d292db18e48d949698c92394a4b3c639226d21461b6885092cb08c487a49638456441a4b0c6432161257e1c591e692bb158c8a949518c9a45aa4a7c64322bd08fe354823e929b08a44ae49498d42127a49fc3ed218524ee116910892570a3c8604929844e4372492c5f5215907f632481fc84c308a4130434d845a0d321a5c22d06950d3e116834e869308b41a4426584520992134c22904d1098e1148262857f08ac15f42bb84560aea160c22b05810af611582bc8937123c24d449d891e127211ec2270479090e11382428a77191429d45958afa16522c8c57d0b2107e632481f883ff19240ff48038c8e200a29fc6450a7d14f6322853c8483089c120423b844e08ea432c92510c920764af881c909f257c427483192be20c245dc95f1175243e4b3890e91c3259c470484d92ce213243bc96710ed24664b3893e908b2544422482792c6209a0acc96302b1242e4b1896091e725a447948d392da242a461c96d118513e646984f8922f234c4a7491591a624ea474c8d311d1210648c8840906724644194913929a25e245ec94d117919d64b28674902f259440b491192ca252233ac9290ce9243e49586748c27245c309490d922a184a485c9110c2523ce48986128b7324342dc4849921e16e2413c90b0b7113e647984f882b321240ac4015904e005240ec81d00294466170871104564462133c22904cd07ee32481faa3ff179c32ac6430ca916862f8863f0b411f2632787c8a38f18048e351fd84324632466c04711992e9e1158ba6a22f0e6488b425b845e096a12cc22f04b112c624884b08f0f16143c341618b0e058212ac22f04a9095e117825684a708bc1294279846209e232ec64b0cb9196e325865a8cb3192c32c45a98b0216a22d1c5810b45169e2c085a68a8b19342a2465f8c96197a262c49309890b3611982cc8a8f19342a345438c9a150a2a4c64d0a91152e326854a9017193c4054361846a0d821b1c23506c50d7e11a835e86b708d41ad435d846a0d72847c235211d47ee0d090a2840b1944102514d8f8a4532869c23321a51c9e11987268ad317dc2b451f98dbe054a8fbc1f90c2214ea8fac19310f3179c32181b922b621e28a8c19122a147ce38187e2a3e3012c05751ef8ada13b2755c19307791f263e48eaaa3db1b3c38551eb8c7645ea8f4ce491dba0a3c78351e7870a0e347f451e58f7e478e3f387eb23c31e6474b51dfa30621aa8eec1cf03a605dc8c541e18ca207828edc4df0bad43661ec819321b147663df87ea99171cc4471cc8b11c5475e3c48152a2cf192c8b351d5834207428e9c7bf0fce1fac3cd8e96a3a345040d9519182fe46428e7c649032207ea8e6c63902d2450a8e5c54f23714586117916091db216c0dc48dd92c623b22c9c57d02d2450c859859291b302241f591c891af122446b81b890e321c446c848890cf237443351c98c7205a40d9913f228521a6434896d06662354244496f8dbe1dca454c95f115123164b788c4a38f1f0c3f551718fe645c285dc207033a1944089814f040a025c05181df217545ce325820f22e5471632787591016174408b916aa38703cc01951c18afa164a8dfc64b0cb619648dec579043546ee0b490d89eaf3d5c77a81eb20a946e625a84d89d5b18e475651b78c021f9a8dac22f074d46ce0b78eaca3631efc3f351af82de07c28d2c3a7234a0ea2411c0151232208a8d6c6ab0d2546ae0c881b6a353020c0dc50918c9242428d3c57d02c616528d2c05904ad468e05481caa2a712e48a94905924a2412423c8dd108d23d64b688f48377012c07c41b3837616bc0d948d790b6235a8d0c57d0bbe05bc3c686390b2916862c085a09053160441444a38946149a8cfc5c30baa1f9a8cec7c10dde1f8a8cdc5d70fc61c0c26251998d0a00ca8bac5e122e904360ce8651040e08140e981cf021a4662854d00f054642a28ccc1752315465e0b481f08b4b16042d25195a27e)))) (q (q (ReplayFast.packedGroup 6 0x16dc32a912103f51b863db86e10fb94d467778fd505ea415a9a7c77921394d3617e9320a6534ca47f68fc3051639ca994d32904fe0a5c73f53299d320a0480c4e77803a00ac07c4e679cee0a5414482a11ccd39de994829b050639da994d3291cd54d2e7ef82f11df13f367e6903d1fee0b4482a4fcda6960b4c1728fcca6973f6c16c902e9daf3b5c7fb8f0705ce415276bd34b1dea0b9476b534b85e20bac7ed5349809a02d29a3c3af02be0d8a9a2c019005206129a1c017004606129a0c28305123f5299fc1c3015d4cf6027933b8d6e095a91ec5db24794ce63ed8efea66f1f6c81b418d8bb6063299ac43112d94cce2ae8658a6631aec12a532f9d860b64760532d80aa094a959d2b310d503460689226a65742bc0f9523b90c248ea994c28f1f7546560c985e723294c9e31b816723a14c96068930b01f14c8e2ef8b5ca6431adc12a41f580a6062a0f6c1ed0c1607d229ec53d0c0f181c32a44b98e0e12e22a0c7750a821db298fc05900ba168a98ec7590ace1dca98dc4a125d94c0e2af9302877708a411683baa6331bcc3ab87728c1b21bc47c886d0c92040c25a88270c1a14ea98bc4b5104d4c562f681b6a62745248a2815f00b6060a988c5770e0e13ca987c26f0db9140e2818032a61b17c4414530b80a6015c2d153098d560ac2983c10f022200ca982c0a5013200ca96ac05525a9456e8ad9174a6071d6427d87730a861bcc37f85d1251921e62aa8878a603158c3ac8772a5ff1b9c48a887ea5fb170c2e984f0a5db02ac9765279a4f2126a97dc57702a146863a18774871f46840b7843106860e3a97ccab906862afa97bc8331271481e19f86a3240e22728cac1670c6e44f68ca9192916b44f445a9238a31b18f48c652f582d217840eb88aca30b0d0c8c2913c95b7064c0c88adaa5e710c45fc52f18eb61db2966c63d2599489632284b5244946ee31c819323754bbe2f68085243944f60cc9094916b3a1c45a48ad833244f4848438f915a0e3a976c7070aee13ba975c7b70f6a303a974cc1f101a306a971d2e325d64ba481482f11dbd4bae16882e705ca3b8a974c2d905b63bba971d2e31faa3b3c16f8fc4a5c74b8c76682eb1f914b9e16882e905ca40fa972c2d905ba415a971c2d505a63b520adc15b035540ce82d8ef905be40ca970c05917f71aec12d4bf597ea20345fd52df832244f48e752dd822e053a43cc08510f1485625a921494fb06640c98a7ca5b71b4436785d6a5af4b5c2a252d98c6a1652564c5db0bc2177456452d78652150a96ac6b70612096a969c11504094b460c981b6a59f29a44068a62920b159432e48ad920a22b2966c56f0cb941ae7ae858f20d54b2e0c988b186861eec8b888b107714b26885889a897312e42b184f295372f2454d8a9ea56721840f94a9b97722a6c108821925662c02963c8030e8e1db2962c191017221b43eb885b22e94afe8a081b4a5672d0c0c881d70bc205a452291cf10da216c0da808525654a662fc9166831b44849484187831a006c0c351b3811207648e84b41a192426254dcb0117722d0454f8a9b17964b145da9299179605a431c87c322222efc8d98a45041a2d0c0eb8191257e1e240fd815310da1c1496351b3810a253c2aa91b2a58f2d9442d808903694b165e586470f764a640c981690c724b140da917507b22d9438281530f12165495f89070dda2d0c433891d041a116432a8a45176e04b40ec81eea58b15f442b885910b62424376891f0966470432a84970a9a13245df92978bfa1c0c2754b41953e2ee45a0846117a12d065808169153618e42be8bb916822f2c5e78bd1176a190c3db92350c9e064c42b885910b6432448486ed123e470432a84c9177e4b0c5a1820d252e2912961c1d7239d2d065e58bb916022a6c5a0821d08f62f42960ce9702a52d0608e820d16822d0c0b4863917a22ed422d87bf176e48e4435886d21921bb442d891b222247040da8655099e2efa95fc1d702d218e495ec59511fe43248e752bb8ae6052a95cc01901614ade3c492038bf245a2881c19103ae17840b486392406165447f89072192219c88181f8a56b07ec86b8594a56715a45df52b1a46a4abe8529098a55b015407c52ab8aca1d743b952a98abe1dc28d9c91d2366247a8d4c3f123514a9e4578856a54b1d74951c55f0a8d4a86895880aa53f1254318529ba5362f2a94ec6bb0f4d4a6e5e89299901a2f3a94bc553178613ec4ae529581ba125c29252938f7e4442948c6350ca94a3e3ac85428e031c040a9528da29e202a945c05504b54a2613582aea50f0934157528584da0ab2941d0c901714a06359927f8e321a4a308c1030c2214f293ec7090fd52f1608181f89683064c0c88a3d041a2d0254dca9b1532179c5e24a9b8bc2176c54d527b810644da93cc8e910fd49de2fd916691f7202c3a388fb0a7d49d60eb81faa4e713142eb48fb91f621cc0fe52718d061ea2937c4ff0a5549b63be87a8a4d7067c0595269819603e2933c4b90a8549960eb81f0a4c702740cf8ea6a4c31d64405525f8c02495492ec5d5039d496e3168528a4b3015c35c84b0a4af040c0fe52558c02494e38287eaa4a312c435a8528a157157c855524fa2421952926c0a70395492e3df880aa493029c0e944f98b7e174c0e8401589f20052923c7010d25491605690b6a17f0e9485f83aea487) (q (ReplayFast.packedGroup 6 0xafc28f8daa945728ac7194b7d81fa041c1678b7c92fb08ec4be823c96fb32fc1b28d1912fa2df411d497d8d4e332c34e8cc30d52330401d804518c225f46504d19997e0d9411e8b7d90ee226c88a40fd820e03f41678365196234641878d9b16fa21d489c90fb1b3f367c6ec8325065235dc51d8cdc9b3f1c545d382bf19ba00241918d63944235da68cccb1020e0b3c1b283031baa1a8c11e887522720c7418b831f19ba35dc6ec8cc980ce2882663c70d0e5d32ce13182610d92019c6ec832119b92df611385cb0b9a173c2de823f0a3e1f3a515cc971a3238fc715897d8b3e4d62083c0fd194e25f40838a2b1ad6352c6a387631ace1c44167899b066e226487d82bf018a0ca46694a2b9a8e0b3c38a8a2b08fe112c1878d4b16fa11fc38a864d0ca2032c1918d430d9232cc08e811b00c2449c1324cb3a6e60cd40049124993f22141324a2b9a8e352c64f832319a60314167864b0ca228ac9ba4c9f859e352c327864b0ca2350c3648c9f089211f41d882632272226419c8a2b823a28aa64fc6c91a960b3c32786511aae327c1fd848508fa0ec4656d12704c5327e6a38715059e0af487d8899222a355a5beccd3018a4dcc0948a338ed2357a510c6c904c9041e08380fd1466329a083c0fd0c9619440838a2b035a358c167836508fe352c5108d52820f03f45be8106972f1c549b94a218fb628841fc4b7d8426347a519c64b0ca24e5468f410781fa041c6534a2b8442347a083c64b0ca2041c68f4a21866e22f444f499b890e354a4bec0fd194e0b3c17f8d571a96266c18e8cd312fa1b2403382652272226488a499b862e350a4c0c141055925f618f8d6a81fb0b3c12280fd05f64e4417e8cc714420c7418b831f193e32a466480670d920994387888b26da245c081874a905320344db8d01174503f607e88290e860c4a414c82901fa4e3c30f864b0ca2185422583070442051c2944829a71e192c2e786510b7a20a4225839d020120a607e8cad048a188c3108cbf10520e5c2128cb307fa2e02414ccb718c2173c2de899b194104060e8821e81fb4e3c12286230c42192c18280fd0202371c414897d16fa10946df83fd16fd25f6328864b167a19345cb81411466040c66e80cb273120a6080830501fa4e3c122864d0ca220a44be8b7d02822cfc4c08a3692fb371c3118621084a36fc1fe897d01ea28aa5becc7b0b9e16f45be499b83a22ce2414c101060a03f49c782450c9a194466e81370196046c0368829144231ec6e385cf0b7a266c1fe8dbf16fb0e5c6e181d11a0a2ce60d88a90905309144144aeb92362cda080c245020220a2517c6230c4228ba414c0f5146d04060808309048a08bc4148aeb16722df466d4d018b9a16f45cacb950fd5336e3258b9e96fb076c0fe887312ea1fcc310861f0b9a16f45be8b7b0f76203440187470e5226dc5d1876d172b1f9c377913a96fb204422e8b8c96771e8c9ab4b398c9e2e9259bc5db25212bae122864b173e0c14122899a95b31a4c518c7510e5128be1a8842493372e0432686230c4218542de842506a20e5c1cc914917322dec5ce85530332176c948912103fd20a61228a20820303f49c7824502020504414899b1443194459f499b8c9a26060818b9892fb19343288b3702062df2414c3090c9e192c51c8a33105220445164101a71e03f4080847f018a0c241678829024a325c388912f057d20a623f80c5059e4dcc19a866b0e221c5444e8885219638ea082c125146d04063258651020d03f69c782450c9619449c9939701fa31dc0808cdb024a0414083c0f5044104161098a36820319342e685cf0ca216f409b80cb023601d46b98da303a20e5c6cf83c901ff0ecc5bd40fda72e06b4122824f06ca193432586510282070c1108da301de03f49cc8cda81fb1934328810101fa28840828a2e81fb193432880fd01fe2ce2080c47f1a020b3c32686510c2a16f408380b300c201c46b98229105204a46d785131b56168c19b848f008e2274080881d15d605945ca482988fe0b3c327864b147228cc19a889d117620341fc41079a02193432885bd1052266c5108981145e284c4be8a31020e05940b6922d0669266e094856b1b5d0406081810113362b6459d833702ca48b29cdc91511154e66036811aa72f192c328939581ea08729c9cd9b27230bec6584e3b9c760c946c85373a6e60cd29c7c2cf19460bec18483051a4a34ec69a8d291a62120438883371132226c87d8919057a0ff469683991a7e4e3634f872ea7171c541b282cf0c9a192c2e786510b7a4ddc060811d024204ac15f8221199e31ac448806d21be046c00c93891a3e0e7412281cf015d4e26020823aa70f192c328811d044234f29c0d3811c06370c14a8d52a70b18043f5538386fa0e047fe5381a702374414c8d4aa7030a4414f8d62a6ff0a5414d8e88a6fb17f430080b482b706fc0ad537b807642329bcd0e10e614dde06093758e2a0ce49b9d2c9057d4dc619c936f907203929b6c339224b4494132536b8cc219ac3985369811e4d9e4748834a6cb030415f4f5ba6ca3d6c1c38fe0a6cb0dc41b78f42a6c70f3c96553618baa0c94405535f8efe0d7a9aec38106d63f42833d06707020dac7f250679fde0dd4833535b80de06fc9a444bf8eaa12fc2a1535989ca1abc02884b0a6af18040bf914aa6ab159c3b753538b56) (ReplayFast.packedGroup 6 0x4e3c22486510c9e112c23e80030b9a16f43958311062e4e443c493958fce38aa9c8c5cd0b9e0f241ca8d971bb94e3e22486510c9e112c23e86230c3e17342e78615045e093c17c830707220e7418283c912fa058413980db00661244295538b8da601c413c53878e220afa9bac3d915a94dbe46e91b8a6db2ccc59a880d166133f6685828519f94d5e327864b259f4b3c5334e359c6a0a7c7054e2b8c9e192c9ab8e2b18b6204462a53578c9e192c61b8c33101a30d297fc64f0c963034605880d181d4a465d38893119e10fc1fe83c11b7d48b669082851a61335e66b828519c5365e70782851b2d449609d848c992748b48928c92a45b0a8414e8e02a24b0a7c1508c82a243192c328821e9caf355c6e3827d1b05388602680b2970700fc0f58b829b3f0ff44b14cf391320cea64dcc61193631dc09081d5174d32a665b82851951339e5d1880d173d206e08f80fd80c6022a05dd0a11005000e05d800301ba03f41868245045e0c4c39d881a96fb36fc1fe8401057520a60f58af281fb03f400182cf06ca20a4122831d062e0c7c5be8d4b19ba35dc6cf8dd896fb11fc18e8317063e339c5be83371a86227486f938899cf35ac67993891cae44125bec337113a437c44293891992334a414c2c7105128ae1d98ae2905308cc40dc64f0c962e7c4148ba4820f18542de83970732452207ec81b020e02ec00180dd059e0d9418682c3062e0c7c18e8b7d1c4228ac2408d5719ce367c07e4a2b9a9628ac4a593889c43354c6718d7f1b3f4e246b1c94b1991206e5c6881b020e02ec00180dd059e0d943258651061a0b0c1628d631336087c11a85cf0b7a029c0e882ad02be05ec135826d06c61a3c0194d638c9a194468f8d29271221dc44d8335023a04ac71d93991ac5206e05d881b020e02ec00180dd0b9a173c1e4831706192dfe24184851b85266e32586510441206e31186210c9e19445bf847c820f266c0838245045e02ec00180dd0c4618846cf8425072e0d5c40d8a399a6a34a42408d309037188c30f864b0b9e19442de821f044206b40e8811d0276036c51c881a9b3f0b0c0834cef8c96173c32885bd043e088404b81d0970743b40714b7d9c422df46ec499b820e02ec311862113360e645bfc2c30849266e122864b171216f43278b8f0b9a266a083c245020e2e324cdc80d0fce2e2a083c0bb048a041c4cd842d15eb37dc2438dc695df04ec8c582c501b528e632589b990222e7a4cdc64f0c962bbc4088af4820f0914327864b16fe20445c140bb8896112408380bb072225f62e6864f0b9e194423e8323079102ee08380bb0896000c6a58329063a35ac9c58d46820f000c05d897d0892112c16783650c9e19446a581071c76001401f8cf913360e841c983351ade353c44e877911520d341d8847c92fb112c122839f19b62e342de85cd10261f9c5d1481b8c9e173c2de8a39152626e48c581d0820f02ec2258003059e334c6a580bd1c76266c9b78334817702ec1b282cf00064e2443b889b046e112c06e831112fa041c40d497d86ca4e2443a90fb2272367a05dc0bb06ca0b3c001938910fa20cc43a91390082112c4be831f1bb232cc6bb8cef06323372677c64b0ca2018c08f808b035a087c6944cb380ca2882515c64f0ca211f418b83b1196635da4bec0bb06ca0b3c0019389025625f205dc365059e000c9c488771136112c326865119de448451580bb067204749cc8e3aa24325f46b1c64b0ca204741108c6a9457000c06e823714561cac22582cf062233bc1628d629c77192c3288e3aa22b192c32880e51c7704740908221199d358e1b2938910fa43b4020864d0c961944072811d024208849cc8cce99df000c225804106ca0b3c9c4887d21da28ac71d88752272366c6778009017a337419083191ac6376271dc72b046e36de06e82b7062128ae0018a2b192e03041b282cf271221f48768041089633be072864b0ca204741108d28992f37541808d9a94570d941678003271221dc44d844b0c961944083881b12fa04741108d3a92fb21dc44d82cf0671206e16783012229041e00180c106ca0b3c9c48877113621d487d91390892112c327864b0ca211f41d8938b057e19ac1318339023a4e1c11083251a41000e1678365020e000c225912112fa0c2c17f8a2b10ea44e487d8d9f1036325c6db8ccb19de28ec5d38e3a9b3f367c6cd481b859e0c2c5158877113621fc4a382ff222a1c4440d51158c96194419c811d04423492515c227047e08ec11e80450d3a1a9c515497d859e32c44be887711364452890d1211962448408382cf00060c2c17f8dd51b361c44351836500764de411d512186ca041c167803b047621dc44d88752272000c2259115067219343258651023a04941108ccf01960ca4191811b1a7a34840308a20a22b0b3c19c864b0ca204741108ca29c7f01941334e2b8c9e192c4078d1990263162665c64d0ca2032c68c4b7d8902382a07ec3171b05000e167810701fa2df41b28003199638aa515c6a3145538ce67381291c2938ae167810701fa2df41b28003066e03f4325865108fe38ac24082211a6138ae3258651044234d26d7c70f103536ae38a82be9a3304d49cc4ccb823a0ce2660c69d0d864bfc11e4ca18d861b9a001c227059e227444c90df21f608fc11d823d000600ec02286630d3a1a9c3518a2b0606))) (q (ReplayFast.packedGroup 6 0x9a24c9c003000a0694128835308ae28c44ed92ff000600140d284570c82381c360864f091a2bd44c98a3918a52bd6327864b15df4ba460e4a399c0e0694002848d0d82193c325865113262d6c62c92390eae1dc4864854d15d5264e325865113262d5c517c80d16b1264e3dd87f31c1e1a7c0028003059e066491c886d10e6216c459897507720ef41dd880306821de4143870f0752320c3978163038624f40d989930ce9190632686410c9e192c32883db183a316c5ac8c551892314491c87f30f76076c0cc86350bb615f45174a318c9a1904327864b0ca2317c6e18ddd0fae4bfc60e8c5b16b231546248c5124721fcc3dd81db033218d42ed8a2f90d621b447988270a5e4d4a4edc8a504f6276c13c8a331b2e1c2c5178d7f1c0e0a1c34f8c8309ce1dc4194831f19ae368c0629118945f28cc30f8615053a0a14639935909ce148a4edc27b13b628cc6cb870b145e0a741428c73013e1f5c9ba92fe945f28cc6bf8287190601b404d84e719ae4d5c0948dfe93b709ec038832519261dc42b5870a92fb34c46b5829d00e231aa452c27b1b8e37dc14f829d050a3864643938b1b050d4e22e81a48617282c40689fe84eb188430f8a30834b38ac51786510c9e09d423e80051b8e0d4c51c8003059e0d940d2939d062e0c8c5774275945e10f4715830b034b00141a98a39034a0d4c6b58002834b17342de827504e60c5c19183250fce093c11786230c42187c1d181a513ce44ec01987290612036a185c00506a628e4517800306ca4e7421e8231062e0c8c1e0830d061e25f428f88a5061525f60028d571a9e351c1fe89d50e763402452c2910d5201246fb8da319c637841fe88a486a74484002835312532dfc57a443d8c9e194423e435386ca0b3c0018005145e10f4327865112fa11f41a985cd0b9e16f41e4823104e6276c0e881751251276e2e785cd079209cc118862303860694494c9e712510d4e00185cf0b7a08d41e083531a86041c1cc83971b2e074467e935913b62b666fd82851b0d25f61b282cf00060014517843d0c9e173c32885bd1b8e11f44be823507820d4c9ce810707320e5c6ee81d11a0a4d646e589db8b1e276c56c497d8ca2193c23e85cd0b9e0f244be831715df0c9466e8d9b2522376221ec64f0ca22bbc6e38dc31ba211f414682a3076235dc63d8323062e0c941e081c319ba366c6ec8dbf087a3412577c64f0ca2324c0e1847d076228cc1918317064a0f0471a8aef053e38646f58db31a2a10f46754aef9bee342c6718da31bc210f60aa8ba707fa10f41a44a33946635fc1448e0294670a1414f8d8c945f001431186210b9a16f4161842514660e645178aee95b31f3c4cd4a2f8c42001431182c3084a28cc1cb8c97145e0fec001827b06ca2b641898d6f1a6a349467a8963194538ee1ec92f49adf192c2e786510b7a448411081d1027633e256cca33061218840028623058610941cb864b0b9e19442de8ad9224208840a081d095b318840028623058610945198251192e0d6411a861f13ce2b6400186d31ad748b469446858d0a09dc0194d5b809601c4057827901d6466267cc76319a60cac677c6d304f1325e002864b0ca2325c10f8a3899a701c4036832a992f18840028623058610941ab8235145e000c13d85cd0c96173c32885bd14660e641cb81cf03a20884677813b0f9e0504342831304f20cac3b18aef8fd238aa519c621000a188c161842506b208d4517800304f64e04187939d0d561b4c13c802700f124a6311861f0c96173c32885bd043e08843e781d102f600cc162810f01d6036a3e7c6230c3e0504577430b8b9617342e785bd1ab61f3c1488dfa85ff040c667400588921944327844b08fa000c1678365271e28cc64b8d4b19620c2c17f8dd51b361a8c494939d07620c8c19283c119ba37640028dbe925328cc65882ff1b360c2c6ea938f1a961124328864f089611f400182cf06ca4e446ee8323064a0e8466e8dd91a0a24a45d34c9794661124328864f089611f400182cf06ca325c1488cd327220c8c18b83251b46383c65b8ce31c160e841858ba71a16381c494c89121be24a2669c00305224e3c22486510c9e112c23e82cf06ca350c35383b106460c5c19283c11b4637846718e0b000b1de45d3889121be22a412180050699325e519938f00060b3c653830b05fe359c6a38c970d3e350c191832519a635ac5d38897128e426a64bd38f0892112c5198ca70616359c17f8d470ca2193c23e83b100060b3c1b293911ade0c8c19283c10742334c6b58d4f19f22e9c0aa8891112e22a44a3834d0cca426a519d38f08921944327844b08fa0ec400182cf272e28cc9c88323062e0c941e08c971c7635bc6698d471ad60e840628ba719f2225401f90ed222938ee00182cf06ca01041488de11c1e338c7058da307422e9c71d8d0a992f0b3c1b28d4b1b7e377464b8cdd1bb201041d08ba71a0a38ee448815521be22a41218665069928ce9c784490ca2193c225847d00060d9406e827b059e4e049ce8323062e0c941e0827506224e7c71d93a119a635ac6a78d47018a1de45d38891112a22a44208965021614d451953a180821a9c14882431b46338c705887521f62e9a9cfcd4b1b3633746ec80410d4e2e9c4aa8242a73b350c6e18d4b04fe35da6a1d39d1a860a446bf539d850a09f46a9539781ba) (q (ReplayFast.packedGroup 6 0xc743bc8d211a7a333c84e90f919912ff66948003034a2ee469a82ed1a762fdc1698d251a62434c32685191a6e31841cc8d2d062e0c7c18e84691a4234f466783b30a6a2ff2630c1a500062ee46948d3505a634945fb82ed1a76434c20c83a898bf188c310864f0ca21094135847c97eb000c0d28bb917ea095c02a8059009e04045fbcd291a6a0bac6514bf58b9a16f435d939496ff173c2de924896fb339c5d24b2d864a0aca588c7290d252bd66948d3505ca347a495c22912552b66136807a87ff0ffc1a74abd80e202ba51ccdcd05ca3852345c233059a1a2c0194a3385a2355a518ce1d1b8e0ba46ab49db80aa4cea4c9c6b112fb015412b492992aa4e22452c779069d20b64168cb1197e0b94653482d905a352c1758d56905b0b9c1788dc686a72f2c4088bd0834b0694494882d114a11fc2e6864b0b9e19442de821f0f9e0d4a4acc3a10fcd22963278cdb10222e921a9c35303a120b6494847f0c961944416821f08fe000c452939d02c21854234844e914b000c2e785bd073a1a140e8482d88fe17342de87eb1c551f3e32586510442029c10f46858d621a12080c64b0b9e19442de81008d0b0aac320c04f04ad1856154938a86a70e849ca426985aa4dda0d2cd29090e34c2083cc870526355a002c6d704f1000e2e685bd020e1fac134822f034a17342de8107000609ec310861f08ba0d4c3698317064a09e4013800506121ca489d87e6800b18541a9800304f6069422e86d304f201c41918325062e00144528269020e11fc16783650b9a16f432087e707320e8c342829d10591a166f08da31b3e342a320ccb7053a318230ac353000609ec0d2845d0da609e4038802706460c9418b8005114a09a4128822f020e0b3c2e685bd18f6366c6ec8cdd018a2e9c448889512ae43b430a83091962047c01b80e303d634141d187e68c2b1f441b286210c3e3754394913b0d2637743bb869f0f1d0d4e3208d7700060d4c0d2845d020e187c2e686150b7a1f9c3d193590f9e1a143b4852a8f9f370c13481070b9a16f43f383991b7e0ecc0018005114a069422b80dd27260ff45fc46858c3e1854292464180060d4c00281a508ba09a4127810704f6173432082fd0ec633e4669848d02764444059464180060d4c00281a504d2093c11785cd0b7a041c13d848d0fce1e8c9ac91110c821a143b381470166009c66982c71a011a166c482851bfd190630f86150a9a148a1a9c9591b8631ec1458d7684d30694001827b04d1041e0d2800304f6041c134d381273a1b4c0b0807108ba09e20b0c16104d2352c14b8c7a84d30a741488c6e82c3370c6a982931905041e0d2847f000609ec167824f06a6058417e830904d2041c6d18cb7018219045198c9300e209e436b8e350e2a0afc87d8899067604841918ce28c83368c060847f0ec6382c38a82bf21f6226419d811d024204ac0978ce3190637fc036840189ce02ca083c26902c20c2417e8003000a0d4c45281a508fe09ec167829f053a0a1420086850f9e25f4200826902c20c240018cfd1952000c1348959059e00141a988a502c20c2414f840104f60bf414e82850d0a0d940d287cf08fe258c0f583fd0c82041c1cc8d9726b22b642c78b0f07b62cb24bec763064633e4416cc9b18c91f3e5198cc31a2a0c8c19281eb007e33ac71a87ed106e2e9a342cc771ae64e2c6d94401800609a4142829d053e058417e800506a622941cb840107b6069422b800304f6193c32586850c820ff45fa4401872e000c1348285053a0a7c0b082fd000a0d4c45281a508ae09ec2008bf70d0a0ff43204401872e000c1348285053a0a7c0b082fd000a0d4c4528003034a115c13d86850c820ff4200464198fe37ac3208d7a8d0b31dc6b98db30c830c8c67c440180060f6455e817f0c8109a60b0830905fa000c0028353114a069423f82cf06ca366c65880c104d20e5c5be426982c20c2465882fd1b36370c001800506a622940d2845708fe0d94682896303d60ff46df8107073237741348641162509a63eb8dc282c3000c0028353114a069423f82cf06ca193c325826907320e8c0b08dc31baa36fc68284011b364e4c0f5868507b62c444068b168d0b2c4c1d983171aed100638883fd08020af20b0c2690732173c31183a302c20014127822f0f9e20b4189897d01de1a124bec3a300060d4c13d864b0b9e19442de827900e2074407a821d12f920b618b87cf80060014127825106a609a41d183990b9e188c0b087cf12b220b417d8ccb065628cc30f86150ece148a416c61f0c2a14aa3e7c95919fa28cc452822f04f6193c32585cf0b7a1244272882d0e16073c3e787570166334c03682fb19ae32a409081eb1436287c4068a1892b325641428287190525666bf829d18e520b630f861509ca02dc07a917884d3000c002835304a208bc0d2847f059e0d9431085cd0c2a16f44c98589020e45148a48787092205fc0bc826912b220b470382851b21256613d86210c3e0c5c19283130e52356c34986d3192520b65198d970d3e276c6f087790f2a20b44ac49db84f60a741428d7b18e61de42728795016e20b408e889f067509a62de8615228a12442e686210f0e45242c48005000622940d2847f059e0d946e18ddd1baa36fc34f87790f2a254c337913911a210fc1fe8d9b058e0b1418b8693030235dc36080610766) (ReplayFast.packedGroup 6 0x186c2a185d11015026e25085f1125a026c27650dd894213ba857c3ef25bd429607a8150a12744c41885067a2ca247a7ebc6930e7213f416487289ecb1eac315861b24da12ac35985229ebf1d6c3e54f5b886e2c6a648c5a3192245227a3c5770ee93c5e16183109df3177c3c681d702de10dc7564aa387ae0f8c1f78aa29d6f0f5c1f78ab89ccf13841594e358aca4802715c5c710152f4e128830e925b124c496490587d20f745e946578eb2159448286570cb11f2e3e5880a9c2b1c1c3b74e0f8eb60caa705c3af0d66321a703c26d056122b60c888ad21220dc48ae4e03815613ca33fc67f0d221ea26ffc089037137ee02a8d769bd719dc9384de1a0f60e1c7f84ddd9eb63fa483283751ec5376636d82789bab0f6c5ea4dd1862e0aba6e6c0a925f5372e413890c9b87016412c4dbf848a0eba6d9d347074d368e33c867b0ffd367e0af83609b371c741664d97845e08cc1864d91848a0c526c6c6b704b136263be87fe9b0f01b40574d7387820d8a555cd7315560f9c5464d7fa0ce3d947a383691ebd356e3bf8d5a897b12f427944b98be212e26bdc6b704b535de35d82589ae70fa41f88b6c8a031d642804ce390da216c6714d6f8d8643526b5c75d022e151a280c95d260218ac28086fd2441359e6b382b4942b28541228d67a46e02c267cc56319f1357e03880b29ab71aec3d44d4f845e0e92412c191017242944124d4b8de61bfc8a74d479fba32dc8184d4397c21e346174d3f848a0ab269ec2cd0cf2096a078c4930b06175a075c0eb01e200ca69dcef90b1e3aea69bd0511fae0bcc82e4d358b7617240e74d298b824972692c19f00f52b6625e8ad89a43159c96e4d159d7e3adc1748eba9a1708d411883c89a0b171c2c2836107913406828905b0b1e3d5267ec4bd00f50256036804b0165024e0498001012933e63ae926699eb0ebc1d2877f06c526764ce899f006533ae4d289a70065152608b87610a91330614a8cc08dc30f6c3704ce783b64612671c5ed2351337635590dc990717b46414cdb85aa4d9266bc04d267d333e14c937e99970db49a74cc38c6a48f265fc385270532de16892e4996317b490e457f8c6e49920acc57f02b131de3278c76995318f4999415b80de056a4aec64f12b908fe113823e9293010c4a44ca782d6179c31a92bc9947176c31a923e92cf17bc4b34c9b87464b8264bc3592299140e2a485470982140a649c2170cb5321e1d783a50efe1e9a641c7b707ba1f7263fc207033a074c0f0918a98f7279c4098a0698ef160c24986010f7e175a639c5730a4931be2f7863b228931ae225848c98cb1efc9c24c6189221a3c33e85f50b4645140bf87a8977715dc5dd4c5f9cce4ca25fec491092617fc2784bf7a5fa42d25fac70505652f0694188fe883b10743184bbd8bfe12442498707212528c631c8a309777124424980a90bfe13b25c7c567170f1254249928e96ff1244249929695eb18d49958b369487076c0c64a4183b2192a51fc5f30b4528f6300858309261f0c0d085d6947310c40ec81f09467479c8579192831b06340fd4a3182de075c95a4a2382063c5a4eec43713b9285612282b493d317f493e49dd82de18e4738499b8c0246c24b3c63b0b451c7e37b92468c9717844b345cb8d9a1c7c34941618ca2172c08e80a5091a192c10e800302c2266c4ee8b648b970694001899b13d2172c24680a493d3000c0b0899b16ca029432589e91486084c5bf49e98006266c05285cf0b7a27a40e98213148927a6001816113362d94326865100fa02b405389e9147e290451184b50bc6285431b81d70caa246c48f90c911ba424426c8a3d0dbe4a224f4c64d0c9627a45188bc10aa22ef2518c5530aaa2eea4f4c64d0c96290c520854f147d27763278bd10b9a192c5e5880d24aa2f3a2e5c5cd0b7a2a6c91485ca81fb049407e499b814a20b4080843d0f9f1f3c4cd8da705ca351a4cdc2d314651f3e6e38d4b05b2366a21ec45721a505869ce843d02c1172e327864b2535041e0838dc6887b02949c0835788ba1852080ca3102020b941798dd48203352c1768d66814b06940018bb9020220b40528a3915ea05040b040a5800606945dc81010c961944052822115e9029600181a5177204044168357014a192c5c4864d170e193c5c785cb0b7a10f44f4854f170a317c05484f3101a1c0c5c5443d800606945dc8101105a051457a4357800606945dc8101105a0d5c6e38d4b05b20bcc6cd82231ba90d5e00181a51772040441683571aae0b4c1768d470446359a1abc003034a2ee4080882d05ca0b445188da7044711a486940a5800606945dc810115ea000c0d28bb9020210f405282230f9e173c2de899b03a5088e325865104462bd2052c1a500062ee408080a517fa2fdc11a835701da00cc5fa82b50e0a277262fc64b0ca2317a052c64b0b9e19442de8053014a074462fc21f15e92ff6080809925092fde0808003034a2ee462f8317055a28e45fac14115e928e60808003034a2ee44cd8af493d328e46af49dd8c9e192c4ee49df8eae1d4434949dd93d2277440689de82032fd45fb8bfd0f9e0402135c26b0791317e3108623084a173432785cf0ca2317c1e4847c97fb0e8c2e685bd27292fde5fa827b000606945dc83651a5234d45fb82d305da349469d90d307f634c45fe8397074634b469f8317063e))))) (q (q (q (ReplayFast.packedGroup 6 0x160c2c286250c4e2c42837c6af09613f9e267849a8cbf17ec32f48438b1e229c42187929ec3224486f88a921f13d763a185269e83003413c80770bad31ee63d89fe9ac71394a024c299ac609021c6cc230aa230a21c5c021003202ca1c3c2fd0d090dc67ce827d1f0d0dbe1b88387071a0e241b78f6086e33d041b88ffd06f23f8a1b8c37107163f9a7a0cf411e8a0dcc7a4438d870e3d741bb8f70870f0e341c3837520dd4d3e9a78ad4a82f008400c80aea82b10b45db5413a0a23fcc13e901aa823504402280491ed150467a280471fe5503e0aa8172a81b1de41a646a78d4e0e340228240821703145d3810b10822252a05c69d048138fe1d98e3ea81309fc120488b9116225ca03c26500120afa968c3d525a15016357870aa2ef17ac8bb492d8bfe24b4019809f09d9500e0b192d8a803077c102521f842e460202fc0a90bfe18fc250930d0ada017c2768177125a03b490f526b839e49ac0e54795860a264a2c6c1550b1e1de40b9858d0f2905c60aa8170a7ff0e6c84750a5842602a485253fd845e4fee11882ac92c3075c4b0523b8bca18dc91d857ea7cb111c24651a38426468a7d7cfaf27c938fe89c88211c7e19b41a653678d36134c049936709354fe615d910d04c54fde6c6831304a54fd602782598d6209629f9c5870b02062a9f8c80d17e54fbe70087d71c6d4fb63bf835ca75b076c0cc81f89b870e8c6e153518d3624ac24d88e111054b169a893ac8b4b17d42d24bc18bc218e49628bc10b2941a639282cc9fe33fc47f3906f06f641a27f8cff11ffa0da483d4ff186ce0dbc7f84a438332290a9eac54d031940461a183cd20211ea63d78a3f0f5134f61c882f908224f541b080291a794fae01f81eb01c54fa60338264a7cf3f4c7f682891f794f967ba8f79053e3df29a8d3e526a20b941738f08a6a34f9477b82f126a14f9617982f505d23bba9d6d3e5275a3b3c17b9350a75b0bb49d653e59fba3b641758ff89f5f4f9414a82911f5d4f967d182991f351b6e36d9272954711fc5518ab6a7c71eec1de53e193be1db29efc16712d14f760ae8182a7b716042c287ae8b6316c429b88f2a7b3174c10253d78eba13ea0ffc91b03fd4f5600d801908220be4166868906c14f4e269849a9ecf0bf46bd4f439ec63d9c1c48f42a66b076499a53d18af2482a086c10d03be31fa94ec7bf24a9342e0b492de91f34a741d4486f82d225a2308c1a10f86342a305cc2f1022314a0ffc1ff03fa16bc30545ab91ea4324308453d90de14f447c85ab0a7d43d63cf85f321e92b660508ad88dc317a43704cdd8bfa337296cc5db25b1025609a8094a33746748cd47cd8bd61f32858c04321614c962c093248c1b15443064559807a156292bc0b7002114ee0ed81030aa6495c9a9853aa79f1dcc288876ca78b178c2aa810327894f363a8913aa79713f439453c98efe1eba8eec5bf23b92bae2a993bf15d54f1e3fc924aa78b12d429d53c38df61fa29e0d35900a212c435c87e8a77f154c2db53bd8e864eee2b58528a77305ac66153b7984e204462153b587c20f3c60053b3986a4ec64088c5aa15b154c08185e3129e12d448d853b11ea42b29d7c75b24954eb61778ed4a7571f043f553a980b2096a9d3c6b30f5d16a65fd85a904b54e9616183129d6b3ad40958f24a747161c2c2835ea7431d8427d44a38ada128a8c2d1850f1d4e7e3778692a73b215c0dc53978e3e0ad2904c08324114e562f9914aa7271c0c2775391a60e052a89bc089226d48261ec81b88b6f23d4864810303fe07f42db9208920b241455283d115614e2e37e938aa71f228c19c538b8de21a4a94fc583253d4e0e2a78bc2a703070c159529da53a0e929bfc55318414dde845904305ae416a135c1a104d5353e11a8d4e8ac30aac3ba44fb822e158427d85469a4b09b4692537589f6157c29453658eba1ec2951c4fb254512b625685a299f313ec67c50ab8c9a13ec2af84bf21561cfc39c916ea6af125c85552a589f64a929a7c80d15ad4d1e13782aea67f238449946118206184299dc1251e51184630885b70a7d499e27d855b8ab6499a303c07d23a914ee43790c911f2246c303853aa2df1a4c3fe916e8c17182c32a453d90de432447c891b0a794a3e27d855f251d4cce2b584f292bb13ec4ae532b8ace4a3a994c1450ee923be47791b8a2db17240cf916ca6171d1c19550a1a14207e2980d14d2255490e2e09242a5ff10cc5dc41cd833605d40e6459582d2165297ec01d005e060a5b3cb67150e0f9c5524b6787d20fc45b352fb80761a8c12052e580b2062a970c07d09b14b7618e813506194af617a8fa4a56b0acc15686ff04b54a5e35e84b0a523245c445528587c60fb41f78a80a4fb0d048ae405f8bfe05f402f52718ae61dc2936c1d702ce4b7a932c2871965438e86490e2a14b15b48524921822e1d744a848ef91de248292ec7430629494603a8278a48f014c0c2523fa27e46aa91ec75b101548de06e807d02a148b605381508993132448452298ada128429251dfa3be101a910c06d006548762b98150a35306440cc8ab8a333494429251858cea254a8bcc09701d605328b2c5730a4d44863d285a9895616a288ec573029944661a083aaa22b1a7412150f9869e19941214a6d94da091453544a981c207ca02fc4a9223a4c2c98f805e8caf195c3ac85650c32) (ReplayFast.packedGroup 6 0x1a8412a82e305ae1cac33d94771f4e3b1472e8f9b16be1f6413d82a51f061b1446688e712721b9233dc83504aa0b5c1cf8fa704aa0b5c7cd88350722163c02386a104aa0b5ca448f98878720d412a82e305ae521c16783c31eea3b1402a8b5f28d60d941ce8fa71e723e6c3ec86e28b5315ac27543c3906a0954a4383c3006a00f413d86a105c60b5c1678f751cba51ac15288431f4e3e0c7cd87d90d8a4e6c86543c3906a095417182d7290e0b3c373866d0d8a3dd47628f8300aa0a94a358f9b1cba3e9c2d48365070a0db49458f391f3219ec0af908f0786062c0c185f503a51b9e35086e71266238424d46e784f61b9a421c2cf1eea3b1478a804f29211b9e35086e6906b095416b82e11f391b8e02386a1114e210c473866d12721b8a2d4c7d90d420a8c3c78b610dd509567c68a891f221a842d484c7290e3dcc39582cf1e263b0c7cb88e9106a094c12a8059009e1ac479b8e5b17ee3e4c1c282a303622a02761c2cf28ee1aec41a825700aa3b0a789c8e9290e3dcc5448f910d4216a4263883504f61cac167946928ce0154a358f9725161ac47c987d90dd624cc47088a71e6e1e4c72d80ad0b42061a453c047114d20d641a839d008e3cda544c5a9098e521c7b982cf0d7a0174873825b04f60d947c68a891cb61a141528f931f123e0434b86c505da1b9c7c7893128d60e4489c88211f2e3e2c3bc84f495133e34a438f7300ba0b3c5448f9728d623a2544d4871ee6017416786bd21ce09ec2d484c70e562a247c082a728d23e247c9946705da1f647c786eb105624e479b8833007206c4a3f4a89a90e3dcc02e82cf0d7a096c1b290e704f616a4263806515123cdc01c81b1012220bc71f8f8b072223a271fc1551c7d2a26a438f73059e1af441588e99f1e0bb47c44855a272254a41ac39d073e3cdc7cb88a7073e3e5c2c783911f1621447c645a99e26396ca438f730e560b3ca348f8928ce0bb402a8f8f0b521e5487382531f263e441ce84d305423cdc7c681cb03622a222d4c2cf290e3dcc395946928ce01547c482ed1f1e51ac7cb8f131cb609ec2d4882b0d621af47c98f9109a61e4c473893928f21baa3c9c03d27a516a613d82cf290e3dcc395946928ce01547c482ed1f1e51ac7cb869f1e26396c79b8039106a3e4494b851d0b1216a41b283911f163e340aa8779036205cc42588551c7e19bc7c08793054e51d241ac03904f60b3ca438f730e5651a4a3380551f120bb47c7946b1f2e1a7c2c7948f11d220d47c681b110a251fc7c584d307223e4c358928aa91f00e416794871ee61caca34946700aa3e241768f8f28d63e5c34f88a709a63e4c358825b1f1a0d941c881b10b1a3e2a789d4871ee61cac167804f0d0a3e4c34b94691f12519c1768f8f28d63e5ca47827b054a3e047c686c50fb21b94498913927d23c4ca48c13524d1523e167804f28d63e5c87382531f220e441ce8f8b1e6e3e34a46c0472917163ca44c8511199521e17482dd1f1152160589483804203e2a40c3b106c522960aa88a4a8ff02440498063023a49a47895477859e1aec945946928cd3b0ea3b8ec91d860b8476550f18d8a43c2a3ec58f008621444a4547ba8f63dcc1788f8ea8f70b7c16d8f7aa7374e6c37454798fb23e32a3bd4771f2a0b7c7da547785ee0b8c7c754758fb23e4aa39d4731d860b44760547385ce0b547b9547185aa3e3aa37cec905a63b0aa36c2b9112151ae1cf8bfaa8d351a417782e31f1151a67ca82d51f49519e7628ecb05ae3b0a851c0a72145519687385a69c434444710546387aa4bd2a30c63902d210b44b4487187ae21c491c453f896a154429f4d759b8236f41d98d74a8bf05a48e0545d83c618c2a2dc16328ad516631c8594a8af1e8c9ca54558c7205a40f75453a19249d232fc6010219085610a865ea8a31e8c2d2544f814e0742a26c5fd0fd512960cd912881371df4318405f894a18b430e856d261a48a402f815d27ba03b404d8180894b18b430e856d094a03cc292544b8bfa13ca6e1c6bb1b854f4e34d93d2a80f1b2438a9406a89344e487d90cb0cd62532878d0f104c9511e31f84a10a4551163e18601238e1f9c35693c8a887066c0ba9128a8834b8c1868bb8a87f1c9c38e8eaf059950f608f81b4a877067410254398f6e06642f4810303b618340fc408d91d220d40465437833e441aa19d4331ee950d61718fc4a8673e2416d8ec49a87350c61a44dd89ba01cc2625431846208cc195516d833645b2853c7c324a93f8e3e1888c9093219c4244cb79fc64b9c65b90289fc73f547fc82d71f9128c62f0819103ae05bc9ef92df06fe28c27a1c0830bc2429c05c4de180360d8a4afcf4312be37821c4c3891fc10dce1b98ff086ef0ddc1b683831fc50dde7f4837720c9438e2d790e310bd46be31c91aea85f10dca16c6371ce150ae3b390b4a44b12d42f6922510921f6c39a9176a853446c8fd804d0315509e0c581d0a12f22cc84b50c1a1821a4a85ace970fea492a04fc19f013e42d289ec16707c244f2a12c8231129508e1e58871212150862e485bb03a1507e39f8692a0cf178c25a854f20ce1952a0ec6ab02a5506e07780f70065506619b889d110a33227d8c45705993b1e7d68f9b05a60bb41758f8d1f6210f476352ff885a4bfa069c0d3129943e64098811179e492c5e843ff8cc619c41ff82429623)) (q (ReplayFast.packedGroup 6 0x458a5a1cb43209a29125a1c353223211c42328bb922e6396c5a1504d86a644648ca86590bf6197408e904ca32b15bc1a951198c7a0d4a826c465202f11ec10d50118206154425a8191246645da806c63d243d3f8698f8bfa9a170d4c9008a9b0cb92f2e2f58085245d2ed6118822f055d2eb657b848310dd2d8e94c83528db72d8c36d4b4187aa46ea580c1d70c952a7e1a190111fc209f48224a2383ae15fc72581fa918b1eec3f99171118a200a4ddc7bd236d0d4e1a98bca85970b2c19548ad8efe4ffa1a9c8ad06a62ee454f929b14462c044dd8573148a2efc2a68463168607fc2af8bc283ff040c9e293bf03fd26ee3008feb177e2d945a08a4504262ed424689bb1a163f045d64feb8f821bbc3f54d0b842611746854fc1873e4cc2685c2790646025c0a74bb5977e153c9eb8bc2937712344dd89bd0c0246dc0a99169233a17443de8d2924861bec349882b0c2a488c9c18bac96832efc5b286010aaa021c5da815322d22d045b28bad0c2a00425dac9bb137a2ed49c28bb78f821ef45e84bb596ca2efc0438555168200441ab8bad975a413480b827d1fd52eb65d68fd9050a3f025d6c27f052240325a0c685000d2c064dd89bd115a4a6c88887030f821ef40a9856b17a1288e4dd89bd115a4a6c54f925524621c143e087bd17a215ac54f88ad253618041a98bb924aa17547d08a45137a26ec91887050f821ef45e887c3176a2efc2af8bc314462d0431b8b009447180492a85d51f4229143e18bb50f7a1c149189129091a326c9ff83a108ae0abc2318bad176e0c8c5a1834314452d06104894f16022d0c5a0891a97a31dd49408772953f22b45e58a9f06a62ee494d8d0b17a22eb488c8463168544668ca8bb50f76064c4dd8bb92232123454d87a302a648c458086fb16ca42648d283d924f94466213844516022edc31b81d7213221bc4b487f310d62f240b191830be61e8c2d384052462439c88c51958bce2ee43e19113111a2efc5e48a9b23ca48245a191e32329482603e808916ca48c438292170919479622f8bb8a32b06440da88572192115405c8bb69a1722b45e888ad06a60d945dc919508ae342a8cac45d17711b8e1e786e2a3270f3c8ca50f9842612321c7c78d07a20e3a4b7d0e1047d22b65e5896f0c6a26f44dd8465177222b43df9111177e464c87c8a45129e246c864875b1f0211c454f8bb7017211ec5a15193937626f48c98152a1f311945dc88ad137626f487c91938eb642d287ccbcb12de11945dc88ad08e22edc2328bb90f7e4e1454f87eb0b7e1e248888bbf137626f42ed91930f361e8489590f90c564cac5e1854f1986478e0b48b00a3272eb499a8b0092df11dc8c98bb912de119c5a15193979226ec4de88ad0f7e17cc8f1496f976a2c045e4896f23262eb48f2845b1772114c1e584371f5947965d68bb516022edc2288431116a0d0c5e78fab0f7e22043cc835ca3272f244c188ad08ca2ee24b7cb0117962ed40cc8637179225bc8c9898302fe22b45dc8213148a4794a29891aa3cb253c9868bbea3272f245da896f0bea26ec4de8bad23ca2f3c45a919292df25bc8c9c471176d25be5e58a9f0bce07dc10f8b01033218dc5e489bb137a48e4435886d21922184485885b1166246c8c991e7175a15344c18bcf0f6e0f7498a83b902c625bc1a0848b075125be3c487a50f3a1f74895896ea37b0f548c4c19321e7473489f9174a11f1f141ae4fa1842649227cfc74d0e513e6605382209f2f168c7c9c7a303053e460138031035603c27c6c5f30fd53e2e2b987729f07406414a900883f307e448d85af0ca93e063df90b5270939f62448e7d2131342e54f8b01176e2ed49b18bac975717dc8bd863b15352bde0eb85e11a151b8e3dd81930fe60d0c3714835975620d457b4f738326482279bce8724713c56016803103d24a7a432d17103b210c44648865235d3c4e04191d09757059c5d54ec38c6e059c0ec843123a1396e2bc9201042a2a7c5db8b0128c22f22647c56f24012fde5e8880f179d21be31c886e975705a45d54b5f8f76066421487f315fb0d0c8c44a898a9a1dca371c1db0dc524ce0eb92de8cb7196c8de9200924719142a88085244923a62448923166d22b65e58813179d16b62d6918690871e64895483582d6059c57e46e782ce50ba371c8ad230d19ee03184d3011e4bdc375458d86da503212acd890ffe1e141d54091a90e095416b80911ee90f0e3ed86ea838f1b1414690f28123071c12a82d71f3e20d412a82e305ae0b3c35e805d21ce20ac12d946b04f60d941c88ec51f363e9c79c8f9902aa144c7d083c31f460aac1538e5d1f0606c401c8e3f00ca20bc425809102e6131c2c49296878705543bc869f04f61f641e18e5d054a3e0c36283b30dca0d3487b893287871f6426a81b10dd624c449b8821117a22941fc83fb191d071e12a82d7290e071c7ba408d80c600f435084cf1fce049c04641c7838e095416b8fa3078620d412a82e305ae1caca3382cf0d6220ac01e86a100aa4a2ca35836507223e6c79c8fa71f3206c42c643c3838e095416b83c31cba0b3c3428fa28787521c12a82d71ee9071e41a849704aa0b8c16b9487059e0f0c26384d3099a19ec7ba805919360e747628e5d1f42050c07c8517004200a4058818b038e451233dc25505ae3ce412a82d7290e3dd41e184d3106a) (q (ReplayFast.packedGroup 6 0x3e0e02592689ebb1a7c3eb920c9e874b14769c31506a539fe02580cf028603e273ccfc128c9223e3549279047d0af638a888f057931ce351908c818b03149c34c6185d20bbc76044ad8c7e12b25fecfef05de3b4a5dfcbbf17fa42a414f829d1cfd2ff65df8e7920120a8480c4bbf977e2ff414382891d312ff65df8e89051e413a5dfc285051a0a2c7474283977e0a0c9f38285051a3f6a5dfcbbf1f060a4414c900e977f3ef47dd829f1f850a0e13e8283177d1826351937a8ba30dd47d445ad87662f622d5c29f0dc914fe0538ea686171744a25416d88620d0c0ed8199079e4f7c49986090b59037e31c80df02da07ba018c5ab061600c44f3847113410c2e2d5853f061611c40184bbd848a42fa5ddc5fb04352dfe8a283a30b45281e0eb81fc81771eec05d90988b5716ac4ff9299140d249e14f82991cd5211e4938847026528fe38291d6806300c44ec49f38baa49522d5c0310b5627624f7c63f147d16ae2388457042914f60b492d0842b279c4088a0a83f318dc0eb8553020614f42d581f8806300c410a8a0693a708648c649bd8c6e465a10acb7f042a27fa4d4c491092a2eea10ac9a9042a27cc4cc8bfd132a18dc0ec85e5092227bc8ff880d0a9e282c4f6899d25da26f44db83f1177a07c4431885b2356274a5dec16302d24c344fb49ef9236432440689ef14152eee31f8c7293df11844e8923913a526f621989bc93a7119c4d349a993323d0c630821513e611945de86370bca2eec22e880d135227bc4e992390a9e493a7a1cb7f13fd31865bf89ff17fb27cc4c58bbd0aa617944cc86370caa246c2db89a6977b118c10a4b7f842a14fe96682190a7d27360c88f42939340ec81682e51f9523ae103819d231d08564f388eb1332085429f49c7822650ea10ac579240208544ca89f728c21a3c4d349af87de02148e849a1901e282a4cec57301ea3d7247ac63f18c123ae0188c7a8f5315ac3a194468d1f18f48b9453f8922007c24a802d0c7a459c2b4856f0bde4664291874301f1069e48d88f50a7d00c647589e70062118c675403180624a644d780b92192246c4ff8f9323fd00c64ca81a708c600c494c8fa113e6262c4d78ceb033227fc8568b7f13d919f6248868f0cfa0e943d449878e0602ca4c2c12b04d10e262e687e685ff3fc417f838906ed0bfe7f8837f06ed069e47589e680633e84300929911d627cc01680270062261c4e38a3d034e268408d822105fd00c64e48fa1253227cc00f8031005a009c85389cd130a154c5de8463133927267d0929913e6007c018802d004e11744e689850aa62ff42ea819d222226764ce81ff13912ff67d0845d130a4a644e689f3003e009c5fe80b316ff15ac5bf4bfd8aa6180400f8031005a009c0e98209133a07fc4e4870317f93e8647589e71f4211744e850f3a49e49d27d4c3811f513e867d08bbb13d93e86475929913ce26bc7d0899913e6178c2a7846319d6493c84c4ceb803e00c4016802719d53e8694c89fe98df180492a85d51f4126be4ff8637133123ae94c89af13fd082e10588ea935f31bc4d389af03b620447c9913d21e6282a89ec18d031e31dc50550f398ee063c3df8491247a27dc30d8a3f1332058c2168a22935f26bc4ca4c6f9022282c4d789951367067463b49afa53227fc63789af1332063c40889b3239a218448e8b371f2727cc2a7854d16fe27b24d9c65114161efc07885f313ed26be4cc89af253227fc2f388110c6e282c89e89f70f7e22344e049af98de4a642f08f93034e17f44cc842d03b2192c8e681690c7243cc3c4886310c2164c1f5885b123a054c0da8705136626bc2678b369f2f124400f80310be618fc7cb914498df06b44d3921718de2664a3089f6a42f06444ff8999085a518431b8a2313ee4f7c0b1945713813e4e4e8899907aa43ca637c491003e00c44b38f9318dd4826196904aa3f317cc3e180f08fa71e8c3e951e58bea168a6c8c44b1b21478e0708ec88fa717d43e951cf85564fd20d3c7c30ca2069c07851cb8c4e18842eb51bb8bc6472a8dcc1d70c6e123421392b3239d46d638790e18d461cbc870937a9a3310cc2544a338c6e28ca62bcd192766315a68ccd19186d469698f8258979706445e540798e8201e28cac059073a094a8c2c12f067d46063888cdaa2c705fc98651239dda3b4c1688ee09c6b0e7c6bb492fa36a4692114c2290d9224ba685c7430ee12fde73782871f7d2f3e382877497930f541eb8a9c978704649524bbf84fe413a5d5c5090c612d8ea2c945f0d4a46125a1c7c30b292c0e31685229543064c1a191228fa705fc2d345958bf2494a1a9cb630fa22d0c5fb8bb90b2a0d4c5df8bab042e17da2cacb630fa22d0c1a9859515421f4c0d68bf7178638d454d4aa1a59a0d4a522c0850bd2064491787db202123c62bc82148fa72d8c5a1835311e22a8431e880f0ade342a2cac353191e2d8c5a1835311e216543e98b0291e349dc1a948eb8c7a46022cacb6316860d4c2ca8aa10fa7203c54d92cc8b2b2f242ca808511d62a6c3e948eb96c61f445a18bf68b2b2d8c3e88b430b2a15443e98bf7153516562ca8b628fa70d4c8c68a448b2b05a431c85e911d646e43ed87d3036624042ca48eb91d623c4376873523f12f1610793d096c72d8c5e7460f8c1a209c3078bc4a2330f840b591aaa09b1f0c9294e5b8bd6) (ReplayFast.packedGroup 6 0x50426380b301620aa40d68aa881d302fc6cc829106f631d407e80e91b6206bc1c1c4d309aa36a42898dac835f00ec1bd8291047621f441980351ae233040778db9064e336207ec03b05d236d428f85191b5236b435484cf24f20902074cc7500760a441bd80351ae208c42c18587047621f4473883301d203bc66c8075019600cc0298cff01fa06c491040fd8b06161c1188075019600cc0298cff0da614646da86a30a260c9c6d48b11093a1ab42c78dba81df018c092808e81d331d401d837b052208ec43e8833006a35c42c084c701d233fc89e8053035a41bc6d484cf1b5a14646da91b51b720c9c07e8cd881d331d401d837b052208ec43e8833006a35c407785c90b76058c0d881d1245236a42678dad01d2049466c83271b7214648da8db481d3133c6d681450b7628342259167044902fe6cc829101de0dec01a8d710b0232ac02082e7047621d443e8877104243b4419889b07ee20d463a812b15c2131c05f8da920de016c0748cfe817f01041bd823b10fa20cc47390ed10ea208407780bf01d306c41c140bf899e36b42138c5d0af633fc07483a1072636ec6ce80bf12921da46da40bf899613442c580e50012003c05f808b281a07c40d783b510912b860958093011e06c40058cff07420e4c6dd8d9d281a0f5419a48358da6366465582e7046208dc2c2858305522d9403c831087ef32ac020837b1b320a44173823b10f622f46d88a951b62366414880ef046e16042c385c50b8e16ec0d683f718ea0ad40d88cff074206146dd87e900b61f646d484f10d4f134c5c843f7835a32ac01a8d71046218a431285830b02161c03883f70d4e36a4028803301b604ec9158a6109c604bc6d646a78d3a32ac020837b05220b9c11d887d11ce127a1fbd14519fe1a74020837b05220b9c11d8877113621fc48a887d21da00d46b881690fda33641938db90d861b941f7833681df0dec01a8d710b02171c2dd8d0519fe1a9c63a83f71b320a445708db101de36ec3f487d917ce05a458440ef9a0a33fc1fb8d99046e00d46b886a718ea01c411885830b02161c7a48db505d22dac025803301de20d25b5cf49242d2b862c082a916d605a457043f78d4e31d46828cff008a0dec01a8d710b0a16046cc829116de0aa49ac861516d636a41d886a90b1e09046dd887b0d5a22f41fb87ac96df34146cc829119fe01141bd8db1281621ec45e8d99155336c454ac7db090e0fe2540cdb10b8e16ec6dd87e90fb22dba353cd0519fe0dec01a8d71046216142c185810b9216ec03e8297036207445548a811b761a9c2c7887d1b5220cc87a86d30d5e36649148693245e32ac173873d152948be6cc82371b6a0ba41888a94a453160402b906f0a26131c910cdad0262024a87acdbb0b8e16ec6d887e90fb22ab2540c37b0b7634142e4807d03a233fc0d882971502011401a8d71046e3d246da92fb10fa20cc87a8cd900c6488404550f580fa08c43138625064e1ca42c285830b020ad49cb90f4a42f0c441a94d058b02161c8cd818b00b648347a48d051b75483631286170a5534161bd8581030e06b42c3818b009a31d414b805b1b521aa48cd8cab0082090443d88bd241a21f441990ed1a0a114a906c47f0fae0fe2682c2cf1b3204ac1c1c08b001203921bdc36507020e0c1b48cff1b7636741bd8db10532466c655858704be48346d48d0518e9466e02993f29a0b3d246da837b1b62134c17a888e86f71ab49ed403584ba00d41b2837b06d2466c6828da50816367201ac27f006a485c1d98d9d0b0a0ec42c383630816369443b889b1b3212041728336a44304946cc5217806a21d489c827f04c6098436480671b720ca466c520d8b02161c026839b031547fe0c291d78386348a8e6c04d27e50fde3e883f6a28b16042c3804d228900d601a827f0d521a8c6d48db50a3e32ac9c482e71b3100d6a0480350076011463a8cff231f463c69151aba6b231d28cdc36506d24e8c6ce51978096160c2c380cb2441463e2c08587228b070c0c2513d8b02161c92351239a1a06c46424ff198e206c467d48fd9a0606c463c4557893623f42ab4ed985a63c22171ced905c63b7c1708eee85c70bdc17190289db33bdc81882df20ad3b3676682e705de0b547e74ecd9d9a3b641688ee89d9b0b5c1748ecc9ee30b9c1778d649e931acc9ed4f4587d62dba62bc7d118ae257c4068c32997f30d44afcc571022203c62a437792be3d2465f8f4507063dc21b9c80f16690bfe17f83771fe10bfe1b982fea1eb1ab43d64f4992be32fc1bd837f1e9143ce442894098e708fc639907c883f1c5420f50bf8e2a030420fccb3221a0afa20ec41f083924d63e389349de3057c0c24d3b9a763bc2857d123215e3f4c16a8fc6a15f0b9c16d9026946351cca1945b58c7228c22d8c5b50b6142b601e9350a15300f49b3488f8092223a40dc03710353e7e3fb8f9e83ff15440ff4b5f87962d7a692c09d1a4940b62f0945e9fcf1a847f34fbd88725052682c5871a0922963548fbc818b0b5c062437986f2229280cc5e128b1229e35288a693b70c244ed500f8c7e43d25c3cb8700612e3e5c78030a01300c48cd4fef8bda42ba682c5c91a093f2e07a925c9f8702ac9884b67a50a2d9a7e0c63f24513ef6024849e9f5319dc34187c10dee3e367c687ae9f4315ac8874f938c6e43ca254c4390951)))) (q (q (ReplayFast.packedGroup 6 0x74456844d184f60df41b38365006a351411791970d0a0a9466c8db11ae21f6411e88550f2d0fde67f80351a8a0d9c0b883991b7611fc6d08267076a36a42c7837d1b4a366411786250b0a160c2c085c50b9216ec6da82ed15a20d4c0e88d350412084c128919716aa298466c8103188a277c2a543b5806a35141b383991b760df41b28da51b3216142c085870a3e36d4176869f0e6e25044a188bb119e10fc1fd836307620fcc14f829d235636c2133cdbb1b420df46cc80351a8a08bc2c085c70b7606c463a8d23232e050466c82671b5244049ac84e31b621fa46d687d90252299a133cd2306fa06c463a8141035a36ec01a8d4500aa0d9c6d28d990b02163c1338db505da0d4c12280af173a01c41428d7084cf366401a8d45045e0df40d88c75232e336469181410b02163c53081290a3236b20b8ccff1b3a0ed40b8827b1b4211fc1be836706ca00d46a2822f036231d48cb82a5055633646b88db1076608f444388bd0fb60fd20b8c3b504f60fdc67f8d9d02aa368423f836706ca13446b883b307e622dc45c9139104221341a681710cda000413344d1876a09ec1fb8d9d19fe36841b383651b3200d46a282a5054e31d46d8803902e2214c45f8a9487ef0ed401a8d4506ce091467f8da50c4e18a42128d9d1b420df42e485bb06a610cc1fb83b31ae20a941538c7503a236c426581b107062aea1fbc0351a8a0d9c122827b1b4211fc1b28da51b3224ec41088b707ea42e43ed81b11b621a1463a43b599fe36841b38d990b0a16042e385c90b7623e43f580ff06ae31d40e8829d167103fe6ce8da11b32171c2e48d7107920a1407f439382d22afa1bec3f7006a35141c98d991b4a32ac175822f0b0a160c6d0849d062613441be828507690df61c9858109a24d646d48da107ee0df465583671b4a00d46a285c70b9215ec67f81eb15da163c6dd839909e236722bdc0351a8a0e4c027918e89e30d5c6b883c91455134601a8d450726013c2c0858723fe36646d08db1053e0fdc6558da50b8e16ec67f81eb0fd61f6c578449d9b3200d46a2868516ca0a7c6d843f7872636646d28cab05d60d9c01a8d450b8e16ec12282a5055636846d883f719fe07ac24e83991b761fa43ec8afe893b35c46d085c70b9236741e483b315f10fde6d88d711b4200d46a285c70b9216ec1d183971b761fa46ce83c90fb20ecc5d943939b32369465582eb06ce00d46a28393078709141a94393995631d46cc812b06fa11fc6d282eb06ce00d46a285810b0e171c2dd83c30626093c6d0829d07ee0e8c6dd83931b621fa43ec8d23146a084c0c243939b320a741c943f798ea36646d0829d1b4a32ac1758367006a35142e485bb19fe07440f581b114d90e4e6cc80351a8a08bc3b183931b7235c442e9264872716142c18392878736645b2829d1b410df66cc8da519560bac1b380351a8a0df41278bb9090236821bec5810b0e0df40c2837d1b32369465582eb06ce00d46a2822f0c5218942c1858719fe07ac6d08481177229c412281b115ce31d469182851ae201c401980af0276036a1becda519560df467f81eb1b320bac1b380351a8a08bc2c285831b4212045dc8313048a2b9c14f82851b620ed66b883938da601e21beccab23ae00d46a283671b3236941758da109022ee41228c75053a2e321b3c0351a8a16042c392e51b4a161c2c286270c520d9c212835f076211541e08d71072632ac6cc8da1090233fc1be81eb160d0e4e6cc8da109020a1401a8d4525aa36d41768393239e36c43628cac872700d46a280551b32368424085810b0e31d41c9818919fe06c41be8aa4872716042c385c90b76509a1b3c5850b0e0d841c983b51b4232ac6ce8da5006a35142e385c906ce0f241e18c75009e0a949fb43b59b3a369401a8d450b8e172402a849d1b420f241b384d1054e09621c9c5850b0e0d846ce8da5072616142c383611b3a0fdc6558da1093a31d401a8d4500aa366414e84f104b20ed2278c49d006a351426882a70b5a35c2268cc751b620e0c5f184cb8b8a16ec278851309e512766cc8da5006a351496a8db505da01548e78db107263684240829f093a0a946b886c5076632b224ecd991b620a7c01a8d451aee2a021fbc5850b0e0d846ce8da5006a351406e83f718ea013c9fb82a51ae236841d983671b4a473467f81eb16090fde2c2858706c236746d28393078701f46d280351a8a17242dd8da1078633fc0e881eb036229ba1e1c5810b0e4b921dacdb100fa00d46a285c50b7644c46d484f109a62da21c9c3671b410dee01a8d4500b236ec63a85c50b8e16ec87382571b5236843588db10fd213c43ec82a30d4d08f636293e8835f050c18840fd8d9a03f2074cc57197d012626990ac806b368401a8da51b320b94148804910ee226c07440fd8b0a160c355927e81d336648968da4817f04740908125025232ac63a8dad009601c415484008093366414880351b4a0b941bd823b047a01243518db4809301240208da90a3e32aa022c30d06a500d66918d9905220dec01a8d71017e03a403891450096050467f804501fa0ba46da85190a3e36b46d486a9048221f4473849b098e133405982a91b6103f68a28cff008a0a441bd8581047621fc48a80fd035e36c49ac888f1b5106be14883c281fb451467f804506f60a4411d887b117a00d46b880710096) (q (ReplayFast.packedGroup 6 0x37046e285810b9216ec0e88d0311fa163c0f58a7481d7037430b84970c4a14aa03fc49701ba189430b807f0a5502fe16a835280ff00d416a80390d4a123c060822f0b0217242dd80fd00fe09ec1538245017e03ac0b1858f03a22a640d88ff1193231a43648dab153622441ea888504c503ae153827b006a0b5406080eb073a346c633841f19f503ae153827b006a0b5406080eb0e2a36ac44b80ff18ce31c41cb82290ef231f207fc2d5018204ac07f40eb848a0a9c01a86290c4e171c2e48d1b1c3e364c8fa8397084a37bc1fe80ea81ff107c5cb84811b0102fe6408e09083e35f203fc22f01fa00d416a80390d4a123c06086b1045616142c1807f01fe34247048059072e1c546d58257017e377a07fc039006a0b5411780fd00fe099c060836706f604ac07f83971a1a346c2408b9681ff00e411780fd006a01fc16a826706ce0dec0958b65018218a4313842506fa120407f437d8d6208bc2c285830b8e17245cb8e1f1bde0ff49b9870d0d261b4c1e48d9307662dca1bdc03505aa03041b28c9918ce321438a8dab072e12049b9889118fa048445483fd0ef2318c84e832318e10d9e11786b10b0a160c14e828518ce31c402c86d300f2095a133c39d060e3424633829d16c901fe16a87890086123c06085810b9216ec0b1858f03a2099c1c8830715322d9403f829d07d62a6c634407f845632046ef8e0900fe0554a128daa84cf16ec2e4816303a20b5406085810752099c0f58aed14ea0d9c6408e09025636ac41b93ea86cf160414e828507b231c41e08b0e84cf16ec2e481d10b0237d46429123053a2a2a01cc039045b125c06e86250c2e1da42924171838634aa07fc22f01fa0b3c352848f045616142c18d0d1c3e0e5c38a8de3057e02fe3bc80ab912243543608078807300e434280dd062500e6342849701ba189430b822c806b160401a8d45017e00e40558685239e4d641828307073e0e741c88da9195636d46dd8da119fe3674352947c815700d46a285850b02171c2dd8171015636ec35d87eb0f5902ae0558da90072348c8a28cff0b1e1e240b88db10b02171c2dd8da10fd203fa0b8c039017e05c46558d23228a33fc0558da9008636c434d80351a8a0e7c1c88dbb1b42522c6ce41719b6202ac6d4869b006a351401c804f017e0c14a358dbb02e20e741c88da119fe52346ce4171806a351401c804f017e0c14a358dbb015636a46d885810b8e16ec8cd8cff1b421fa42c780ff870a1f645f340ab9b6200d46a28039009e02fc6cc822f0b02171c2e485bb22021af42718dad02e20c148cb928b04ae51ac66c8391054a02ac6dd87e9025203fa0b8c581006a3514880803909c636b435e8db1009e02fc6cc86250b8e172430b85bb195614a4097830723ee095ca358391054a02ac6dd87e901ff36846ce83c91ae21f641d98a4c8073368463a80bf006a35142e485bb02e233fc0e881b1007236c407f82671956015418284cb070651ac55383851b75099e01c80351a8a16ec2c085c504ce4ccc88042679b3231d409580391b6200d46a280bf02e233fc0d8829d215236a207fc0391b6231d401a8d45017e05c467f81b10b7617240e88d99053a16042e285c7073e36ec3f487d9159e2a3c2c782451b522a7488084cb09e632ac28882ef1b6900e663a80351a8a02fc0b88cff036216ec2e481d11b320a7411786250b0a160c2c086170d6200e465580ff054e1b4c545869304ce0e7c6dd858f1b52440487384e10e7a14a2133c0bf006a3514312861722c244c4116c3070a5505c62c0858700b20e740c540ff9ae2019401b8d9902560a7405f81b1011620bc07f81711b3a0dac71f41718b0a161c205836081ff366414e80bf006a35141b283911c7e367201cc0351a8a1ac463a8d99053a02fc2e385c90b760154182879504b620ac1538365072233fc0e88d710792367401c81b11c7e01941d9882f116e2a5c045833107e502fe01a8d45045e0d9c1be80bf072e05c4184824504a203fc11683b51b621b4c1928b10845b0df401a8d45017e01548c74171806a35141b380bf074636ec6d087d7045a099c0b88da506a610cc599422d84ce00d46a28367017e0e8c6dd837d06f6147c6d486a5091e0e5c6ce8779045a0d9411785850b06171c2dd87d10fd21c7c3c782a701fa1c344a98d711b721b2433a437b9b4a36646da82ed06a5099e01a8d4506ce02fc6d083a306fa36946cc89db06f636d4176849c82e300d46a28367017e0e5c6ce8da10c4e18a421285c70b9205c415391f51ae20ecc5fc417184f636946cc80351a8a0d9c05f8da109020e8c6dd83971b3a1de41be805506ca16042c38db10d321f643c7866f11823aa2075c3b3175d02fe0b8837d06ce36946cc80351a8a099c6da82ed1b4212045dc82451b3200d46a2822f0b06161c5c6829f050a0a746d88d7118ea01c48cb80eb19b202fc52c43b598ea366436f82a10706132c5c9426786fa00d46a289db02e20d9c6d28d990b8e17246d0848104ce0e646ce83b5054a35c41e483b318010ed667f81711b4a36646d084810b9216ec63a81d103622b1a133cda51b323684240837d0b02147c6d480351a8a276c184817119fe17242dd8dbb04ce163c3528ac309a207420b8ccff006a35141be83670b0217242dd847f1b4205c41cc8dbb04ce0ed46d4858f0d4a0fdc18489db09a2) (ReplayFast.packedGroup 6 0x346c6d590fb113235cc22b80131a0e0d4415b82d501ba2ee4a20824504f234241918071199a319c14e910480270b5406082b706ca18a431385850b060d04009842707fa10940558d09074a0ea46a784810d76042468d8dab112243ec442889907ee03fc67d8d130da60a9c588808100f21a12084c01307fa18a406e84270c4e0adc1a08425015634246a783a905aa030408486c10d9a1b5c6898cfb053e0ecc9fc41098212055618983528157109c16a82b701ba0d940f58afb061a091457282d501820aec4b1889506662e0a009c0ab002608dc1a082d501820adc06e83651a120eac15e8875227243ec6d58d1b049633ec11883828157004c02082d5018208ac1b2815501560de46d58891112a437c454823b048609ec14a827d0cca199c1a68823076201846be8cef1c010de6055801306f238241ce832919c10e761ce83b584fa35f21cec2d506ca28ec6be437986f202ae009823706820b5406083650b0a160c2c085c70b760a4415e83ab10ea21dc89c90fb113636ac0558231270e0afc38683251c721acc3d386930da61faa1c1c6d7242e04262c28583250102ae06082d51b560afc33583831b2602ac090832919a902ae16a833880270d94084801319ee05540558d410766100c455834d0ce219b466d910d070502ae0098cf7064a35a401f82d5018236ac44a90ed0646334409080e48027004c055839d064a387a1cec01301560ed4192812105aa030468d803f073a0afc44a83ffa1da03921cec711073a38e21dac01301560c8c1928cf0815704241a085c70b920f240098365076a0a141d983ff0156100c455940d001605541308d171106442c8c04403910e224c125c3830cd6336a055c3ff07660a1411780ab08060b5415b80dd06ca18a431285830b02161c2e2849d09a20e7c1898af916ca2ec4325824b06522a5c06d8d25006513461d98d1d1c7a05548c08891115222141a6866d07050ffe1d9822f06820b541b285850b061adc1ff849d0e321a4c3608383110643dc8858cdb0ce20d340aa8d0d073e347224ece1f073e39021ffc22f0f120ea418383ff01fa1a1468d9421193206c454b43ff8f12171c2dd87e917661f649f743b585aa08a46c083b505aa1a7c514401382120b5406087151b56224444b8885128e004c1fb82291b020e749c68d8e87ef0a141d983c18d92098a1c1c2850766098a1bec2510e8e08bc15b85c50b8e1b741e083071621004e3a3801304a20df436983c1073e0c1c1c180c105aa36ac44b89470e2a38dc9c68e308707030416a8dab21f622641c143c181820b546d590fb1132385c1c1c48701fd0df611782b70b0a160c349873d1621004e00980c105aa36ac44a88910e2a0adc5b290e7053e0a741be8685190a32241cf803919390df6060822b06ca344c70b8e27007e05541cf837d1c6d004e13d82a7048a0a94a108013073e2614642401385aa03046d590fb11320e0c44887150456171c2dd87e91792004c4c28c9c802722a43bc858d0026055468986991add0e0e2c08a9b01fe34e2084c2d5018208ac1b281091aa20de438a8dab1122225444b89471a1237d401f8155073e38341e1837d1bf2439c183938d1c090df63bc88a9091e1a9441190d50d8225921bcc3251c110d9e3138e2a8213354405583fb06820b5406085c70b9237d41e48d7d02124e1c1ce8e04821337d416a80c1112a225c42089171a5e122c084847d10020d9c704871512b50d9e11785850b0644ac1288352821307dc1018ce10242019c08440ab85aa030405583791aa234246fa839f06ce38321bcc0ab05aa03041b2804106f20554684437987fe3d841604267849e0d4a055c2d501820d94055837d10ea0af41c1826706f224ec1d9832504510ed66c7839d860e0d4a1c1c36505aa0304055837d10ea0af46868cf7073e099c68e8ccb064a33ea1bed0fb057502ae05582d501820d9468d8e1f02aa0df46b482bd10ea43ec41082c10ce20d3a1bec2d501820e7c720836786f2099e4558893057503ae14f87d90dc902ae16a80c1056e03741b286250b02185c6d5889121f6437c4548899090e03ac0558d0d057a33dc1cf8d1d00fe332c6878cfb22024d6427082a704ce14a215ec041052208ea055c8a921be0b54060822b06ca00fc0aa837912760d3c1d883b30cca19cc121881d00c202ac13d8cef045336046ca839f1a8102ae88280ab19a20c8c6a040eb85aa03046d590fb1132121c07f88911152437c38a822b06ca03ac6898e171c6e00fc0aa839f069e35843328291211903fe14f833681d71de41bc834f1a26004c14f86c30d321f6490d40ab81560a9c122824b1b0251ac6ca40ab96ca33bc1278d811c6a3652040c4810b9216ec0e8808112c6319a040c2d502560a7454282bd0362346a01cc6b1006a18a431385c70b9200e403f8081054e0914055882b23ea0e5c6e284251b7a35d416f83fd175d02ae6e085810b8e17242dd81d101fe340c47e83910b1e35d41e48ab2810301fc01c803501821ac411580ab059e095c02c85bb0b9207443528043091e0d942c08c791b8203fc68181b10722163c5458dbd02aa2144a0788a71096020440b40ab80fe00e401a86b101d602ac12b80590b7617240e885811b82340c47e90e4815708bc07e86a5091e030411585850b060c1c6e28dd70e2a03fc1cb8dbd07fa1de405582c081ff))) (q (ReplayFast.packedGroup 6 0xcc3f6806d19c1055605f8289050e0a140008035190237d417c86851c0103ae05f828505de381416780bf050e09f4142827b1aa24cf464040bf817e09ec00080350b0a33ec075823702aa0b3c17590e71b0208a46c28d3d1af242c46be415581d602fc06e86250b02185c0aa822b2202024c2948d8b09c60a84638422b82aa05ce06e920c82ab03ac000803501ff0bf41a940eb817e35041488d7c81cf1c3c9bc407f846616142c1807e817b048405e803f046616142c190ed11ce039c6ac88cd01ca35b47b886b30e3a1a4a073d0ed024202f411985850b061abc349871d1ee20392071cd55052a385a05fc001062e00d2055c52b012718942c08617220213842944081846616142c1871d0d6e1a4a03fc71d235901461758352808b0a2411e403982420ce2009c4871719002e000831f0069000606e80130002002c15b8039017d004e000801300160e4416a82b700fd00e63b283128003004c16a82b701ba00041c88039242d0106020803f19ed00e60098001072a0e4411a800b05aa030406e83650c4a16142c185810c2e1c6407e8039007e02047168d5d1bfa38bc0228295222a1f6443e887f21da239c48a8093025632344668e250d6a014434991990d82131c3744093807e0392040c23501fa0b54060812f0102358470082bd07fe21f2040c081052a0a7c6a84081846a03f416a85850b06092c1578b650eae01e2022c69d0d3235b201ccd1119ee3424689812f00821a7414a8487219d0006009823500160b5406080dd0c4a16142c186170072344409780450e3203f468985250d6a1a4c36086d719f60a2419c9371113a000464f404581ba0b5415b815480730b5415b80dd02aa004c11a800b05aa0adc2e385bb01fa00e47098e2d03d601141cc8dfd0fd238bc14f87d915fe0914578404581ba011201cc0130016037416a82b7025e00e40f58045046a03f470b87190b0a160c35b82bf0d2637d434c87d90d820a7c3728915271d00e6097823501fa1c6401f82d501820d942c2858301c620ec86f82b90072385c88a8d550d6e0afc3498df50d321f6436085aa8073030401f812f05aa038c87688a101ba0d4c11a80fd0e320adc2c28583061a094434986d7007238046c58481050a0cd201cc03905120a7c6be4039890a0cfa009c00b00260b5406082b701ba16142c18d070072378c0408de7025e4fac87688a101261c641a9830d04a208bc34980fd0dae37a46bc82890671024e06e86250c2e14a2040c0131a0e002c01c82d5056e03743b2815480730b5401f82b7018200e46a6809310fa43b40408de7025e0392049c365057a377a040c2b701820b5401c807f81ba1d9490b40398b02171c2dd839f1bbe37c403f8de50072163c3f48de9053e1f645cd8245178d01fe01f85812202131c03f80e510760ae4418808118fa0a740d880928103131c2c093591bd20a7c41f407f825e04ac6f384e318f9002e00982d501820d942c085c9010203ac03f842707220e7c6f78d071af2377c6f887151b5600fc36482851122107c0698885109e31f466f8a21001634ac245813b0406086c0d681730b1e37948809359248a0df45b2407f8102004c16a80c100fe37bc6f18d791b5643ec44c8ddf09020a1419b407f81d6020416a80c100fe039c6848e09007e07ac05540e7810203ac03f80bf048a0d942c285870902039c68d8d9303d60a144b1824315cd039e04080eb00fe0b540608dab112a43b407f8cfb007e07ac07340ff85aa0204075807f090203046d590fb113203fc4488885017e093c1228399056e0d942c285870d920a149328263172e28841d8811d025e01841b183fb12c63474689837b0802344203fc39905aa030415b85811b02387c7118df5050a08ac20f8e17190a01fc9ac8e1084870fec22e836281d7020400982d5056e03741b2824301d60112121c2d5018237bc6bc8d4d1b5609f449440eb85aa03041b285850b0e03ac6b48d511a8236ac14286c91122221413183b108160d8a075c2d5008203ac43a82bd076a08ea075c2d5018216142c3913921f636ac7048d930522336c15d866b07f65204131408180260b540608365010203ac6868d071a3634241c88dab060e33da075c013010203ac16a80c106ca090c15f8379072a3904706834d1ad90de616a80c11c3e37d46aa834d9b560c1e4aa82bc857f0e641c88e228487004c04080eb04620adc2c2858304860afc1c88e170da60a9c358807f16221a4c708873d21cd0afe00980810f1203ac1d7824b8b0a161c2058d72848700fc07582d501820d941158391048638246b4829f057a21d443f90fb122a207c33582be84871a646d5889121be0ae412181091aa108ae34c8e1f1bea36aca36810881d70b5406082b706ca37bc6f18dab1122437c15c8ddf057a35341cf8df1045637a4361869901d508ae1cf8df104621b4c15386b100fe2c446f2830721cd042636180ea810302042408d09090238240f5803f05aa0304055408180260b5406080810da6042468d8d131b5643ec44c80ff1a11042616a80c104560fec1258dab021243ec6f4889901fe377a125c5850b0e092a115c36512c502060098365010208ac1fd8962849735cc6f7422b83d600fc16a80c1021237bc6d5889521da1fb41918cde821316142c38d72815736ac44a90ed01cd0206213801305aa03042c285871a0e) (q (ReplayFast.packedGroup 6 0x30bc07881630afe48ec511885f0a9a16cc86488d3140e14c407d8547185906f614780510ff20be418081bd0c6e0cd46088b4d069b10c49ef4335837a0c0417c828f0bce18dc0b387f908c20cd44998969079e4bca19acb4b23262d220dec46506020a3c17c805118662d3430d8307037a30d2183c1670bda0fa4499430185f20a3c02887f908ce1134608843108f21fe460887f506ba30049da801285f30a3c0288ac705f2119c53f42f98ff22afc3f7846104762ae215fc3e926290af600d80b2851f01442328be084e318dc4a7405180a22c2c1388a49051e2fb423d8807137e27043fa881317e23a5c23b8b470c6e2f6484c90c90ee6246c2a685770caa178c5f1428f80a209c4524861b22e601441388a490ff22f74585842d08fe2d1c58588f1155e196c4378be884e301443fc8bdd16160764216862b0c3611dc23d8bd9168e4264435886d2192218442d891b04e22fb42b4929917c62fc49779277155d09c631b894f095207cc5f1835301ba4ef2033c06721e1098e3fa8e9684871ab43f5422b8d76453a078c5f51921014607887f9007e11fc22687f508ee01447d683e125f20d747d5405188fe11ec02880f10c36087c0dec5f9237d03c607887f50ff211dc1ae40f180a218043df87f9007e11fc226822b01e23eb423b83cb0fd6273c0de8b7a81e31fe4028822b0c021efc01f847f089a1fac30087bf0fea186c078822f0d6206f48d287af236d06f63fa87f70ff211dc38f89d913a20f2c00940f18c021efc3fa87f70c36193c121847704c6070c0de80f127f61c7a131c2ff1bba19f41e589cf0e3d090e17f86ad0fea26dc4da912b1f0108ae028860108f61efc3fc803f08fe11343fa862f0c56189c30d827b07be3eb423b822b236e1ab43d791a51bba3fa40e181bd1d2a2014140800d202908b602c825880a311ec02887f9007e11fc22687ef048608b460e8477181a08ee8999098845b01443fc847f089a00fc23d824303ae186c4098ef9045a098c11d8ad284c7204c3fc87ef24ee306c673824b88ee302a121cb5907c61fe45a587f508ee0d740098b4884772b442f7847f237d08b60b38fee84571fac9c285f9043d08a6186813fa5c60d4a084c6b7261103ae2f18c40817f0c3c65b8352817b0f7c199904a815709243a2830e80a311dc58a805108f62b7a028c7f916360d0c01f87ef03b6101479b88c880833a2c1479054807f10a47ad40398c0245a2009c34320c9002e101813f044100060058365017e00fc0208051002608ec43b889b000200d40558485063a00e467240ab86ca02fc028803f0082004c41e823a801701440008035045202ac0058365017e00fc0208051002608ec43f8947000200d411985850b0602f4351876d0dfe1bcc6638692817b01441b280bf007e0104009823b10ee226c07583368157002c028801306ca02fc01f8041047621fc4a38001006a2d94180844b0eda21f405e80ab1a2d03ae2438e0481571dc45b286270b8e202c4738233058e16142c180ab1c7a233471486af0d2615bc37780e8815716142c18581015502f6351873681571ab49cf87a6802701440058001006a004c1a980ab06021db2055c051007e002c67b8041017e000401a8d5503d602ac66880eb06323502055c12104c5004e01f80510212002c1158cf7017e000401a8d691aca1c3c1a9844b002635b434f872f128a08b437980bd015508b65c684871aa1004e22585850b021ab43d38d510e0a004a115c0dd1da5042601f800b00a202fc000803500fe1b4c6a082291aaa03ae6b48485283202ae18e8cd080a300fc02080bf0016000401a82e71ee233dc6b48051015608b46ac40ab80fe1b4c6a0858126b231b4095926500ca2224419808b03623542028c001006a00fc7b8871d001608cc2c285830b8a171c028803f0e7e3dc2028c2370d2500fe0058001006a17142e380ab01d600fc028822b049501461e1803f801602fc05580eb00a2000401a803f16ca0bf43b6403f8b8a171c16782eb0496439c6868e170d6e0204708803f04ae1b740278319190a3394095867a80a303ac055800b000200d42e285c700a2090c1254051817e01445b282510fa203ac05585850b021e9c0848d131a3a1f6468441098fa216042c287a710520422028c0eb048a0144125835284c71fb441c833884970bac0b9c2ef1c35014612280eb0156002c00080350b8a171c2e485bb01021b7413882a503a205cc0288df482e716040b982eb0fb6385a0b9c7d102e62ee454d848c8213385c6fa87d91c4503ae055800b000200d41cf80eb0212092c0aac1551c61092e2e285c70487020411bc3170db904262dd80ab073e171c3f480bf174603ac1cf8585000200d469e80ab017e002c1b282371c62345c71c8ded1c7a38143bc8699021224c449c9139104220cc27a8d8f06320a946768c950362206a11bc0ab0b8e000401a800b0b8a08ae987808082e70fbc5e48a9682ab38f43ec8e0481d7037431285810c2e1cac07593bb220103ae39581728157037431286170156000401a80dd0c4a185c04082fd0de61da48738524817f000401a80eb02aa03fc05f422986020d4a05fc0bf04fa0a146a84155817e09f41428d5101d602fc1448287050a002c0008035046603742c1858702aa34247048e051902380401f81eb009e1a140498df90d4220644a282c521da) (ReplayFast.packedGroup 6 0x15cc3a1899d26b21dd216dc46508c62a0431b845d1586301c5aa823b24722fa443590c910c2246c16d821314c21fbc1388353151630f216dd23910d6460c43081d90c6e1234635842706a61fb42bf81f3080a1fbc16d82d502c60d045308f7512860e7c2d747ef83b2346207bca9d01ee076431b83fb0ca62b4430584770eb6301c51a8acf08f6492c10f8b550c361fbc31592390cde1fb4435854d10c207cc06e85290e86113c1a982d51f3903de54e845d08ca2b4460384631502464c5f4865316aa19bc5368a6101ee08741a980e1237129b62a6923910d621845408ac303b218dc9eb8a6d06a610cc0f987ed01ba0adc57287390e7e00c454089f5188a455c2a7911118792b965e7916521ce0b72571c21d09192b8610e8c6a959f10b46174ac38fe6314a55dc5530ca92ace2b98743133a03d4887877522024d6450ac83d062103de5688a610c6e1d0c7d080f7187a2e742aa913681ef1d0c7d087051b2203dc50a4a6d889629b2556c743221d2aa6028924a954f15cc85d4a9d953a305a552c739283d2a663a18a99133a03d42069092953b115c238860a953710dc5f44a99933a44c47e54a978a9600c2547c56b1c291d16349874517a52a2e3a18fa0950b1c0c8888bb702a51cf639e82c706252a0e3a1876c9503314c4068c5094eb03d49d24a6f81da470a536c99d0e863f2c7d09100949b455c2eb4a45a2ae444251dc0e103d928d66288813185d275e070832f1ddd26c62a88a448db74abc65843c7a12a4a9c15f4115840e0452185c56b06150f161e283c70db526b64eb8997085a278a4bfc97f135a15544d84a2b851e2f821adc65106be0d6c9d1878528b928a613e9014941b4b8c1868b6493b3015412c428f961610b45ee41bd851e06f4538495192a2258a4e8c14f009605324e4c837260a053a4dccb8d13722e924c2c98507c20f2c541498596ea0f3c543496590222fca4a8cb6707c20f7c54745478e0a03a208ac1150ace151c4a8862d27b1258e5b38aad1e8a2f7a4adc84d04fa0a0449c49558c3a10924a4c94912aa0b941738f0c92ab4d2c82d49499ffa3f7c1758eda918f178c7c948c19392231c16c88c0918f231c7fa49459da23f441778fe49287084c926423d91be08f249dc141091924e674582d91d0124a67458f550362412a48bcebb1c8e06c4776467b807a19ea41bc495106d110e221833c91db3a1482088e7a4ca401a467ce491e16499476e48cd854e1b4c92848c793920b4c7ec48c1a0760b4482948bf9ef63e3c45dc2d11f3922e624984950a8600c245bc145091922ae1a988a9996e22a445582d305da3f3a455cfdd05c23f12454ccb725ce0bcc6a342e385c60d4a453c40711da231a450c7570de21dca44ac0cf0599224e2df916a91230c6c157488f90961dc243ec233109521762f6926c90ab1d343b8485390a63fa481b82d12095214e429902705ca3f1a429c2d905a63f4a428c7710d9a1dd2427cfb91f760b4c7df484d909a401c168900a909b0b9416c9004906f124c41b803090971d7401889de9093007401781851a9d211e435886128a9210680c90d7258520fe819883f1e1a0b54821483f85d60b4c775483d829620e6190877085c70b8c41c883d05aa3b6241ec839207e0bac774483985da0bbc16b8ee2906f159c2a2416d82ce05b241ac023002e062a345c0cf0d1502460488837106a3e9241bc0911f2920d61688f7e905f20bc6308f7f05ce3b2a417cf75257a3b1216ececd05b920ae5ea8bdb101a2f5a414c04f0d0a2fec0a944a98362288a17ac04b08290b7625482dd05ea50d216ececf05ba3b7a384c0ad0e120ad2411c861228d207e300878922d1207696d870a903705143b84375903620747a98375208920761c083691ea1206e7e9935d1e7d205e014801b01f1201688880b6830701340c147f797fa3f4a3f6c1db23be48e23d6c35d06b61a2401482cc8f2b015c837471f8eba4aa2353c131024a3ad233ec677242519d616183528ce71efca26466f8322179c7c9466b839e066c67a466782fe072a332cdc3239e054a2d5c5ab16e1196e10980a3039517be1ac87868b6716cc14b829d1fb516ce82782931fd916b62fa85ac8b5f054c8cf83a907561bec753844b0c8116b61d483ab089639e22d5caf317022cfc5cf8b7b0862464c0cc823b15221fcc5118ba502de2e744db89b50b1b31948f0899a8b1718fc93745838a8615143a380fb2142200a2bdc35d27da1e0c8db430ba2221c0c18544f583323e4a278c847166d13460e881cb033a0882254cecd1fba40c416d8ef6893b1b6c1e44479830e3bc41d3442995c60fb458944038bfa1efc8f943ff8b8e1c848ab43e38d42010c24d43b5876a2a1c8628a8e876b0ed45ba83dd17150ed61ea90c516f10e7634e829b21190e562f985d687230b5c09280c525920ce21c1c6c501a50df642f85af28a50dee6db840686f3059c1f28f12866b03d429442f98c023faa147c16f02ce2b0a009c3cf0025090e2a79136837b05ac59040f1848645a2028c0f100a2119459240f188f606f43ad805108ca03c44f389e31f0103c60788051051e06f417c84650ff2304421887ef186a339c180c47718010be630d8b4d243e2d5a078c05101e211945a640f188ca075c31b8643037a1d6c14780510fea1fe431587ef0c3630444f189e708623e0461a85e516ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c5ea43bba5320eec08a846f11b2219447488110bb618e45f98c1f02de450c4308bc3123a2aec62548e990ca20445348a0914162a9a432cc5918362fb4432890891b3236423783bb10222da460d88e9121311d460548e993fe27ec32f8a630fe6076432386390afa1eec4748b9f06660f4c24488d512d6234c4018f9b1786080c62385391e4123a63008feb13f627fc382925524621ef43d0913b10961ce43b648d988ea0eec237811511b2307c607842d03b228243008a0b021a29a45e18c4b0aa62bd406e80e106a61d0c4848ba507a60ccc47449098e0a09146e8831091b3045462c453d933a0d4a1ddd29911b1055e32385e10afa2d040c9853d07aa1eec480885710b2216c484848f0d4a22bc4b586ed27c60eec0ab83b891b304542378bb3102204542378bb316d22c3c5698c1b0f8605a42f081d91d5a1e245d48c3f11b248c45cf4bb3976611fc60f8ad718b2303c0ec842d0f86192c8888789276e48c446c8ba497670ec45d98b0f90222c3a5d9cc1f237a2b5a5d8cc0f173b20446054b9b90222b4a5b1ca91065a0d4a549cbcd065a2e8251dc3d507a62a4a1bec81f06f90b6e0ce86510c02081c63f82db03be4b4a0abc6cb02ad12760b4853d227e1272486c317055923ae0cf809703a51f3636f87cc8fe306643dd81d7048a08a406e81f303de058c1d2834109060ee2389d1a70749055e3bc85e10c8e18e42be8b630f1e1fc44a9880310421c4c1a781571219127657c8a3b06a50b6e0ce86010f860b6c88d942911d6161c0af849c972f1eec32390990332431a29ec5e10a79273e3838f46822b11dc4e7927702292b262168c1c822b2b2408a847b181a2d640eb8199031a2ad45c18a6696f30cb45bc4b83940611fc63d854d0eb64e8462487710a9e1cfc39c8c4122fe22845b2d14f24792d162e085d5289d2ad62a98555156a3122564c11518a92ad64ae8c4095670b540f94a6d8bc22fc45ac843703ae446489f91ae939f11dc08a8ad5022a11c44d1cc0d07aa268a4e2c3d51819268e60691891839240631c9175120240b208ad2990229098e34d8066822b0454131499f8a12145c318498f861e27641894115822a29ea455c023033649ca2c8cac91f590e8e1878dfb0625045694e86010f7e11fc8db93852222164408a81f708e248f431583a312f226b42c881150f7e46dc23f8601253a4e1488881f7247a18ac1d18979139e066400e86391ce222ac0b1897b844249aa455c47f0f7e180494e91b7270a44442c8811503ee11c491e862b074625e4117802f03ae18e42c4927510d621840f8816319ea2acc22743a38926007c0188b8f170e1d6411087690a9649ac18e83a107461e5618788aa8b23193c3088a3d12f1045694e87bf2222162408a8b3f0b2226944bc459188fe009c00f8b8f12f6267c4d182210166021c1e98e5e822b18047f587bf22224a744d98979004a00742c884c50eb20454059924104064a8a2c8c19d0f7e44449c286010c9e175c8e586170c4a492c3b187670f290b7616e921684c74a6453d847717061efc238923d0fea2ad408e826316122714536898f151a46a40eb859127aa2e1a4c7c7bf2222047405b8b0908fe089472f8a91178e021c4c74a6d8f7e11fc91e87f5044a1c14536847f0eb61db45648743089d29b638287bf22222ed47d6844f073e1d6c6b382af0eda007c53649c58b1226545d842638f7e1624a30946322061e242388b9702a648f44e282629593121c7ce4ab5956a29ee02893ae94f316240c3847f043e2b2453d8a7902de0f2c79e4ac982d23cf41f083d516892ad65c1847717661e242388b6517361e6c3d08b9d0b231efc8888ac90f122c040fb847f247a18ac30d821f03ae18e45e38a8d23523e4c93a854d10d6218437681f3252a1642546ca8d15692f1e3cd8fad073e2a444c88e971f5d2ece3df8589247a2e6c3fa8bb1972e4b025b2c5891f7a2acc5b24baf80f21db25cecb9b0e0a2ed48958b0f173a3e2c5084b9d82d22a246614b9b971e262a587cb0f15a52a361e98a8c972f08d400e802f045e06141d54b918a9e2d425c1c47708f611c4545ca8b14fd0df60eb91af06fa25b23b0c761006244aa5bcc3d309112dd68a7924a96e70f4c1e58b6c96df11fc21b8a2a96d7075c31c81f121c63ab25b4c42d18352d962168a50961f306c8de8c0a961310b455f4b058ae2454a568c43717d92a2e5a591bd169127d66288b05161e11dc238875b161211ec568865715fe2d5460b89f50aea15e45458a6093eb1dcc3b886df03220fbc01880b9104a21b44fa8c07121622cc3db887119060ee41de878906820a1c8a68b9d0de62a925aec3e124d92c3e5878c5091af064c1ea88d696731d0c3b74b0f9612203c6294b098b5e30ba582c5af146a313257fc42d182d2bee0ec842d03e52be621c835295db1cec89d4ae7833e074a572c0790ee12b3e0bd865a9587159c6b54a9d842631aa37ec7410dfa1dd2536c26f00f116be2d78a6d201a3132536ca9d259a29b2545cc3d1516311247dc103096a154447d4a9d94da15a410c821114c24a645408c4515a22d5461e8a8b93623142540d1670b7e15bc9b24a6d8b5e31324fbc1671cb51e563ba85230f2a14a22d7c0f7165d0b6e3288611147a197a0d3c1a704e103de16d80f70c1628d43df923d00a227dc4fa897885b703dc16d8a9c880b) (ReplayFast.packedGroup 6 0x47e22bdc5f30f3e4f0a242c0bd0796229c5ab8811017a2d6a1f0c8a7090a1e442bd88db1022236c2c18ad70bce25940b383e1247e15fa46dcad306fb4b0c436885b11b62fb40b38b5d036617ac03e837d187d1e4645384388af717cc826448588fe087c24284390af611fc56886e790ca3eb42268a9908a5121621c84850af720444b28bb10dce2b5a242cad317da2d742f5931b187d10e62bd8b5685770f2c7f183cb16760aea1a7c0a90e0613e44b642bb87961e8c05e88a705760d3c4088bb124622b5c51d85e728b624ca1a7c8a70af50aee05e83cb114e2d5c23f821f0f460d9408a8bb12462066484c890910da22cc4e3842d08722da457c848518b20b0c7d38f890f760ee43bc879112a643ec41082bb001e0d3a4e3c8a716ae2ec484c90c911aa21b4459885b0f4648c448481990be6122462c8ad313fe27ec5cf93e3065a0a1c1a981b90bd629b461f490992122a324afcbb510960c9494348a7930629ea256c17d0959207e21b93de8af720445ad43cb822a03de07b8c4c86b744ec91840bda53202f4408846f022a0d6c05e8abb103e15ec5b4847f0762229c2268c1b07962fb246bc333173d229e59d857b8af6207e23a8b9c8af72da41d88a630af61e8c5699231173e020c19988d70bd618b62d08c3e8af7229c56940bd88de0d6c23f862d0be611ec5a0881f12be15ec59d844d176229a44b2904d017a2e922bdc95f08de18b423d8b4108fe0ec459d8c1f17e611341e5c343079615ec832495f903e18dc237862d08f62d042f9835b12be29a45d88ad7209a3f8c60f8bf3174a07641bc495f903e11bc316847b15ae307c8c9895f17e5207e23d8c588c5b045423d8c52894f1ff4860437d8ad6207a1adcbc506fa04542538abb08de200432889dd1736067410381e106b6282c5d8435b840e2dbc23f844d0762271c30e862d03be0d6c7d5881118360d0c5f649dd957627745cd44a7822a0df423784a710222da2253c811094e11d445348db87c20fac5b648a790022ec460d8bed07aa4b2a253cabb1fc62aec4ff87a3100248c45cf8c1b0fe62ec40c983d50f7627ec2f986510226229c3a38751100625c44ba885b1166236c9f18489050e06e40d985eb02c630fc2d38703094e4562453c7a324622e7c60d81d903260f544fd85f3233a160445387bd15da01e49384aed88fe0d4c2279208914f2e7c8ce87e31e821c0c1958c3f056e17ac04488a69577200423f8aa78c163132536c7031e8e29d43f14a0b8c2228f472949dd833a081c0bf91288a8b151401849a3a3ee430a484c3d507d62dda1bec115178a11ec1be8573178a11fc237895f121208544b28c1f1412268c5538ad6934717cc23f83e11d86464c03e8bb1103e1f0c9db808924a62e924afcb4108fe515c3d18b3b24623f8c0b185a115ae2ec41ea8c590c6e4edc60f91b3174924265e28c5891773e3c7bd88bb06a5207e38190dc8b0710dc5f9437d81ee313a0abc74306a504562c192770b0611fc0ab811504364b3208ac11506fa2b5423a89a28f5f125c3d7415786fa055c2c1868f06fa2d620abcbad15a904562c19277022a0d941be8ad508de29b208ac58324ee04541be8ad5175a055c40f411586fa045462d481f96b211ac60647f18ade149a3d7c4f70a451c4e38983a682af46f40ab4583822a0df42b2c47f12bd0df694c837c877715942c1437d903e0eec3d787f111b22044568890906fa2fb2484c90917d909ae3e186010e0a09ac3f4877f1b3e446c7cc91d492db02a42bb944a91d30b1c4c747f1a5321fc43d7881f077625b447488110f86069451e81a10c2218042c4847f16d2306c01c911116d62e524b6c3bb022a1fc455d48e98776236440f47f1a53211a43f8417b82f6093c1d247f1903e0eec3d788d90c7225b4474881108fe08846058a630fe22e7c1e983331f351fc684c886d116621ac4308af9084e1c1412282af062e1fc2474c7af0776207c4b68af9084e23a24b6c8d90c7220440eb860108fe27ec4ff8c0b0f7642640cc8e7110d621b4864816310c222cc46a81f301ba3fac4f98b9f07a62de41dc8353068211241d48aed2749207e3d783bb022a277494c881f12d9277694c811507761ebc5058b41034a18042c4847f13ba2c3c3e18611034228f401c9111172a307c5b5c78916d6058c88d81d1044205049e0873922c92d062168c1e961f282c55dc47f08f9277608a83bb16b525b64ee8b5a903f2d6c0eb8c5917e6176c21b881f12d9282e2348b5b1416277660789dd17e5282e94c8a0a94f3455c5ca4a0b96b6075c300863908fe3164607909910d6432443086ed11aa29e45d283d31416109c57c84851f3623a41104a0b941628240f98b7901ba2aec1a94a79a4aa48c42ea8789280629e255dc44905860c4c39d8a75172927ce4f98a798c02513c110912894eb1f043de807891d31d0c53a47afa5321ebc4748a79173618e40b4881128c2518c4b4884117f24adc5b44a7991d21ebc08a8ad728c2307a474c11507762d6c94c88d990222d5a3d7c3bb022a236440883bb0f5e4a645ab8ad315ee0fac5cf47af822a0eec46c8811022a0eec46c87af022a0eec47488d995ae2eb45ad47af87f611a438283bb0b12236491885950f7a1ebc35d86b3055e0c943b648d994f22364484c9dd181523a61b283fb08d24a6446ccc0b02ae2b4a432cb7316ee)) (q (ReplayFast.packedGroup 6 0x2c82256c5f5095915ee40980ea817b1f4405e453f8c8a4892282c5cf22d910e61458e3e886f17842c943e18aa22f2a1ead30d074216821bec7fd13be3f5a1a1c19922ba4262161c7c5247904562f5893281d7045405e8c51191e02f462a80bd022a11fc51a80bd08fe4ecc23d80ea84d715ac242944681d70f5405e8c1d06fa0b0c1a1817f08fe02f4135837d27662d646068a6703322ad47c9930d01d50d0e23f80bd07aa09ac11093b315921134028847f27660d0c91e908f1f550df623f826b04420b0c8c8837d00a23d7a1a1cbf1068630321e5c54f18810df605e93b084d709ac23b83ca84d702f423f85050a7e10e41be80e917e20144606923d033209ac84c437d886e02f416183d51592141421c863708fe03a463d875b181a280c84c90c911aa246c1be8ba316f20d4c1f08c410aee1bf44508771229e1cec8bf923c87c311fc07485e3170619521bec47f01d205fc1f08b45188248f42f1862b06fa2b0c624453f817a0f5460e450588fe13e623d80e8886f045405e8436891315cc877448589fe4c34250856b02ee24b221cc0bd16b110de23f8a34880711fc23880e887c302a40bf85f509f23f0a1eac0bd08fe0f5440080e887ab02f42388c5a85870b0c1e5c0bd0ac906963dd87f3115e230c4b583bd080e069440142c388ee0b0a1bec6550a9e4c6c62042c388f60b0c05e847b06fa0f2c4e28ad485870b0c05e8b5915aa299c55a866e87970b0c23f821f0c6e02f45ac8ad5181a064484c866f0bce21ac436854d10c2216c57d923703710df605e847118390b0e05e8c5484db124c24a8a9684d721b43d99096834b097415b930a81ef1efc2bd87a30f3203da05ed299017903de3df8051254102f605e811508fe09ac11080f70f860694161826d0b0217cc23b837d090a0f2c88d91fb02fa20444b2904d22222e9405983df1a6244221e5c1d70be618dc408896515ae41342c1837917490df61618477057509b613682c3834a1f0c23f8221189a16042f98b5717da0b0c569911b23f641345cf83df1a6250dc71042c38be641341be41a5834a3f8c13642bb902229a2136c47f08ee182a0d2cfe3189903de13580bd022a069415d82c30c6e03dc21b8a9b138226fc5248bd92132432448d894f17c625943df8aa904da100a07bc2c30c6e0aec0eb80f708fe29ec4088965176229a4738942302c60ccc4f98ba485870aec0eb80f715a229ec5d88a63189a2fb44ff89fb2846403c1998331173e0d4c38292550e861ef49f040f781ee0aec1e5863710220b0c2c1896527be2b5a161c2c3137e207c4c843cb94c60f2c5d889cb05850f2e568909910d621b4864886110b6235456983d517da12240b381ed025606ca161c5f30c9e1efc55491b11f2209b215dc0f716ae17cc4088b5b19d626943df8aa9236209b62bd8842834b02f41358115034a2cec07b41a5834a200421c8abb0f4620448d481d703f621b442d8a6315a6302c1ea91770c5906960d2847f04da46a415d87a313062b5c6078c5914d20f5431b88790b424eda15dcc5308e22bfa0d2c1a5057603dc40887a31002298c5d89231213224244348b9e857723640d2c26d01ee0aec31b81a5181e516c73841a58f4617cc2c081a50f7e3e442bd919d16ca009401781ab20121d64925861b2292058c4b48e7113190aee4c18c5884db2d545ad87a30be606943df8f910af646744d28b6484d702f41e582bb07c209b4161881115a21f0c2bd81a10c9a18442f9847f04d611a422680391fd62e7c2828bec8587229c2c187c307c215ec0d0864d0c2217cc23f826b058611a4226896500723fac5d285058f320f7c349904b065a0d4c03c82c707450b0e2c187c30af6068432686110be611fc01c91c71fd61e6434982c308d21132161cbef17420f7c8258a9300f223a2136c485017a0f2c15d83e1058609b429f85d521461f046949243012e09e440888651f363e145cf827d0cca3de2136c3e1114e09b42828729102211fc3734619904621aa136c47f04da11f2161c48507960aec453853f0c321ca43c8881103ae21945cf8bed13fe302c4fd8b5f2846066484c8c1b065a21b41a988b3058629d49f1825d10362efc4a9c1470ee9206e3de87c10df61a4c42587fd27951e464088705176a48c44ff8573176d1866242853f017a0f2c15d83e1114e11fc23e86190e5310dc4b28ad08c33204423f826d0af6075c2f98bed13fe27ec6058b9f28463fac8db832d0f320d4c4ef861900f2206a29fc3cb0f22254c05e83cb114e0aec24283e108fe11f42c1853f0f7a1f044aa879f0fbe1ca24aac5830a7e054c3de87c10b06075c23f86fb1412212c10a896517621ff43499423174a0b249e5832d14ea0d4a29fc5d50c6e14fc0b18e711761254e05e83cb05760f8424285058f22229c23f850508f91ca62c181d708fe08544b28bb128462e94504832d10962ebc1a9450588fe09b42bd88810f324e142c181d708fe1bbc3818a091096236c4b28bb1276e0664a118ba50bc60cb47c983530a9a2b92136c5f30b02029c38282b527fa0acc2bd87e904da09bc3cc884b11b61ff434982c912a6091c03c82750ede4d5439485770a0a22ac019495388a6445c4aa8fe091b700c42b388b88f23229c62c4619858617cc2bd93851fd646dc3fe879910961a4c03c8f170e5218648d2426b88d209aa326c0310c9a) (q (ReplayFast.packedGroup 6 0x3d0c2898063017e08fc7fc8e6f1fe61c3c3508731127a44e418e8f1b19923efc3ee876c847f018c073cf430a2621fc05f876d0fba0c74247849f0d4636bc073893d047e44e46648f2a90ff3a8c74e896f1b5d1e4e289907f047e21dc44d88af066d1e2e73782e91d451cb636186c9203d14b636187db090e14b224fcf3120fa33244a5823e891f406c11f887711360cdc2439014844f144c3ee8e9d047e21dc44d8337090e3a52031c7711e86144c0318fd520ae416482886a3044e41542698792844f018c7a190591faa415c38788d91e46144c828848f0d4600ec113860920161b246648c2911060d94470890f093e1ddc3c58589226a416a19cc493152d018e7a1851306720d4c4a888d900c63fe47f9870f0d4218247df92650e5a220a031c3531e86144c01d82e911e241f403181250d52182481092651852220c444836511c220cc24f808b0b1206b40b581871ed9182618b80be86733d0c28982cf067242247fd907f0c1221d443f9139128e4dac4719023111e235c79948e380ca099219cc2cf017e238c7fc8ff30e1e1a84398893d128e44e4451926506723efc18c8f1a91c70b3c05f803b18e621d443f88772272251c44d92650672238c6d78319204125b609881251e59259609b8f8692ab04dc2464951a1120ba47fd493384661ff48344923a4ca220c89c88771132182419c8f1a921342247fc92650076252c63948e991d23efa478cf2305d23cc2474d00b05d24082471cf2b1e663cc4354881891ab402c7df90211e3a235430448d9863a02fa46bc23f11ab21dc44d8338915f121c83c488f863202fa438c8e3093521a6023849a90871484287841d21a5088e1118614904b1aec42547af80da1eba3e3c0710fba185405980af09be13a40d085d70f8e223a3eec071055210023c9c793267e3282200c04b028610023eac03d26d2164a19cc12506710fde89c83f68f5f04f405946cb942629ac0428ae880d71b2c03582648f23283c5608087150d1e3634b90f08e531c943ff46fd88d23002373c57d0b9e1ebc30945f789fa3ec22bdc2e71ef51596025948488070b3c22843efa662268c129426b895a09aa1dec0f522390cb61968a2d0112294a196c08501062e12125c16302d24e542d740eb8f1a316a05ec3bd15f215ec1f780bd0806302a05ec0eb0aca0fbc12581ad08fe07dc10f89fb13fe0ef41a981910c9217b405e87b7213217dc43680e906620cb45318b9f0eb611c422793030ae634cc7db8c471f6614cc41345658af6210a2a4d04b085b0b9c7f443bd877a100e23b8564877b03ac40983bd085a092c0d683ef017a11fc0748c0b08f6087c5ab882510d201f43738a62877b03ac1f780bd08fe204c07484711835092e2bd80eb101e092a1a1ce8b20a6133c828424b84961e441f7847116d1092e1f7824b08ee3162125c87104961bf41f780eb08fe210c3248a63115e1e444ff89fb18161edc1eb8199213221b448588b3077a11c412e8343014e0acc69f8d4b0e0e100c22791c5187e1f546f99317188d0d0e07587b707ae0d0c1f7875b0332426443688b3077a2374485834113f627fc3248b9f065a0a2414383530e5231342be85df0c72209c3ee8e710f12163c8a68549187e15dc4508ae48a9312cc25a84db188e15342a4472981d6426443683ef12161ca437e48af87de22ba438c56500a23d7c421847107de03ac4388c0a915f210c2fb8c0a914f029c15944038dbe1c1c3ee85e9187d092e1f7840316d20fbc421840318b2306c125886987de27ec4ff811d01d617dc434833106a61d0c981875b188e2a3ca1c8c3e90e3306c45a8bec90870fbc4218b5688070fbc05e840290d3235c53148659d16047c791484388f61592394c729173d1c5638a874980ca1b2413292910e91208e99c8f06903f18b406592ad0559206e31f93248fe30914157479187de3162394c5f502fe4c348a58c3f0f121b822b2c3ef017a159237ec3ef01d6204c56946e781ea48722fbc0eb07ae39f22bac4970b9d0fbe075880f07dd14fe8bc814e87df49dc2ba86fd175a1bf41f7853f0aea17dc2bc81d70c9203ac2ef857d157e2b5c4c889951612195c23b875b159a46a455c87710ee607ec3db83d7068621c436f886d104e0d0448584b50fba2b2c3c487071142453403c8b628bef2844a308a508aeb14fc37e85750bee11dc54545f788f615d61f78a690d1e2d6a29fc3ef0a7e11c4373453f8dfa14fc5d6847115ad14fe238846f16b510de3a1840501ea28521f7c6fd01d6177c1f78bad086e195c23b927703ee0474075847f04362ae48d48acd0bee1edc84c860d159510de1f786fd175a10da1f7c6fd07de11ec238847724ee2a2a1f7cb5b086e0fbc5a081e3090611ac37e80eb134215f460792eb0326240424b8a090c7a15a48558c431246312a24ec5510a7d0fbe1f78437a4ee2b5a1f7c0eb0dfa18e40b483ef093a307c0ec91c9086e26bc03e8083092e310c5d285752409127637e849d08d6303a24ec0eb07de05a42ef819325a212744808859092e21840f680dd0e861fc237ecc8f017a49dc4fa46e791e229a2332c2ef2309140e45c8502891303b4244428f88fe254201fc03f051d03c63e180f08c9b465473c443986d610e221bc639086d0e7601d839c8bdf1fec2f7462d826a3e0a2eac3991ab5173e31c902c8b2700f47f345838b5e) (ReplayFast.packedGroup 6 0x29366208813187d285e37d86011499071e3ed81c689ab2e9c78d44cda10e2e9c797433386663a921cec4d51d390e5626684cf1d410a663628394852f0a5c7fb8e6f05463fa214bc39d052e0a6475049cf96ce0a3c1f28ac4873b41d414d8e9484571efc925815323ba1b7411543958d3a0a6c908839c86673a145d38e50866316041ca40638666285c199929900c60cc41998b0f0ece480482989cf0e0e0aac8808e8b20a2133c594437386e62cca583ca5914ce203c53443338662018c5b18af306664154825828d064a402a199c06306662d8c5848b07091a2c8c18f84630c020b8c10e8b7781ea264a5b1cb090666018c19890570e0a415434b8b62960f2c1c0314b63a0aa1f4413d8b6306522dba5b9d3b7187d2dbe791806720152db69a090f085030a04745486590ca3bba5b5d05516d30a348254b65a096402c1d9904696c70a945964b5f824e3c8a590c143056127160e481c10bad22461178233017d15e60a28c6a86630cc40318891023a15e4590847f15e62c3c18f82e300aa094c167833b113243ec4e28775028604e446b8325139527160318b0f063e0b8c02a825313b231ac0a0832513892d7641e82e296ab08bc53c4b458042006405a4b418f3222022bcc8910662018c3828bcf0af21d6c536848d028e2cb2448c33100c622445a085f916122c8e117875d00621d443ab831f05c62ba40a98b230fcd2d060318b2111220cc450e8af3065e0d4c587822f07471d7401887510eae123418f8463074608740a991b716471bec8ab4b218662018c94c8b078eb629b2448c3312532018c1988891161e48c4246882508c61ef492a821c91230cc494c8891045e0cc438287750a9a018c536874d0eb21d4c018835b253a089491885910f1203dc5918a71160e4ee42c1489186621c140318891017d0cce199806286630cc458480630666273c50bc56f0ee90cce3ad936c86630cc458480630eb64db42468219143a0ca42b7877505562a62003cabb000d0cc6584806315fa0cc43ad8b2515e60ccc50b85790eea273e2b48a9a86632bf45848063164a0cc42acc31f05c50cc6243865300aa0cc408e8579139e1dd4900906f055641c483b90731d2a1a842ac433180c61d6c50b833106a60bec243827b20ee40dc19283290e224054794888f01a60aac3629074961f0c7c05f4b09817e0c7c0314affa59a2eec8b34afd964a2ccc4098b3095f72ccc59a880f1649285e50d8a1f101e285a57ccaf904fa0a247fb4af99f7e0a5480f4825845e20923c2c7ff1b12368c3c283a92515094e4c9825304ae1e840a94aed9f52054a15dca590576298a574c22f227637ea4dbc22f04ae054c48789b7074744ec1d14ae5842a27fa568c6a300cd26364c68a5895931c4488f4ac186aa0f2255ece1d05ae369a55dc13102563c1255ace1b05ae00d254dc6cd0d621c2a54cc96d1d3e04a4728499193223c62211c4230f0a0d8a445c27b06ca0e641fc83f5208e06c41d98e8b054a402a26ec04f1579018e26e905720b2018c11787710eda2a642b7855f0ae600c485a8a1d14da222c1718eef0e061c146e28dc7091a0c74791811f1d16013c8e780b7016607240e18023286e1f7c54d488b8e061c1438789930a260b3c17d9051209640a43508731127a43ec5d38f230646402c364c6c90e1e264c28982cf05f6414481486a10e6224f44a390fb11162e9c1458f23012a3a2a478c8f1171925be3eb8c3517460f4c60644dd8ee215bc2b9876d00c608bc2af8031153242d43778a1d14da1c142b5848d12de0b8c18e8a29009e1a148e780b7015e02cc26e81c30392000c0118a9b0fbe2a1c2eb4a9ba36e00e41d487bd08320d8a4b7c0630ee21db42b7855f0ad62a641178031216a29b4246870513260bec2318573043a18044b78af3065602544e2496f8dde1ac4117870513260bec58882cf13b2000c01890b514d61f741e288cd15e625bc87d8cf312963944595810315bd2a663b8856f14a61dc42b7857314da2c942c88a9788f60882549c26f229d2a3e5ac880d16b52a360cc8afc811f00dc04745c18b7e170436e928c815f01bc05781c109192a2e1639156950f000465d4a6d964a29ae59888111669294e232936c94770c745144a35a04a406c2c78f4a800f39240978006945328a472481211ca10b8e18982e2945304940958eb2942b1fac2df86dc9427054c92587bf0fea3e324f9c0b3016e1804a1b49df9d0a0b5c75149dd81960caa4e5c2a1050e407a4e2c9c51cf6271e1428e94938b0a1c4d7c29d202923c64788ba293471e0c1d449a19d0a3a9473d8337113a226444290fb280d2656893926493230494730498d94ce204c531496f91ae0a744a8d079206e2e9c794494b853a4cea487c90f1d420a7483a490f85420a7c74a48f190262e7a46bce851d460314728488f9d2a3ca483b8391206d018e031888f1faa1824805827f209522be1749084911f018c7a1888f115e235c7df88e3850a3fa246bc291145122be3b687dd0ee1223e031888f1cde0a747f4488f80c60a4c3c9c2911d2908fe5fb829304fa39ea031c063047e3a2c3c98771059e3d0c73f80be90ff05047ce47938ee23d0c11f849fa0ae41643878fd50d46144c398896f20a108fe3b88f43047e3fec4a88792847f3d0c03180bf047e0b3c24f8e7f1cdd127e1678f43017e0ba473f8ea2847f)))) (q (q (ReplayFast.packedGroup 6 0x407403180bd1cf6402c098819f146e2ddc2ac419fa016408447484911f7d0416073900b008e018c3b883a308321f440cf90f9020a2a420cfc04701ce402c73d83f3033e10661d1804708310fce47488d911a90e8e023889100c602f43ef804711e109065cc854f0cdd039e023869f01ce0904587876716ee2d72120cb0f07e61d9c3cb824111222c3c1d1899287e73a2c51b876720a6049c1c0c3291e4509063b3870300c602f45c48a2d170a15547d990531d3e0884101896c81cf1dc42b980e6820b04742a680bd091a083419e889f12262cfc337881481cf039c34f8047020a067e0238063017a22443ef8771146e067c51d82e2833f12342a680bd01ba01544c989d90e5e0bec0928463043a2cec2d7819f02c607b442f8861219224745038b371679067e753819f03362774019855f006104163b88e8b20b2415c82586c905c63bbc3878a3681cf1dc434f804711223d0c07388db028a42d424689b881cf011c1c08f43017e033c073824111b2041478d8f3305d2248a073c78b01cd0e063b88e8b0ae6415c7ea86a3017e3d0c03180bd20960fcc0298381075e0ddc5b847df935642d44dc4797800e28da397c993059e0bec4d0470f823e0c7479146c98ad61b22120cff90076018c3b890890a26499483e890911061aa4167887711c2489c1208f6d02de229234fc0470871124601d9206887323c420ccba3173e20342328ba481cf39bc3b880e71d490fce06780f9059e4384387831f20b10e0601d801b00a63d540d88381048221d443d8439117a411c1f9877f08325202200d01f053e4052144c289050a41d21f1c7df0fc2476c4f94073859e03e2020c04105120a1c7504047808e01cc1f184010eea051c7c3440187c6011c0398401239e1ac434f82e30ae61dc4391892d22ca12445d08b548d3f05047c344019e863efc0a0837087c701cc146d00b135e39ea13fc75b01d101ce4e3804700c602f413f807305120a1483a8fe920ee1a141f182e3051a1004381804f239e1a143588df71122018c05e869f13ce45945d0906f0ae61f9c31f8b9d07fe1dc234fc7a308091006246814702e90f8e167811d05f604d481b8f2903aa0312146c92d028e3eb2039c27f1faa412c146905500e612340a0814705c605d618f877080e7473c358889100c602f403989e710fe0b8c8b2857317421dc43918a7880e721fc49681471f39011e471817507c639ec0278d831b02402c8108891202a0a7c80f86b10d0a473c1678365008e1f4438180b7016627cc59d80270fbe455c9ac90250e1a1a7c397894112ae23943cb8779146a0e5c809404791c605d48059015053e407c35883e31cf6013c6c18d81008e02bc246807309ce137c2748771203a175c40492cf02520ca478e4073816e072440e4047808e3d2c6e1902501d211dc4b740478d0a0b3c358902100e60bec200900710a21c446b1870b2036131c02340738d62013c6c18d81125a139c05b80b323da3e1c03989c487c705d44d7900a82eb238c0ba83e3138e21a41448285009e12346fa8df720ea473c38180b713e62cec0e187df0b5e4d647b1907b0b1e41c2434cdc51b8e271c027848d20960a3482a91cf0e0602dc4f98b3b03861f7c2d793591a010f8e0ba88e3138e21a454d8289050a41d4171804f015e1ac434291cf059e000c03180bd091a3bfc83b8df5063a3ca409084630676087444e81c921d6207426384e507c641c2434c175138e238c4348289050a41d402780af13261ac44ec82cf05f6000c24690771bea40dc3888463043a07240e192db103a3d8c6b184c720e2011e350804710e21cc2434cb6b20ae264c17d90290e220b3c358804f091a412c43488511ac61c2c82884c70d421cc449e894121f643ac4a6849b1e46011c6c381c31ea905d64718063017a05d44e38bb315160a241429075009e1c0c059806d1dfe3ca40908a5895170b8c4e3889116d637146e3804f0d621a1438180b313e6009c5454bb382ea238c4e38891176e0a241429075009e264c35889d90e060bec04a80b7016618040138bb314f12ede4488b6b1b8a371c02789930d621c0c17d8095016627cc013915717671d441954b8794b2021c613417591c6271c0ba892d170e0a241429075009e1ac434291cf09ce000c05b80b323da01cc6fa89c51f592e1e4e38a9b925a2dac6e28dc7009e1ac427380b7016647b403989c51f3924b642887751ac6149a0bac8e3138e05d44968289050a41d4200c9930ece100417d8cd2925b05d44e39057209621a614690550ece139c364905882eb271c42887710eea358c54d8993098e0b3c17d8175050a40dc83b90710e221a847d68731044a070c4a08f6321d621a20bac77513260bec16784c713b2013c448905720a240a435087110e6224f44a090fb21d6253424d8f23008e032c6c38f5502ea24b45c38ae4975f3a2c8298eef025a26324e3cbaf050e271a5d7ce8b0516412a581c61d1605238e471900b1f7e0a4480a48e384fe238c7ea427f84fe09f48254281847e0a047ea408f80ca023a5d6c6bb02a52e9e76e8eff051639225d0c5f30bfa4402334c61b0cd12e7630e925a9707401c81b828b1d092de676e8e7b025a40725b1c64f009e4a4c4f94805a70a2012584c6b102a50e7603290f0872b0e541ce4a4d931a29342aa8551188d29365268c210aa6308a115c22f0455) (q (ReplayFast.packedGroup 6 0xca43b840458012402c03180bd008e011408282e31e863b74155901f0eea1db480a83210fb63c74090857314ad041602280092042402c03180bd008e0e0480f877502861cbc0829015200e1f6c16b8353048a3e1c5ef822527023d2c1c2836b204a17548094381808a002402382ab11d20d4c07a8009008e011415588e906a61c1c448849118f603a43b39303149a4072022c047008a0aca082c79701a501160048e7b2042402c03180bd008e09ec0228edd02560bbc033c33f1136246419b4045808e1bfc0048e7b201622441568055008a019c80e87670272034c351855f048a00c407480510e1d019e0988965131901163cb869e801301140048f4300ce011c08282ab12a6123219bc7330cc61cda082c0090e7a011602380091e860b8c02282ab063e1db2022c04717ea01143b680090ab102365148864808b0024171831d008e019c0048f43055601145148808808b3d0c1558e8b1dde3c8c08f88088013011c046833705561db4194804704f6018c05e808d066e0aac0338045091a05043ba855f0062145c3b681530d76034c4488009020a0b3c55e8463255a087406683ff24a90cde023804504cb1c14157408d808e2fd4022c067011a24ec046804704ca1dd4157804505f639fa022c067008e023403180bd04ca1db4157827b066e0b3c02243378eea145c2b58047091a1db402583530c5a4ab40828021019a2ad455e80b117561c849c0876d100e115c3c242658096019c03180bd008e09ec15580bf091a033c18e80f9059e09843b38513093e118c19b821d113a070c86f941118e63c6ca0c8ffa84c305d405f408d808e0acc0338063008e0fcc02a848d011a047410980f501da15cc09b820d0ee209843918fb084c34ad41a987070dfe02f413d878b00ca098482b904b070241bc1b280bd1122212c3bb879d26ee1f5c7ae8ad516b229f42548c5484c30d4c3c5806506ca0cf4447889d110a255c13282610cc219b41d883b310e2445c47293768703415c829905106861f52046c3f3011a034e06782fb25590236033804707e6018c05e827b011a0b3c36485930a261dc42e5905720520e04388944901a624f49b54593859e018c05e804704f6164c3b38731132a422483f90410d422b22398d05720a240a482c86a10e2232cc87987308b270b3c03387710b26172e19488748b27415c829905120521a842c9871119150236023848d00aa224437f870706a64ad4956881f0f1600b4231821d035a0cac3b3808d20de14742d289250f3a172c282408d811a21d654c8808811b415c8299051011a3c8a438cf2720da0e4481a48399a96202a404c465259d1a5634d86e480cf019c34a8f43008e202415585730ee9202603386950e7b0b8c95d85731071069e46f8e4924ca3c2a033c6951e860b8c4488063008e09ec39e87750eda15343918321034e48c43c486bb0abe00c48ab87eb24aa17cc1128f9d00ce2024434c1211e31202605e8a55141e29840b48cc2834f1db4171877506421d1c03180bd0ad6157c404898d00ce04847978f290fb630c461281a71855019e7838f091d664ce434b80669013415c82590551e461a5c3ed806684c73c1c759933904c51cf634a8f431122011c37f8705055621a440487670abe00c40748d4b10161cf48bf480990123d0a434c0470d2a3d0c15587050dfe2244031827b06a621a43b3855f006203a44c688011a96202c070917f1c923c2c386874890d33d0c155870510132ebc003898c8d2b1a54404877502861e32404c695008e1c143cbc57304fe1dc234ac063017a011c13d86950eda1cbc3cb82cf05f601161948009820a0cdc44e8899110a43ec02294491e623cbc9c386c500120992022d03d008a3c7a3cbc6950e5e01543b68891008e03e4016878d0ea21d5c13f835b10511e3615980468f17277c745472f855e011a34ac891008e1bfc382869500aa1a8c17d8c7b01d2352c3ad870f90164f2c8bf469f808e015435182fb0e0a1a7a364ce8b1d463a1419b889d1132226c44290fb12324e1c004936b04c91a8e382881f01f2033c34fce0f01d11a560238705017e033c1f9804b01f209fc248c0470e0a31ec44880e91a9602fc37f880b058e45fa20ccb5f20a50fce156804685332a5c129c9911f39039e3c58e8a808f039c023877508320a64023876d0d3e039c2488fa1016d011e073804704a60fcc34a8b0f0d0a473c635831f02820b8a34ac0e70d3e094c38180b7092318045918b0e84a71a7c07380471122018c05e87710fbe094c14cc1470919094e2a68703016e123410481c788ba2cfc5cf8b7b17260664463419f809e35da082d057201641548258f2320521a5c0e340e781ce1dd42b9804701ce04140cf8a370fa2018c05e87510eae0a642488253204239ec80f812b024a1a5c76e8f1d00aa0c849349007059e2b22129c7d100c602f43518065024a094c1908f2f0f1a3cc2129c7d100c602f4171805504a626dc1678695066e43c444d9085207a246484d46a39d463a8436286970dca019c48a8e5111460c8419b82d71d09124682b900b1d164154032878c853302fc1908491053239ec0928f1c85331a8c0928f1b1e5e3cc417482988d473a8c7378ea115a23942248d05720163a2c82a80650d2e2db220cc04707e7018c1d1c0bd1719067e073804725e22df2082c76d01cf011c08280e70ece) (ReplayFast.packedGroup 6 0x384034413382ae3bbc967806b81c24db2034ccbd1e163b7465c81331e0e3bfc510806b0782211499c8a9500d20edc40a85e70b710ae614c82d5208240e481e90370e5a1a6c86642999e163c0c783872d26721a52144c12105aa3c7a130c1a7056604aa0d3c12b0272002404a82ab0ed2001c967412b8272041419581a716fa4b3c095806d26da123466b826105121002130d00b16d23d5a095c04123d239ec095900a834f002404a832b02720414117876911722df496781a70e76001c02791cf1b0e01b400180b3091a137c9c58cd70b0a27143bd89a2800f001c7458eef025a414a09cc009012a0c2402a926906550416004809501d2041414c88db02723e2c13d88010d6e08bc155822704c21c3439d835305720b5480390410e923a1215ccf0b1dba3b8c38a8e488273025411780e900121adc14c88db0656041409c87730e72089a130c26120150a66195810501d2200400480950532263415c87730e860d4c57e800b23c50ae613d82ab0ed2001c1308b7885331adc1178c7b0e7214641138772820b00243a18095001223c44ed86b706a6095c0278104834f276c35b835304ae0cbc027900b1d163bbc020812d0ed2414a084ceef034e3b72082c9c717062e9c16a900a812b0254114810502121c145908772821302540848229020a2604246428182861dca084c1050452025400480e9065604e409b813502121dcc00488bb11b61cec1138afd017a278a130d02920b21c547454227a2fe20e2082c229012a00241958743103d025604a81050452255419541df9aaa37141688034812b00243a18105044e0cac11480cb08c611945be8261012a334c0ef4261946e0d4c11480090a320c2c4608b9f0aaa2e4a12cc6b32839094ea3d8ec8844f08a40858227028208fe1b88f7a844f0414114810b0656118c66980cb012a077e933811a820b0cac0828a0d03be236c09c8773137223c44da90b483bf04145068009137223c40ef874306a6146446041dfa4961fd42a6877311721c0c4bf8e96820b0cac085810525ba04d409f41d595f2402c9a09054820b04140a2c7430011042e140823f20150416195835325c60414065806d012a15ac933877302361c0c27c41058502256c7df40bf848a284a04dd05920523c8c8298535021501d69c2821c80c7243c82a904b05463a2a004c009064a01d4004876d0ee202fc153832300c6026c17183170011026e4c9857913b1018e004831700ea123405f876d00120a9c1718993059e27643b8851301ba1ac404d854d0da6018c22e846319de087403b92a30ad6071c38587d31d4e16bc0b181ed10be2184864891d166e04140a28087129630e45a781031e4505167458ea311ae434419b41059496426451240bf8c12002203ac0750eb602fa062ce8b1e46412c82890550fb619ea05fc0c50eea15cc004810500ea0c6c05f82a50eba00c43a88327018a018c05e823101d2296491882530d760894092d1572709041603a875b001201d4082800900ea0c6c05f80750eba00c43a88009018a1b5c0748ae902a503160048075018a0a9c18d80be818b01d400480c5020b0c6c17140c580ea1d6c03a8009063602fc4c980c5001201d419387670462212c07a858513b2029402a8063017a00241188a590f8e039e54c84191d1501d63b6877100ea15cc00482e31e860c6403180bd0136023452c409b854e139c0278d5e80eb1dc42b9809b00ea00243b687710fba08c418c826d28560a644c6409b8eda151c04d40c58df603a204dc0750012018c05e876d0ee2031406987dd1d16039c7378793044d01d6004876d0ee21f743698063017a08c405f82a700aa264c3588259059e2c440528075023a236c2bb814502721c2c85a87df16e604145638089013504168fd860124863d0204dce8b03aa235a03ac76d001202fc35887710fba026c03a8ea30646415c03180bd1e62049452c409b8136124c947803081371b4c118914f0e1d01d63b68009017e026c466807501961c7c23a811a81371db400480bf054e264c16787710fba144c03180bd0136031652c856b1372021c5b9409b9d16235c7528e9d112e1a844a3881880cf4df43f54047802e520a022c98d216a0aea004c04704f6018c05e80092042402c02287d10136019c80f810505c63b7418e82ef1e3a03148824105a03e1a5c15782b3091a4054805827b0209026e02287d1001240848058063017a011c13d809b1dba0bbc033901f018a1994882901d1e3a002c7c340c58d2e098204dc2b90096019c02280092042360c6c08063017a2244023827b0eea1db40a1872f01a603140a98541019601b435d80310066046c28485171096077c04d42b98f1a019e0228705008d011600490212016018c05e804704f601141718edd05de019c80f8697202a0c743ed8f1d220a098644e889b057224649b586e480cf40848058edd05de3d0c03180bd04f60aac73d812b00cd04160a080d3200e031416b83290a5a408a022c0092042018c05e804704f6011408287750eda050c15780d306520316805900705ae3c7489780c4820b0024805804704f60aac7df88e904c2144c2474045808e0acc0048e7b008a4084805804704f60ab42468105028a04dc3b88f1d07220c7c8034105808e0024810900b00c602f413d80d3200e0b5c1c88f1d020a144c3b3901b20461a8486d8818820b))) (q (ReplayFast.packedGroup 6 0x9ec4c6808d016204ac47c9381014500b6005831d005a0024005803704661c7413682af02371aac113402d80121d0c004800b006e1c741198121005a033c06a811b024a23c485a8f8a824b00b41b3864f03aa042c355876922fe053440587f5229e4e2c36889c5168904862388d9a823700dc238826d06a6002400580370e3a08cc16690d3023642d40ea87730ad60e2c0468a36823723c44c681d5065e046c3b480979e46048c829406b9dde04a47824037806e1dcc2b980370ee6002c004809705fa1adc38e8233024a157c0188121006e1dcc004800b012e0bf40928519279e09ec1a992cf063a01ac0954121a2ae0acc027812104b504ae76e82631e0504960058009012e0bf435b82570032366c22b8037012e002c00482fd0d6e095c02780411371048650a835a812f00dc157809681b3008495c409780121d0c1a980370ee6146476b855f006215ac2b981d50e7e002c38e823316fa28dc3e89157270a02dc57980e11daa1a7404b40a390d23e7204bcedd073a392204ac23d1d6501fe0168125282d00de005803700120e1c17e871d0ed222e403f8065011603a496780952575022e17e86ab0e3a08cc38286ef22ae4d3412b8693227600642f78d9a80ff434c4ed84570a8d00de0048743006d011609781211e5900de00487691172011401b86ab00161c74119835301161c143798707063a123403f8693087a3ec422e882d0042006401480d901ae140c26280a3014e08340d5812b0bae1e043bd87830c7e146c4a483a705fe16bc0c28097105504ae1a9882d0466180c31f852522de18c42cb859904aa1eb44a48377105604ac2a487d717e104ae76e8eff07663bea051c0090e3a3ec406b80d9003200841a9843d105a117411986ab0d2601fc24680b10392070c0e089c50f021dec31f851b259e4db42d780e1011d025e047906b1a0228d41d9842c811700243b480450016022c21e809701aa05341098045011600243b4800b087a00dc04b80d5029a083406c80290032008411988b906a601b4416871d168a1c0c26f84e909ca4e2c7e08b7d282616bc0c280a30bae1dec4a48d01146a163c1428f62814711740d540978e3a3ec2045c00906a6011401b800b0e3a0bd4045870307163ec2045cb7d259e4db4070811a808b03a401b800900161c7411986ef00fe022c72b80450e86002472b871d04661aac3b488b922ae1bbc03f87030e0a210c09580a3012e180409e802901aa140c0a684c5138904f6119918b09f622aa095c23f043e2d142378d9a808b1c0c35587691172455c38289f300961d0c3b488b906a629b44eb804482373bbc76e827d1da901b66aa8dc505ce32ea01bc10b00da002400587050ed200dc1818065146e052c18e800a806f002c036810b00121da4045871d006e10f40a5809581aa3ec201bc00b0012022c3828037146d022e38289b880db0ab4036406580ca022c8298abb1d3d022e096812f1d1501b60858b7c80cb3bbc55d8e48806f1c7421e8fb101aa0232005c0090e86002a013c4630439002e0328095001200dc005806d0ee6009c918847f0fa20d4c4148c9b00d214441cc827b0236022c8059055209641447aa86c50d36483c445408b85aa0ae48039041206e022c81a411b9dde3c2c76e8eff05323bec045c3f71261009e02786b7045e095c2468147100a29d401380310ac602ca036c0950012019401b91cf0d0a0aac02786b7045e1da439d88b914f2334c9be406580120254005803717ea276c23f806d023a43e403282cf0236022c020900b2052416474590bf1ddd046e04a800b006e2fd4004806d21f2276c46d822f023a019453a876902a208340828d8d00b21bbc03c82cf08fe04ac5a08a9115e616bc0b48f4b1ede39544ca8f54820b2fd409580bf911a2a4457985af10de2cfa032cbf513b611fc35b835304ae01640958a9100ca24a2036c009012a002c01b8bf500da010451b814517ea276c04687730d6e095c00b801908c6157c08d406d8012025401b8bf513b61da4003812b146d019e3df80bf009e019a005c095020a00dc117800b00da236c85a822a80db492c31587bf06ce013c5b182ab253a08ac339922b0671002e04a8105009e00dc117800915ca0cac036800b027a1dcc38287030dde1a148e780b500f229d43cd91b6801701b4572804f045e04cc3b98139001629d488892552455002e027806d0266054c64d800b24be15ac9154139809e1adc117825726fa29d43f541338e0a261a082c037012a041402082b313722bcc05e89ab0455041601b8009012a1adc11787050ed21bbc45c8b75025626e2020c041020a402a088ca871b89042615989da811704140458108820b0104082410f9b8e371420b4105939639ea01bc10508ca00da034c5190ee500de03480371f15022e19f89a1113a221404590231256421a01bc10500d20cac004809512aa449401b408f9d7a3c0c2c78f0c806f1da446d811d08fe04ac5be8707006e01940ab408b84d2239a032c33d113a221446782d511d900de095832b023a08bc805902920b23a2c777904b00ca030401b8cb3083e043c0888889059e20cc047808b068606c48fb910103023d52095c9c7051901a60048743001202540828139025609ec0d3877304c20cac09980fb259e013c03e854d08fe1adc1a9825b06ca4f3c15c8931126e44e445e891326da) (q (ReplayFast.packedGroup 6 0x371c14a8d5680770964522400580e20c6c00291c723e213741144037802e01143b980090a32008400b800b011a018c51b40218012001c00b8021054a0c9418b87730a3208a2010c007002e002459683170ee614643b9827b011a1d0c1a985110081005e005800700121da400b8021131a039c30a847701d10086003800b004201c4099804f00960192010c0090ed2039c00382310ec609b485a801700160aea00bc0090ed2001c005801708ca4b3c1ab80e6802f11fc00487630ed20084003800b08ba33bc30a806101ce28dc00b89db006e011a00bc021000e002422e8cef002e1aac01d825700c900ee0108007046200243b1826d001611746778077002e003436980790b0a00ec032c317045100ee004873b0ec609b46c6800308c6285c57140218016001c00482a900421da438280e71319008600382a90016002423287690e0a039c967400b808a002401d800b13b60084032877302860a5c21c4065808a20dc003823100121b4c3558065229e202c3e28aa480cb0084074845d08fe00ec0108b7d00121aac00386d30e161da4022800b13b604740068cef0c2a008c030814f006e0d4c28f84ed0be207142d7843d1c16214c3d580648043011441b80090076002c4ed80070462008423290b50ee6050c14b806787462bca010c045001200ec00589db00421dcc0a182971372002c02288b70ee5008602280090076002c4ed80070e0600844dc806704e601d4111804b26fa1d0c1a987cf03be4f5c1e24075820e1da40a782730da608c439c87030d5620dc3498585254603b407984c50352285c23a821e80cf20dc4ed89b90c2a041c369827900ee0034355823114da02f439c8aa522ae161419885d7142e4d0c3f083af06ee2f82010c00708ba185400386d30076117413c807700c2003487c847f00121da43558045106e002c4ed811d0462053c010803706a61ce428f8aa522ae161421e87cf0662175c42985af26861f84032cd01053a025201bc2cf0606026c19d889921f60ccc149807e8043083422e90f9000e00ec41b80090e720024355823122ae115c01b400b8076001c00480bf08ee002c01083170452095c02792ba804319dc35b827904520084090400b80ea001c004874104da08c405f873b22fe202c8a786d30ee609dc18b8229059e11ec04b803b023a002c4788063028e16440328f9c801709b47c08067001502fe03a8f8b028a0d4c04b807504da00ec003823100121b4c35587690296053403886850c2a08a4036882d0e3a24d40748703254613144e28b451b3611ac10f409780ea00ec0038009091a118c04b87730a9a15dc0a38063038e2bca04bc76906ae052a032c33b113243ec032829f12a101d601d800700121b5c41b87630eca052c03882790eb60c6c114813900d71174074403d817a29aa01dc045000e01d401d82a9050100ee0228f8b008a20dc0038231001200ec38286ab0e72089c074403b80121da400382a700ea05141a9804504f6047423f843d1182147c035803d20b23f547918e8b068600ec35485350aad00f619e8095113a00f426790eb1062126c07786a91e35025674282d11cdd01ae7f9806b20a101d6022800725760aa47c54041818a010403a80950fb6121c221869b0dd61b9426986c31d4901d603a8f02812b41e477f8269206d01fe7fd84d51f9101d683f826920710196266903c8093080410f4045864a001a005c21f0291001e005875b000d00de05f85aa805b205c0f4400780121d0c0034029805a011404b4007805211fc004800b0ec60d4c00380490d6e013c6bd825704f612340328037023a04ec18f807506ca01fc8058f2320aa40a482586c521961f6c4438b6f117a1a641fa905b07322d9203fc04105aa401c11e8f1e80eb3bbc76e80951e0d00de005832900160c7c004800b0eca00dc03280490d6e001c02782571af608bc1a9871900ea4b3c3ab835a80eb00b4144809680cb002c194800900161c6402486b70052001c49d848d045e1d943b1803708c601948ab807480cb00a4004800b00921adc003804f04ae35ec2318765006e1c64290850f127612341178763259e1d7422e875712be115c2c280f9008e087406680ad039207049c084c50f0a1e04719810e8093002c1a98049063e4b8a024c0490012002c3b182ae8093002400587190ec600a400381d50e7e0d4c5be8049028210f445f4049809639dc03f80f8800f002400587630566001a020d03d05aa3c1a003c00900161c6402486b70eca1d8c0148109000e08bc020932104ae2df451b8acf003e455c95d921d04060412024c00900161d8c02083530eca0ac402492e300ca0c840a58a3680930d4c004851f001600243b18765005210f427782b100823f344608395172500a6005832900121d0c074800900521adc117800b0eca00dc38c87570092013c6bd835b04ad012600580090ec603a4014822f0e321d9401b86b722ae212c0588aa70eae01044dc835b24aa4b548fb93a9011a4aec5088a4902d63d2c7b58e5500923da2014c00900161d8c1578028816317cc3cc87e28147068ca00406b85a240e201bc493092a1512016c06b1d6500a600580090ec607544dc400b806e11940058009005a0bf435b80370e3a08cc18e812104da008400c8029019e45fc7b382571016046c30d87f508ee1dcc2e093cf084615cc2b58b7f0456) (ReplayFast.packedGroup 6 0x30bc0d28a5910f201820d2cac713c6279c2138113034a09520eac7890f4607520d2cc0103262e340968089034a4e720dcc00b006e06e49b681b9088a0904035844b04fa06e423186370bce0d4c21387f30496064c4068b5900fe3e4c05d813d0b5e1d1c53384fb07aa0f2c624424b901a3032120c80d183906e613e85e7088a01ac1208b15024a2c6c3dd819308c62b7c0ed909110da21cc42d88b312ea200c3a381b915e648c438287a30ee64f542d741b983260f640dc93e300fa022412e8b290e062efa120c27d088a01ac213846304822d2c8d4886f1446516c2d7424188c618dc13e803708960d4c03584270fe6007c918824b0f76090410e8281167e04f451b4241884e007c0a987032462122c12c82410503064c0ec8427003e18dc2f3844b07b23e6c0e291870b5e0d042f9864d07563de40b18293257d090659f82411725092e31b8b49049625a213ec44b06a611140358427157e2ae453b87f30c6e07644068ad508c629fc8d49091144604f405d886b02c628443a384fb28ae2b342d785b10afa176c5cb425584aa309a035c00b006e01ac213845d158e2c9423a827d169909fe613854f021109f64378fe3185d09a656f816914fd098e1c98b1a822f1d0c07a8573173900366908ac31242045c3ae80a70e4e003419541f18bba07c211ed38514ea08f2130c601159e084ca2188eb0446086c1ab86fb00664c1c53c87510595096e01b8a6c84b3159c49081171a42274426080b484ab1c0c8888a751e8d07c60cc87bb0afa191c0f89214847f240c2ba899c847b18047f58153279a1db2115c4b70029089e167821b04461c143818685071606ec1678a311b3620ba048c2cf0d0a28c4048862d0ec60caa111d38502a60e84694421b8c02490c4ac81ca84331b5c3b9420f8ae61dc43b986ef154905661a3815883e306642be81db0bba12d44138dcb10da14e49d641cfa346310a0d3c1d9049607c200fc7890f4629042d7400b803e00dc0d3800a83031e84380415b8112304a00fc15b0f7e002c05e847f006e11ec0c08601253a007c8db9111074225ec5c7899712f10606005847f0302002c05e815b08f629dc2248b1b15be076c0c88999132e1efc4c1923d165e1fd40c68e970a9a46820adc00b017a11fc0ad400b88ca002a0d1c1d903f61864518400b8346002c94e80370c021efc88891b70742073c00f897b171e278c4bc401f803a007c4bc41cf8f7e444494e8601033a26cc0e781d112f2081c012801d0165077e7ac905d0b1e418a06dcb25020e30bc0eb818c80c72cdc48d88c303b20dec57a400b88ca11dc01b8c33158e068c06d8427025a30045928193130630bc03181c508e6002a06dc4650346077c382923123b21e6c3d08bb50ec211c492589d501b507a63828a8883bf068c563898324621e24592842703ab07643258c2e8347068c61a41cd82c6515c61741c986420c420d1c465006e068c0e3c1a71865068e40985e50fa211ec23281a306a6041c01b8b25060206647c9854d04fe342a0e2d175227e26f20e0c5731a15069e05e8b3083471194167818188e2113a0b5c1f3246e32c20adc03715f902a60bf815a813f17fc6e680a9013e0734537415b8c7e44820a8c1d7235e392c50340af984e29640578ac6829310a41e983d715e1051690085ae825704ac365808714e504f63f7813b9c96426209cc3d91bfd04be4378106825b2e341ec8c00825706b404186ca824b1fcc58d41218c9206643db90c72471038e25a85e90c9206643db860f11ed00de93b80e3006e463410c811994ee043e05e8ac6808f011c58040e3806e2c142fc918d0432038c079cb33017a30d2071c037231a08641078b050bf2109c2b8920101de038c2b4847101e5042659580bd1859041e5a68105817a2b7a079c44f133a440421b40ef93ea2cba071cafb017a2d3403187d71601036e54985c0818b2b5c05fc80f15a902be61a8c2d13622d3201bd299006d011e3eb8046806f00dc24592cc806f00dc80b92cc806f00dc31e8ca90aba197410d85bf0232372201bc09b186e026c966821b160e15bc90080070afa15a45638c35185a309c3da8085093a064c01b8c00813702f41b9407180e202d204bc7f3080d02562f0816903690236983853e80ff2b544378b5880ef241455b4075835a24fc1ec8bfe80d306c472e40659cba3e8c14d8f7480c72b1c0238b4c80c30f5461340478322075c31c8169228245d2020c7b71d5500de31e856f08d62c9431c81690c8e109c2278c110e861fcc0ec81f110c6219c48186e6804304a40978e42802f04b4758400b83b23042004c93f0769001e4fa8582800b001c19180170016001c0048005004200dc03089db11e20a5c020804700e2012c8f88d5f0bfe03a4238847b08ee37649b0815b033633d40284061800e08c40058005006e2634010808d00e231ec074827f0c9e11dc1b382790db2202c18b862b0c5e08a406d84dd009e00cc6af819b0bfe376201bc017000e002401b832500d100de00380370042002c004806500e21adc26e804f0c82357c0578d8d0bfe31ac001845d19ae04446ec404781c6371201bc0050016002423292cf011a14640734005802e002c0038021006e01c402291f10009011603891c70c023fac13c40058012001c01b80710042002c00b800504da04e4114871d046200ec05b40419c32))))) (q (q (q (ReplayFast.packedGroup 6 0x13e2059c10d08c6194c005800525fe04b405e80f313ce02cc381823c816702f42318c2f08c6194c0058005053e09c448d863703b2190c2be80bd025a06740f08c370fe6234c48e886101be247c46e86ed12d6155497f8743018e30043dd880302ca02cc0b192d9194607bc3c4849701ba48c40a98527171a1b7c2af8087237630b2059c11d0ca6002c00283fb025a06743288ea7016601f43c484f103d6330a0b2c74701f614e49518c2c816748c405940c784e2247c46e85550bb604b43008463017a27944f089e70f8600e48e3904d172a1e2436f8b8d0e1a330c043816503d613c426c91bb018e08aa086c4630ca6002c002812d017a043452c416b8bfe15ac31f84a10b4205ac2928f650f52206a11ac17f0371078663b8978827b08d411781ec81671804753821b0446013c059802306c616143de9436825f067410381e10ca204f451e812e821b0fec05e80f3135a10c43008be113ce0432165cc6b05950bf60058c6b000a0d4c17ac43314a10b6e3298aee859700341a942bb8a9a2f42006c2610019092e1258c0e8573203462442b782ce18dc32982b7101a4ba41f481d9146610c48e893230aaa154c1bc807d0b5e310c62584b916f90ade31b8653183a076451984310a9a155400283791882073c5be870723410ace8888be2825b11bc231812d0ca60aa2156c43b00090aa605e81c5000a28ac14ec431182108563818f4683674fc45f8412d88c60a7410a847b0ca603a432980bd158e29641548637025a182c3d192310b4226e45b9855524f63002096c7430552194c31b80bd02d204b47d08b72825b1554042894f1986247c3c4885b246204b40d942a98c6e194c7f19113154e2dcc0b48555010a253c661891f0f12237442d87cd02a5085623d821508c6194c074421588f6085214fc0bd184d085614e84630ca202f410a89e3053e027c30542a7817a300204fc5f30b02045c0e0900f0c7e027c3908b94853f002c2c4874301ea15cc202883d062505660b28158853b11bc05e84631772002c3298005053302f42198c10852f303c1ec8ba4851b0a1c4ca402d819a00b2144c27b139d0a1627f85f685031bdc576416b892a05aa06dc5c701b509fe0058db284fb002c67a41dd801624ba0acc1dd02b101061ee804080eb0fac03a4077954601da130c00b080505ee005817a84b3002c6df425580162122127c037091902c63de80b084831ef45a0422780160eb2111c00b0751086e00583ae83db002c1d341d580160e920e7c00b08a107360058452838b002c22641b98016353a0b0c00b02c1029600580a4834f3a4c33541a380162ef20b5c4ad090905260058712827b0684505412f8c220b6a06dc5bb0fd5027e2e683fe812f002c6434091909a213a035c17f0b59018e05e814880c3002c12783af00a60c3200fd2e31b364b12006c4330009002e01b801f038e122c01b801f08960034531800b18b2111460d87f316620d4c213806115a6118c5ab845d181604f43f680bb0c6618e415b87470b5e05fc2fa86670b464f3c30a809080c300dc00f844b001a2cc41a98a6301c2111460d842708c62d5c43780b90b5e21ac436886110b607b40b1845d07aa515c6058c3f25de3152006c48b003e00dc2228c1b00163164225846316ae2cc40ec87f306a6191c4ff89fb084e018c5698261013e315461f87b50bd21174605800d033242643f68c4710d621b425a886100c2209a031c01f006e111460d800b18b2112c2318b57166207641a9842710de02e42d7886b10c2460c04b93d707aa311c61f84b50bd611746058b9700c318145598d26803f002c0308063001601840358b5b186e11142258c1f06a62cd431b801f14d21fbc42f88612192247491c894f181e310c8898c5b0bca19542a98cf91895007e005806100d62d6c61b8b35088a112c213801f18b6179406d8ad704261174607800d0332312c5118f9302c6153c0e740db8016018461b801f18b601ac5ad8b35088a109c2458637183e076422e8c0f247221ac436866f10c2216c2a6816a803f002c030806b16b62cd431b8445183e109c0978ad7003e069c941885e80d7002c0308463186e018e05e8b3480c32044030800b006e109c03581a300c611241a980e9164a2d340eb863708d230040cc9091144621ac0b1886103e6038452c8b3b27ae0d3c13f80da80c7068c592806b169a278c4f38061001600dc213844f18221fcc0748b3b047a180461786fb14f21cec3a887710a9a036c0318199073e00e460041a380d6002c01b844508960d4c0d181b926da28bc1208637006e2034967813d08ba30320dcc1a308960d4c03084450916089a0d1c061001600dc097936d00c201ac0978213159e112c1a98445084e18dc51781d7101a307422e87f3181a066484887ed144621ac15b816310c2068c4a181f304ae1cfca34412f8426112c1a984450c02117410d8feb11d6003411180a704f200c41308233012101ae237800b006e118c0748463164a18dc0358a59089e278c4f38061167608f461786df0e0a1c0c2ed8b8d184e2e1c2aa894f1786247c9b7810880d7278c4f38061001600dc32f80e880c320440058037037203a40dc8ac700d630040c98b25084e01845a6812f039a288a030c1b900c206962378c1080c306e4563806b1802064c59286370bce109c1fd81d9089e0754918812d038a) (q (ReplayFast.packedGroup 6 0x3943a180150c7e15cc07a899d022e07044d4866926ea14a425584a10c3e13f40ad846505b605440d9934f02ca153c519415b90a217cc5e79131062208cc43e8e8d22ae4c4c3c340e5839e03940ad41978166194c0d280150ca6027c1a9800d02f2065623282da82f3403c7f187a328ae48c40ee824102f20d8a04fc573001603d40018d971f961d0c4ce89a9013e09143ba885109425012021c0150c7e02cc3298a7f1696269451389a700862d1c2188a33000a073c07a8743133a4dd42508b9116a5010e00a80b30086000c04f802f88ca2a3a012caa90ea61efc807864f0c7e0654012802f25fa06ac98684c50661065655485f301ee4c4c9804159832a05620c6c315062609443f240fb80460af2072c0e50009005622b84650b5e005404680fb0bb602cc31b865305b62a3c21880050a76073c0b287430e3d03ee23285af0bb6023400a80fb03ae15f422e8197183e2fe45cb819915d606342598c150a9a4d920cbc16f0bb618dc99a8a390f12217c4308153219224743819239129e300a07dc5af011a05bc00a80b30c6e194c5a58a3908622184002891d039e1d0c4a78fa116a1023622b808c81d7002c3a2408d802a16bc0598637011a2f745a381d908ca27044df85db036614ec5f280eb17c615540c6819908ba2f62075c5631509023600a85af0bb615f431b80eb03ae11742328aeb011a307c5fc8c15172e1d7425993530a9a1ec2046c5af002a03ac0468aeb08ca11742ed8653001a0d4c07d824b03323e4c2aa815119f2059615c8c4a81f716bc00a8aeb08ca075c2ed857d0c6e03ec0b28aad0a9a158c0c68199180903ee575894f0aaa246c0c690c9033207f460280fb2549059630081d70c6e310c60189ed13d630ec5cb823d09664d4c37d854d244629e20a8cc41101a310a075c08d002a16bc059863700862d2c0ec8465134a269c5a5800b0bb615f43218a8f16b618043f9823d0dbe1bec381870514f22d4459f873b0ea20b1c4a78555010e0b8c48d891f01ba234c46e84f109ee13648dd80fb0966152c5a9408d88ae023400a85af0bb618dc329815102b60594075894f23ce15342a98be317ca1d0c4ae910f036505960a88aae82b70d4c0068bdc82a3023432980b3002a047410e85af18d6075c1a980e1001a2afc42392c281d7247c42d891d10c2246c86481d702d2064490c943d28a902360598b47002a01fe00586530166047457140438166194c1a9800d1695005622b846500fe00540218a510b5e2f740b785b5157e43e422e8427285a2fe203fc01505b616bc00a804314a2002c2ed90f9157e098c0c8884125861e24436923102a6216c5c0870302b606d2021c0b3169500560b28043011a16bc23281d90bb615f405986370ca6190c0d992cf02de10c499a91af26460014075885f10c621844338a051402073c3f9807f1186240c48e8613214a427c2038a2302a2470459b8c41068a1c5c06481970a62126400a4165808602342d780b302ca11840d38b47071e2d220d3c0b316b1010e2328043011a194c967865304260b2a021c1a7011a16bc2328042836f087416540438ca600349a7804318b605a442087d722a1069e005808d0b5e02cc0d381b721f2289a0dbc0b3144e02cc3298461001a0d4c5ac8a7f16920f740c981cb1201069e046816581662a3a046c465036e069c0b281d90b5e176c31b865308ba02340b78431235e001442f8863039e432448192392382072c527408d8bb615f4329800d149226fc1a990f9084e02343f98bd9033202ec5cb8f93096614cc4908be4811b084c4e18bdb0332288c7c981630a9a196c894819b011906de0d381650b5e06dc2308aa90eb21efc0f0816f086246a451141e1955e2f94337854f056506de0d381650b5e06dc5248a11086221ba0dbc5af02ca069c32981b7000a10c42198aaf00862fca0dbc1d90bb618dc21381cf036e05bc8d78863120647040e5c497133906de4378aae834f05942d781a708ca002c87c81d90bb615f431b8643036e293c91c819914d221ac7c987f3172e23cc2a684b30a5e13dc96b8a5e836f18047f5800b21f207642ed86370ca6444c3e181a10c2200e48e387890f361b7c006898b06a62e5403c8a5d036e2cdc9a98cc3123e058c46e92e11d4d06de2a6854f0ee21d3c52f41a788ca194c05981650b5e11740d286530bb600348d492751f2621ac0d381b715ae05a48a88841147e0a5a0dbc1d90bb615f431b86430fe6010c5cb88f3096614bc4908acc834f2ae40218c0e834b087417e41658b5e059423281a5016611745ad8a27168e2d2487c88c5039e1d1c0e041a583b202cc3298b47144e29fc21891af000a218c11f81ce82d7370c0cf81ca82cb16bc232800b016618dc5ad89a5144e43e41348a7f08ba2d243dd81650f121e6c3d090d91986212c0f48b3e82cb02cc5a481930bb615f4321923102a62cfc38183d916a206dc8ad89010992215a072c43b06a5030e0058acf04262a744a18257034d010e3f981d90bb615f431b864302d202e40c8866f10d621b443086ed11e6216ca2a85cf018606d402184cf01ca20ec87590190d4a126a096d16302d504363b6879f109502ce23180b3017a0692063d1d307f102ce05983fb08c6194c154800b135a0012059c47b025a02cc329846307f60aa459d80e88167194c23183fb055202cc32984630fa2) (ReplayFast.packedGroup 6 0x5ec2b48197182506968c18125025a093c10b81ef08ae2ae455f917102f62b5a096c45d025a07bc22b8125008606945578bd917e229245ee81f108c62d1a0f8c1d90bda0f7491c8af710da4b7c2d7885b1166058c9778cb10082259c5f1807d04ba399c90041a5834a00dc246821114fe2d245ac8b4b02ce064c1e341a5a35205b493a886d10b607c40b38051057e06920f8cab915aa22d455f416d9422293c0b68a5083df115c0928043143a2c2c58d900d14ee07bc127821115be064405c886d10b622cc0f88b43162907c61e78aa122ee1ecc4f48b2883df049422b845d049e08440f741a58ad23102096d00d024b11740928465025a05440068b0b031f2c6c0c78a7682a30544598412d888e11645714125825a115c092800d17da302c60d8c5922e223247439099036d04960d28457025a010c58a8b351636049423187bb1332265c56f923910e64954382897514ea4b1a0d2c457025a4db40068bed08c60692096c043253a116c0968467034b07c40d28b5683e300340f7412d961604b45f641ef962a2ccc5858adf116a2c6a0f4cb310b6a2b4a055cb0b002a2fb2030c24508f20184026890c812f091404b81a31ba202aa0e5c15b0b2905ee0bd804283930d749f68e6282f71efc2ca41798dee4eaa050c0a10979027604e8ae682b71ef43828bb514ea4f843b68249064a0aba096c45b0019025610d815f03d9010e22e804303922bcc51b8b7b012a085c1088a91167e064c93a886d10b604b494c8ba2825b2bcc977923503962e4a04ac04315e62e7c035c4570019010e22e81c900d60844021845708ca04b40ad85af0bc218e404a8b49144e2d6c5a58f730c8e1fcc0ec88590e6a1bb431e87430ade1b9a04ac191258638ec4368a4f10b6020c04a415b991e01aa096c06b08ae07241088465042e010c55f8ab914fe2b5c0ec81990fe61eec64785af02f24a6456a406b8392009c22e846503920824021847f08ae003460d89fb181627fc62c8b570fe648e432387bb01760664435886d230645c45f6806b0fa2180459d823d102a16bc37d870312ee15f431c8a79187e244438681f10bba1d2c363882680d7119422b81c90412010c0068c1b181631645ab923910d6460c8b88bed00160014001886d1166242c0cc87f301761eec3238a6313f631541ed83b906820ff40bd815b0b5e01ac3c486e1025a30fa0adc3db0e8e48e443581d90afa18e42ef88f3024213dc2598537188e156c2a58543187e0c743d780871d05010e0ad929900850786120807883732b7c58d81b91629056e22e81c9004e010c2328a1d0392082422b8b3515be2cc458d8b15024a1eec91c886d219221cc46e891b12ea200c3a387430eda1dc436f87030a9a2ca42f18087129e07fc26d863326ae2caa021c1c908ca4db410b821108ae117453b936d15b6056c50d8b1916262b741ec9239139a010a0adcb1b143a056c56f41cba3d616ba0c7c463031d072612781c9091a111c0da41c9849e11740e4848d084e002c223800d18162fb460d83cd08ca118c0cacc59032a2d5a0e4cb1527ca11942318b1b166a2b7c2468c6b084e2c2c0dcc3cd032905ae300816b02a61f9c8e79242836f118c5ab41b5973e003457941ab87ce37520d3cb57002a2b7a0d2cc55183622d460540e5801a03920cbcbe318864d8c60141958fe61eec546418f8bce2c5459a86e315bd05e684c887310d602ec323857d0c72177c5cb8613096616c427b83bb1599059611782330e860c3a021c5af10da18ec021415b817206446714151983631646058bed26c62b4a07bd2e91831039600280a9983610c45f6406580ca02a472c82a11ef9030e3ba85130d7d02a6032829505263992021d17b10b645dc593402f86be0bfa012c79d192d0036232800d004a0b6a006c025005e003402186370ca603943a18fa11826253c2aa871f123616dc60a4051832227da012c465004a00bc0068043002a194c07281b30e860adc9a7805101861174125405191ea09ac33f85a0804b00bc0068043002a18fc05980a90c9e01440128aa90f7e266c78a92610e8e03dc0fc89f08153194c00680e50e863e840178043015211740618c0303fe1c7c60240c38c6e48e411d90c90fe6246c4a78c4281532f8c0ff871f17c901fe7bb836b1ef100be0598b4b016600bc329800d01ca02cc5a38431134e26940ec8043002a18fc31b85f30e863e845a8894f0aaa246c48e8a331186218453f8a3903e616340b180dd16b627bc9ba9171092e2d4c5a4860720cd0036021811d002a02cc32980c3032a05e402186530166005408e80c30c7e1604006835300061d0c03f85e5101a056c2fa80a90b4a05fc2d1879d261a06e422e81510ec24f3c3b8854d0a263e4c6c8818f103905460a88c0f0aaa13d20adc0430ca602cc08e81b680ff1d0c001811d002a18dc501807f025a31040ad85e3100214ec38f816482f3010c32980b3002a0474061802e82b7119462d40c38c7e05e4a288ae08087005405980430186056c5138a511312262c524819708c2163452788b514cd065e0ad80c314a229240598a2714d21fcc11d845d149d056e32980c301ca010c08bc21301ea1d0c2b9899d03820ef491691310391030e00a80430bea194c59d80a902fe030c40440438c6e010c0cb811714a228441a68a48804b3e5c02887bf08c2498401241178ca6))) (q (ReplayFast.packedGroup 6 0x77e77a82df205d029e72382df1d01025e0fd80a705d60bb47878f110b1e3afa047c83f012e340404782d51e9e163c81c40a783be0bdc69d4097812e029c69d41fb9a02023c1778f6d20fa163c84541f9a1063fd4174905280d701ac7da8f7b05d23e720f8c00b17b107be391815a831b403c9ca87991096079a018c031031907ae018941a81d700c407541e980622a120f3c031041d022e018808a823700c408d403b806200ea0f0c031126507760188a7883b700c41ad41d98062129a0eac03106f9073e0188b94839700c453741c980622a920dcc03122ad01e60188078836f00c45e841b580623e0202fc03100bd06ce0188504835700c485a41a980624f820d3c031272106960188500834700c46a54197806206a20cac03103cd063e018913a830300c48c5417b80623a5a0bcc03122fd05b6018914e82d700c43fe415b80621a4a019c03100650566109800306a6115c130848c82a305447fb88af20a905460a882e505e641820a8d00305da3f6a0a4c2d31cd1051e2e985c323dd04fe21a8b24827326141e683df07ca2ac203fc1390ba201fa09ccf3b1e7a0da479a412d96ce0a3c5c541258b7a0e2208bc1b317d904564a2904905ce3bf207cc003039d03de07b89e2803b03dc00e89e281ef02f44cb40df846608bc6cb813e803b007405cc00308ae073a00ec9bf003a000c1a980050876265a00ec00306a608cc117801d005602e497140c997c2031e05e8b0a817709fc0ee8de104ad02e64e980f8806300c42af875d117102ae2bb9392814f0b4c75c858f1dc9025e17582df1e9a163c815406b80d60b941798fa480d73dd41768f7e80833b1476482e51d81009e96284151151004ea3d932f04a5000e22e806b0006025c59880130082118c5ab800b21f22b4c961886d10b606444ff89fb014e30fc60580a9004e2e7a054c5eb0271010622e806b012e000c2328c5908ae306c3f9801308c62d5c62a87b51662075c00582cf08fe302c0cc8005153a2b4c84c80bb0bda0f7443692df10b622cc0b181eb196201041dc828d06820ff477681d505f6409a035c46300d61174009800301be002c87c8a7715be115c58d80b910da216c4cc8997014e2ca42f38191162a009c09c8af2814f000c2bb8a84810715cc59c40138106025c5f68083012e06dc22e8083012e11944ff89fb1662004c60580a9050202ac0a881e9014e078462640ab98de000a054c1990106025c0018c5918aa0c1c1e88ad31162084c9f28c1a8107020c009809701522c2c0558aaf001a116c5f980b3168e26fc4e0880d17e219bc38292310502090415d40a98106004c22b800d1636119459a80a908be29dc56f81db101a2ccc918904d0f1217cc65385ae8153115c00684650106063a053c447000612343828bcf26521db40a3831306362fd2041c003010600340098213014e490c92a80c6810703240014013812e020c5f68083012e2e7c054801308c6020c04b80f722262cc45698c3f16ae059c1f2811481ef02a422b84650106025c0a840a9822e000a041c01308ca115c006808308c62bcc5858b3515be29dc58d81910bce0f9437180b9162a21b4889885b1bfe2ca2041c0030026115c006846521f2084c300816b08c6109c22e8feb11d607245798279161606e458e8b1701062a7a009c097018e037c009846318aa2fb45698b5715562172009c0df018e119404b80030426118c9f2845d015206d40098bed1816065407b40df80d6031a064c44721f1031e529809793a6000a041cb0d079a2c5a030d04b0fb64152028ca1f002a2992021c1ad04f6020c92b4027a4621c14122879b12be2ed4157876d064609bc39d826d06b5004e0d58beb079a3022001c0430006009c5a180270006010c0288012804f000c02180270b2a1c140ad92ab0061009e03080270025018600187d1025a010c009824506ca09ec23f81ad0e12180459d85af002a15f431c900d181630fc53189f913fa115c2ee8c1b03b231ac0c081790412069c3248199212221ac436886123061bb4459815901be05241a0806118b21fcc3dd8b9711e610241dc84b70192031a030c9ff13f61efc4cd914f11f62dd489d875f188d000e22e8003002601841088c6a80c3115c0928003025a010c00982450016323c2d7809700c20e6c3c4816d14ce2d648818ad482db18e42ef814911fe241c864873502da210491a8b4882db2afc53f9239157104960098125000711740098027025a010c0098245000631ac1048457001a306c4fd8a6313fe31546058b570f6e066491c886b10da1bb4459816d0b0217d40bf825903aa09f43ce834103360efc922825d187e1fc42f4860d25b6311c03c871e82db1edc12285af0c72177c0a48341077e09743f88d3f0386068a096c12d253204b4009804302da0146853805082db2cc40968457143a004c0218b1502da009e0138c6a82db2c6c122870916762ca42d7855518d608245218ade825b11745298b3308ae2c6c0218013048a2c543db812d14ee17b41ee819318d6084456f81db01724b7c4368163116645f40ea412da01a294a092c21718d50146635845f0439004e0218125025a004c4e081ca80270494021812d16860494096824f0422085c2fc81ef08ae00dc0e4805114fe2d245a5843100250146092812d049e085c0f7845703ae46a40b681fb10d621b442d81a500a2) (q (ReplayFast.packedGroup 6 0x15bc23a846f01ce0f0c03b80850ac2047a073c11d00ea002405b811e81c724e473540298ad202fc0088463041615bc01b802908de01ba014c11d00520acc07340d9806a036416982e11ba503666e282d71c35021601f814d010a0a7c58f40c5890203140a683f101e503162408b8c817f080c0084075823a0a4405e812a80130ed4031800900ea2b12023c047027e2c2a023c0bd08762f82021d277008e4a640628ac680232a0431e929900222d4c6248b2b0212487c22e8043159a301404286da80230044021811d15fd02be14f8b28808718f494c856f243e45ec0a2845d18822d445948acb2562300a008c047253215bc25a801116b22d6c2f4804314fe02bc0a2845d15be15f45a4816903fd02be94c8b59008e2d6c4078b4c808718f490f8106802349dc94c80370ade011c0088ad515ae040c2a884c7023a038c55c845d017e02ba008c103096a15442638645023a06444d885eb07c20214808804311ee316c00888dd10b603649cc84d71e5a33a4792869b21fe209c24087b90f76483c1fa409b8136011e23280470ade18f423d8122808f18f48fe8105164a04842b792012532459c2fd8105000e00dc31e917b025a45cc8fe8ac7169a011c037846d25623002023c63d22ce17ec8fe91730ade48040829299000e048456380471699048694c863d23fa03ca082c63d23fa4a64079863d22e6459c2fd8105017a47f42ec856f240245ec32b929901de2ca4084857d096a11c458d812108ee2c52096c53d2202095a04dd2990135031e12792990ade00dc0018257006e48042b481870f5604b41bb80c6849f15bc898824f02ae149c4ec8774849f44c415f824f0a4d04b609687ab016e350c1488e9a84331b4c10c4291865a1e42144c2891a9235941768d5485130a2417282f31ba50a2670d82e91b8901ce02b807284fb063c0a9426b817a2872091c65917761972010c18f0bdd005e00b801102460084726412984d6417a08fc0111c9e04a47444017823e005a096c12d12c5097e13e828904be39aa144c2e905da39ba13ece911cea0b94751426b85e63f6212fc2f31d15010612f804105d615ea12fc0411f3a0bc47ba423f84d603fa007d0fb10420d241a5800f0ce20b020f7c195084900863538020837b073422b8260835f1b340f7412d86ca0a240964183800611a40e241779b86067c0e8409d8282485a041d35f115a129203fc07f0d76000c0ab809d0e0a1db43ba854d0f12002c00e8a7b10961e640708037007a2a9c0de8cc3186501fe04e8705010601fc38281570eea15ac0bb407f856a002c070818300fe4a249af41778e0a027400d8d67055e0ad40ab8bcf0eda0c6c0d7409d81061e2401b8003253a02740cd912902ee0b1c553418b9a3e34c41b48d2c813b020c300809d001600740f5808302ae002c00181c5051a08fc92f801d0c020274019825f0b16062a041c003006e087c1108705029e0c94041425d81c20f7c1f28ac6841b4d249ad9106824f0a4474741238252048c723411f824e047a00bceb50262005a102c0e1006e088403f411b8ec6046a0e5c5b303960a6c7e941f38a2a457a0f8cfaf1371072e15085b2831b102c1e44163817a11fc12d414f8e0a229a09dc1770065045e23e840d0655038601b80e100162fb2070c00b040a2f8407c8471041a053c0e58637002a002c01b80e102b22abc00e8427022e25a40b1818c81c3002c58581f100162924106814f03ae18dc001842701c204ec0f941f188ba07c2106c00b01662c2a07cc0f9038906d63ad81b4840b02f40e5c00b1615053e0058b46829b043c538414b888202f421f411f8d4e3ad408f8ef281db1c8c107409f8d620974171406f85320b2a027c5730226013c0ab80f502961584027853d226201bc04f9100814706e4198406f809e03d429e81130ae6052c250827c809f044c2b9822f01da0834051814d029e01bc02740ed8d1e11ec16c404f8ae6044c027822f01da081412482db160501be03781ca81db15cc0a680ed05f5013e02a804f02950bee05189c885b71adc109815685b300f4168ca6d059f02cc61942cb85962c92166c43318350b2e2158b1a858f00dc01e800b084e29b46198be1016605bc5a692d9216615fa162c2cf112902ee16780ba857f0b3c99642bd859e1a2a15dc2cf07dd0ae619a8352803f0b3c00f408381060d4a013c2cf004d0ade9de835282cb05941a941eb83d60d4a075c0eb06a5027e04f83528007000c1a942b3859e15920e0c1c106a506ee16781ba85530b3c73b4297859e25f2016c2cf00590a161678284852b0b3c91341e1859e0782149c2cf10350a3e5418352851b3c5c1a94281931e0d4a13ec40506a5034616780d084df0b3c40b426d859e50fa0d7c1af06a509ae1678d9a80f301e41a94269859e4582131c2cf23ed0976167928a84b30b3c83442579f960d4a129c2cf0d0909461678992849f0b3c990424b859e326a124c2cf21cd091e1678726848b0c241a9423f848e0d4a11ec30506a508ee17d835284570b1c1a94217858a0d4a109c2cf04ad083e16782cc839b0b3c0e641ff8c8e1eec0c991551cb503d607a8352806300c41a941fd83721fa20fdc03503f60b4c1688d5483f7371416c8d4883633b141768eca814f06c405382eb05a639120d8c1b105d60b7c0fd41b1922e0b4c77081b11d7107ee81381b11e99) (ReplayFast.packedGroup 6 0x1d61c6855526fd00a60148a5a80db04f403682eb05e23522031c7230e321e5201ac2f903a900a60038029017a204450c402994b2200401a8029000e4b3a01ac00f142100a6003802901c2003c0018a1d000a032417a8a6308aa02340598a4f0f46087491880c707b228da014c029006a00a401b8a270422123201aca1d144e02cc53140298006064401490bd143a10ec0b38a2314c500a600781f7000e0872007c003001e324c2fa80291676018c22e80c9143a003452782ad006a28dc15d83cd0472122c7bc40638052003c1208003167601d42fa8c931432291c156826105f2018c07881d480c7003c649800300522cec5238a19055a09842fa8a4b006a28dc15d83cd0472354c206840f052642ba01ac2f9048201d491880338f3e0752014c00f19262004967400f801e4034531400f802a2872004c00701d100060a480010016098c11e8062800316040a486bd0b0a000400487030f4d0026000858102921af42c285c70b761fac3d340018c4a185c0008009001e00a426582b680530004004814909c61dd2007c1490492028406c86250c2e034c9dd4009800205242e285c70b7614442798157049200cc1528081063e1b72000c001001e16040a4822f0b0a161c2dd9359001204741b091d50052147c07e81110126000c1e1813100f202b401a86d30dea031406040938292092401986f9010100a62c3800f000200240a4805d0b92024c014823b04920af418e8ad88053171c5d48028815b370447e8118805303642c3800f0b0a000400483610de2000c11786250b0a03ac0038f9f01d100260a483510e0e44c2000c00f0b0205242e493a3072e00a49ac90b701de000c1e1813f0b0205241e180030b924d6485b822f0b0a0004056851f00f232d437a8008815b05241e184e1015904fe6e088fd15222ae41e98ac6815b171c5d486170c4a0ae40018009015904c611d80ff012503be0a480290e0e0922019c03501b2147c0a64029801e4e8c1cb81490b8e17242dd87e90052092492280331b8237d417681af0a3e3812056cd2f000e0892050c5c50b7615b470140338b0204fc077803301e600542b48c548067160475b8033002a02840b4856915a5028668e87d91a2500ce60083dd158d00a62e385bb0fd2003c9d18003078603cc019802902e500ce00181490b8e16ec3f485870b0a003c1b193a3072e03cc1fd83651bea052c46889471b82000465a851f066e0552007c033045e189430b80a1001e0adc2e385c90792161c13981ea8143189c01980030c5237d46ef8063047606b401a8425017a05d2031c6250c2e0ada007c0330c4a185c15b85810292189c0198003001e017431485870a2608ec07a8035084a018c2408a59164a304421883fd1456379c1118131030a05c463e40638066000c2e38e231bc60db40648ba90786018a019c00f0292017411785870b76092405680d902be02841768033197502b60a482630446092402e85810b0e17142dd851f0a22053401a80810df213cc0568184835f37d41758cb481430524124805d045e161c2dd80d902be00cc662400f82920284007824904f6098c1b284c71bb637046de8dd30ef2147c0a6803501021b0437c8dcf0fb21a643748b610f1d003e31486270006376c6e08dc51b7a374c1bf80ff006a10941fe8bdd1822052c1e188cb17020f4c00740a19b8206bc0a482490e56017411785870b7603640af8caf0067144c06780330e0e02820d7c72b035e000c31381490c5237146de81df012608ec01a842502e9077e6ed85c70b761fa46e787d9186906be2418dc4835b18a4313823b006a10941fe8b1a82eb0ff460840c1996a37046be8c811c120304143841e80c7018c0798173971a0f6c600415f82be05cc6e2415f85d60bdc6e94111801604420a6c14d19760b4c657414d85be0b546e241498ad618942e286170b76148c29284ed09d6094c122413d827a01b20a2c581000609b42328728827f2ccc58a83dd14ed04f665782e51949025608f809502be0bfc064412b800a10ec9b640e381c60b94095412d844e0dbc064412b829239aa091c17f23c904861518926823f086c1bb80c8823b0e5c6cf40bb841e19e434480ba81cb1adc02c821280c3018407282eb05be077c3ed902680c3018441182d5266e40f2072c0e51dda0b4c77040e581ca1f6c1698ef481cb1f6c77340c9800e03240708b0b08ae0392082c0e10919040e2bb90e880431a4401040e7808607f2046c3650119031e7638002817f10ec09f40a9832602a204dc2850005021611981ae80ef095400e4075846a0072021c13d003900a605e847f01e60fb45794011a5b612ea003c0112532001c53380070136010c00892990ade287452c814508c6289c0148bc1149e115452840078136010c0d6863d253215bc8fe812100ea2c940148c8f000e2f0437e8c10805306b41ee92f5005101d631e91fd013645cc5a640438086004431e89d3243e2842014d201000d004696680290022055c2b78174802300a40ab8569017e0044231820b023a15bc01b879500ee02141e180b700ea2a64745408580ee00a40ab80bf0022082c2b78037018e02140738a9916be3a2a073c0370ade00a40ab80110416031c2b08794810b09ec3ca90531e5a420c81d8a990e220a94155901d0706420203bc02902ae00dc3ca80110ad202fc94c84630416)))) (q (q (ReplayFast.packedGroup 6 0x2ca43aa854f1655026e59a87bb0fe643244b5923910062b7c3a3865104021dcc3b680ef03e502463fa82c2811b002c085407f80161e52028c251047500ae238820e803f002c09840138016088400981c90251004e005822f0466004a00bc00b0181003e03f84570016023403f824b005608a4003806d105a007c06a80510a2a11949a2800b02b2123400781c3002d014638e846500a10236005807f049600ac114806d105a167404681450efa09b2046c00b049600ac114807f011a141c2ce806d105a1072046c59d0b3e026c292407f8016092c01582290e3a014e0058007000a02fc064806f01be11c416c80e9006e063c3cd875703cd00de0058221008100ae01b824b0056001c14a800b0466214c0028231012203dc246814127fa038c14589b4806f00dc39c800b04961f3c359807f011a056c3be877b0172014c3ce818f10a6001c20b815d248e056407480f310161f6c3b18fcc81731484068405380160324359807f02b61df412587cf011a014c0038417000a4f740ac80be811b002c2c281fb04661c740ad407f8016092c01b87cf03f6001c28c80050432024403f8deb0cfa05fc2cd8853011a1bc436786f3041a038c1458438811b08643b982af05061d4c5be407f8a321bbc3b987530496086400386870d021acc3c4807f0f46024c157828302762a4457984630b5e02344208b5680ff1bbc35986870d0206e434193a70b361faa01bc6b30e3a143c290800b04660b142388007019e092c14a807f03aa02e405d818f019200dc06940bb88e2115c07440b9800e1e643ce80c9001604aa03fc2330d061d5c0f387a71bd616040b0841c80d33ce40348f9a801b000c00682cc807f28ac01f807e81432c24109406b80160884035409d8016047a04ac00b1e86002c3ca800b014102166198a590aaa309a021c01502a500e6005806a805f002c002401580160054382825100861bbc37d8125007217cc44082410f8606e4017827f02d60a4c005806303cd00e600580150e0a094408f80950072002c382801504a21e5437786fb019e07841448125023e014c04e80bb03da10841ac8085133e1dc204ec00b012a047c01789bb031100e601c92468113016c83740158df61c14019821304d2005402c82228067002c7a140158df6010c3778705042609a402c8019002a0d64019401980160b8a00ac00b0d621c14109801905c603b412c826901761f2c124809728ae11749018aa68017022400581bd000629ec00a4089837a0442041c1cb0231013e5638b9b15ad00de07e82948053087c02782248047212c0dc930f02b5006e5d88c00802b00dc0b18015059e096a00ac03714da02f401b801501c2109c0e681570106008c04e804d003626e40eb8029042a2dcc04493271865027600a810e810700dc01e8083006e0b42041c13d2461008e00380830272001407c846d0045020e00a80c080ff0a745924079831e0d540f64051841e36241238eae806b17bc0ad4023806e09744dc401b807a01e45634015802a002c00d94450c0201fc01a81a102ee471c35687c30efe007407c8183031a104c20881cd0da605640ad81c905ba09d4149401b806a01fc005801526be006c6bb93ed0822008c0ac81cd02ae4d7c0cd88ad0c02020c04e81d0804700d4005801526be066c00d8023115a1804099803500fe002c00a935f003635dc9f684110efe00740288003270a09bc3e081c905b9014601a800b002a014401b82210105014601a800b002a02e49f68459033a180403f865127464d7c456801b00a200dc26883e301f6477406593c90d7216a2065c19d00a201fc01a86510016005405c93a326be006c01b8601115a4fb422c84d107c607340ab877f003a043205cc46b01f1014600a8035001604bc1038082809b00f45a64015802a05640e2801502b2073400a804d001601fc898853c809b00540ab80f50519005605c801480670b240ad401581f211a401a807f006e180400a84d11b8604fc7f5800b039a055c33a9217006609e402681f50336074c2378220809b055c01a807f1b8619d490b8469001600743cc879f022a11bc42580cb022d00ce00e88350f3200ca00ac0f9001600740268149002a15ac0f4401580fe000c0058035033e03841ba813f0c023fac00e8037071606ec07881c90f32003c1978af3002a2e7a007c00f00a10526005803500fe067c026846f04090136005803500fe067c09f80e1006e06fc0e1804d08ae4fcc0c583e303e104fe005801d036900d60058153236e1ef400e86fb006a03e2099c13303a101fe07c923108ae0734237807e827b073403f413b93721dd44ed8282826304c409d82eb05be3e2209dd4711f3904c6a378ec4825304a47da8fa505d63b2a094c12905ee06c2094cf9d05de3b2208ec62f0c4618a430e842104d9046674c8ccf1cd904460018037022203a208ac17d0275044623880f881e303c41ba40fd82b2061a03cc107164a001c61980790cdd03c60788d7f0fee2514177836b1a2903c617382e91e020da408a40ef8e361ffa051c7a3003a1e643cf80a30986056a075c22f04661e5206cc1f902520bb4172900081a702fc002407b99fa01ec3689404818f1ac45d6402f812a00bc06440c58c5612fc0b640c1800e0012056c7f901d102860678295023d024e30081dc8103006410940798aaa154c5b98cf91859) (q (ReplayFast.packedGroup 6 0x2642b584ee8133005c0618703000e02ea035c0170186037c03f8033019e012405784d3099e03040698099133e078c003857300d50266356801701861fec0f086ef0f4d021605784d3018100e60a0803880f702a417680a905ca3ffa000c00101a100de4b391e5008200e200dc26b006d000e001801a80eb000c042406b800601aa014c003005101ce001807480df000c16c406d80060a9a033c0030211018e0018afc80c3000c536405b80062a9a029c0031359013e001804e8093000c05240478006278a020c003044900de0018a58803f000c616400d800611f2005c231045e317c158804c8013000c08340018006001c000861d0c52188c31780130016147c28887390012001406b80b9023a09b40f28037008206040d3805b00a6036a004c00b0e72004c131824900121c1400f400980060034004400b800600340008007008e2e74019856b04c61af402e84b101d2000c0198b3b0052002a023c001000e144c023804900c21dc2021c00300850186001807f019a03b40f18042809300040308049009a011c03f801300da0c8430e862f00ae06cc03f80cd0c46018c076831b03ca06540c08c5f00f633f400a80a320dd01260008061008e01fc289800d000e019c0248771000e0c6c0a780f080db144c3b8404980060122033c0470071018600080cd00e5011e00182490a2600340038bcf01d100b62f993430139007e5d080e28027000c07b400d8002007c0098249005a00cc03f851310aa0032016c01f00260924000851f0e720034002401f81c2147c05f4013803e1d3439c8001008e1a24340800724e2000c23d802d0025011e00f86890d0219e40ea4043843e00e200fc001003e1cfc35e86b90d5e12bc0238095032a0264703401f803e00ae001800700dd00960cb8ac0803f0004317817910161d8400680250a3e007c02e8004804b00642898024803f0004317817910161d8420d914d001a001c28f811b001e007c03080ee804b1dd403f809f0e0e0094880400d81ae00aa000c04300ce0034001826300020294285400d80ce00340364067801a019c02185110136039c88080030e0e08bc39c8007007602b2073c26300861ad4288809b045e039c3ce93190391039e0018007045e039c379816b00df01bc01740e78006001c91880ad8ee6201c0744043800602b413180fb0ad64404003804301ce00ba07dc09b179e03e6003802f0006001c073c0bb00dd02b600680328137092400680ad00db026c019806d0a15030e001806e815b00341248067800600140038017015a019c037400d800e1474289851f001a03ec24480e70492030c03f825903c2019c3ab80f88187092428f86b90d5e030a073c00d0a3e144c00380e70cf21af4357804700fe1dbc033831b04c9039e07d851d0a3e1224006851301ce01fc42881e081cf147c07d851d001a144c003826301ce2e8407e40e78c42189c07380fd8eea038407e40e781c21c143b7872101ce1e8c0c792590daa3f0a07dc00d0a3e144c28e800701f608bc35e8249020204140b5816d0006188431387710e423624074870501cd041607d8101020a1d4c34086bd04c608bc0ee810b80060022082c0fb04921bcc289851f0ed5040607d8ba1049208bc006851f0a26001c3ba80fd8006068c07440fb8a3e015c01340f98dde1dba006c51f001a037c000c58100024402006c0030a3e143428e8631014a098c00640f385060132078c00301d103be00180f281d7000c5a640dd8006071a064c471019202f458d40c988e6000c60840b98c3a078c136404180060102056c003015a00cc39f87250466001c07582d90126010610f80408163000c16c8036815b000c019873f0466001c3fa876103ce11ec01b4067800602b2023c033058a01fa01fc4c304ee1b7200ec003003a001c075807f008e00fa026c00300cd007600180eb008e001c05880b9003203743ba854d003a29ec064803d14da2a9c0b78c330166176c4b0804c8173000c01f40b18006001c07580470e0a02e401fc675007d00760758047003a17cc05887050df61bbc05c9131045a08ac2d3879902b502c6075876d016220940a940eb808e055a057c003015d011e003804681ab000c4dc4047805e000c023401f800602fc23980d524c6087c00f403f807e00ba021c7a30085038e0a987eb0f82063a001c457000e000a005c00b0251038600580ea80db002c03640df80160a2206dc00b0259018e00580628083002c02040618016018206cc00b04bd035600581ee813f002c04f408f8016023a069c00b01b1025e005809681a3002c12b40cb80160592060c00b02a102fe00580de804f002c0134031801600c205cc00b050102a60058d368137002c416400d80160402002c00b0451000e00580050006003458d400388ca002c002800308664db404d8af3091a02a42a6800308662cc422e8b15085e2c2c05c820916762b7c5218b2e8173118c2b9821c8153002c0028003085e10cc585936d091a2cc422e8b15166a1eec3f9899703d22ca405488030e8e1dcc3b886fb0dde1ce40e481b9039e024c12085bf14ee2cbc3d8863504862caa054c00b000a000c219845d162a25c44b9885b1d0e02a491c8a7704122b7a04dc00b000a000c219842f16162cc44cb845d162a0414232936d24621c143d1879b01b62cbc04d891b166e15340f48773036e) (ReplayFast.packedGroup 5 0x1d5c11b4001800a03c400e8001004a003439187570016005a002c0f1003a0014070807f0046093438292310f3606a2011c07f003201540788033052d00160788005001e48c412489db01ca43f4047805a801f003c0114005800a03c2011c0f1003a1e6c11780230dde0722011c73901e200748ee879b104a1dcc11780270f4200bc049803b0046013c0f38519016e029a013c0f1003a1e6c3d082331096009438e818f0126079c377804f003600ac3b980d50a3215ac19780b1005202dc034402581e20074000876d001a0b24005400d845e03c400e802f006a009c38286ef01160144006879b018600c2006c035004e03c4382805101160074006826700b20174016400d806a009c078870500a21c0c04586ef045e0074109822b006206e400683970f0e220430d862b011214aa006c0f1006a009c382822f003a084c115809301164e5401b8035004e03c4382822f003a084c11586ef0116014401881b9042e003418b8024806f016c02780f10e0a035423a800303260f6418f87710a9a01848ad80dc806b031c07840338d760282016d0fd012e016a013c22f01e200740158027005a1db43ab827c805b08fc04080fe804f1a24013402b803a48c48ee879b0046009e38e81a8801708bc358800a802f08bc13e40158d56002e3778010800b01fc002800b0e7e005400b801d0056009c00e8005002a005c04981b9002201043778757007e4d1c016402b80fe00ac0ab402d809a47c403240278bf2077200ac2a9019500460c781b90069002e0138017000a01fc00580110d561d8c00a84710122004c0ad86d30f920cac30d81370cba00bc0618156802b002c08540118ee61d6c085400b804e005c002807f003a00440578cdd0e06228408185fd0eb6002c0c781fc8017002c0a0920b006500460138017000a01fc26380110d561c143b1804d002a00b41189431011a04dc029920b08e200ce01e8046805b01fc3b186ef0e0a1aac00e8049002e063c0d581b90126056c2f7858500f200cc13c802d1e8100ce19581130019005600e804b026a334ca1880930169004600284c7003a009c00b87730eae005402580110462076c0228070804f001403f81430ed2005200bc6890d021a340e4807e802b0ad40268083024216cc0938e7280230abc0794001806601fc00080d9019e00e40dd40018066004402b8001004d0046008809501f2004403e801700f600540558084802301ac01b879d0f4a01f400b807b0186037c07080490c7e048c021859b00de02bc02f81470ada00440ec406f899e15cc069404387f6259c02180c900dd00de03f8033019e0a5431f803680d701f400b807b00d6))) (q (ReplayFast.packedGroup 3 0x260c03b93c70ea61efc53d874d004205ec13e40038002004c0da400181e2000c0a980010006037400280f1003a1e843cd884b051d001602388111411000e078870501aa1c0c05786df0002055c38f8003003203d400d8061007a021c03980dd04e2007c2f188ee800700040ab871f01c203c438280d50e0602bc37786fb003a19d4115800d0126056c068804f00f2006c0018061007a037431b8073226d0006078801d005e001411980010e3a002c00a80c280170014000871d046603c400e827d00160014000823301e21a0c3ab81e70ee61464058400b800a000438e823301e20074006808b0d6e003c00881b91126) (q (ReplayFast.packedGroup 2 0x3e4c03a8553034a019a002c00108e20004005847b0006018c077802f00a60374061806d012200142f2800900ce06647c9854f015e070407a815709461d82005c477000100163ac931d238a159c3b886ab0189000e0008003000a29ec4c1802f018601dc00581530f361e843b0828e801702440bd400594f6) (ReplayFast.packedGroup 1 0x7000211c406e800300c60014059800108ee006c001802f01de018c02980dd0bca02f403680eb0332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39257 : (runProg 6 (evenMask 217) (s39257,get4 s39257 0) p39257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h87 h88 h92 h95 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,Z7475,(R u1 Z3 1)⟩,⟨(R u95 Z753 95),(R (R Z4721 u62 62) u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1475,(R (R Z5670 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u107 Z2278 107),(R Z6550 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z151,Z3498,Z7782,Z151⟩,⟨Z992,Z4939,Z992,Z992⟩,⟨Z1636,(R Z5990 u92 92),Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R Z6806 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z307,Z3708,Z307,Z307⟩,⟨Z1130,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1130,Z1130⟩,⟨(R u109 Z1930 109),Z6184,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R Z6997 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z505,Z3987,Z505,Z505⟩,⟨Z1321,(R (R Z5371 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6366,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7307 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3324,Z7535,(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z4768,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1509,Z5754,Z1509,Z1509⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z177,Z3550,Z177,Z177⟩,⟨Z1008,Z4965,Z1008,Z1008⟩,⟨(R u102 Z1768 102),Z6036,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2528 49),Z6851,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u87 Z1190 87),(R Z5151 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z1989 102),(R Z6240 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2719 113),(R (R Z7108 u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4216,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1352,Z5411,Z1352,Z1352⟩,⟨Z2202,(R Z6410 u92 92),Z2202,Z2202⟩,⟨Z2987,(R (R Z7337 u16 16) u88 88),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,Z7602,(R u1 Z41 1)⟩,⟨Z907,Z4806,Z907,Z907⟩,⟨(R Z1544 u62 62),(R (R Z5814 u62 62) u126 126),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2382,Z6702,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z200 1),Z3587,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1067,Z5012,Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z6076,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6917 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z390,Z3813,Z390,Z390⟩,⟨Z1254,Z5210,Z1254,Z1254⟩,⟨Z2032,Z6294,Z2032,Z2032⟩,⟨(R u120 Z2773 120),Z7191,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z596,(R (R Z4464 u62 62) u126 126),Z596,Z596⟩,⟨(R u95 Z1397 95),Z5489,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2229 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3033 107),Z7405,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R Z7678 u88 88),Z88⟩,⟨(R Z957 u23 23),(R (R Z4892 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u95 Z1605 95),Z5956,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u49 Z2490 49),(R Z6770 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3633,Z261,Z261⟩,⟨Z1104,(R Z5075 u78 78),Z1104,Z1104⟩,⟨Z1875,(R Z6130 u92 92),Z1875,Z1875⟩,⟨Z2648,(R Z6961 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1305,Z5321,Z1305,Z1305⟩,⟨(R u102 Z2079 102),Z6330,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u87 Z2833 87),Z7246,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4581 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,(R (R Z5615 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R Z6496 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3092,(R Z7434 u92 92),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u95 Z3255 95),(R (R Z7502 u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z809,(R (R Z4730 u62 62) u126 126),Z809,Z809⟩,⟨(R Z1492 u31 31),Z5699,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2300 45),(R Z6558 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z161,Z3505,Z7791,Z161⟩,⟨Z996,Z4943,Z996,Z996⟩,⟨(R (R Z1646 u16 16) u31 31),Z6002,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u113 Z2515 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3716,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1140,(R Z5124 u78 78),Z1140,Z1140⟩,⟨(R u102 Z1973 102),(R Z6194 u92 92),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2674,Z7005,Z2674,Z2674⟩⟩,⟨⟨Z509,(R (R Z4042 u62 62) u126 126),Z509,Z509⟩,⟨Z1325,Z5377,Z1325,Z1325⟩,⟨Z2155,Z6380,Z2155,Z2155⟩,⟨Z2946,(R (R Z7320 u16 16) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z7569 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4787,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1520,Z5769,Z1520,Z1520⟩,⟨(R u109 Z2324 109),Z6638,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3557,Z185,Z185⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨Z1772,Z6048,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u102 Z1993 102),(R (R Z6248 u16 16) u88 88),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2731,(R Z7128 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z4252,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1356 u92 92),Z5433,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2206,Z6422,Z2206,Z2206⟩,⟨(R Z2994 u126 126),(R (R Z7343 u16 16) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3405,(R Z7639 u88 88),(R u1 Z45 1)⟩,⟨Z922,(R (R Z4836 u62 62) u126 126),Z922,Z922⟩,⟨Z1550,(R (R Z5850 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6722,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3595,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1083 87),Z5024,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z6923 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3818,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1275,(R (R Z5256 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2047,(R Z6302 u88 88),Z2047,Z2047⟩,⟨(R (R Z2809 u23 23) u56 56),Z7200,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z609,Z4480,Z609,Z609⟩,⟨(R Z1410 u92 92),(R (R Z5497 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),(R Z6466 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),Z7414,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R Z7695 u92 92),(R u1 Z102 1)⟩,⟨(R Z962 u23 23),(R (R Z4903 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u95 (R u87 Z1609 87) 95),(R Z5966 u16 16),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u49 Z2494 49),Z6780,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3641,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1108,(R Z5079 u78 78),Z1108,Z1108⟩,⟨Z1883,Z6145,Z1883,Z1883⟩,⟨Z2652,Z6967,Z2652,Z2652⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨Z1309,Z5343,Z1309,Z1309⟩,⟨(R u102 Z2086 102),Z6338,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u120 Z2878 120),Z7258,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4588,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,(R (R Z5641 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u43 Z2250 43),Z6514,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3102 u92 92),(R Z7444 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3274 64),(R Z7512 u92 92),(R u1 Z14 1)⟩,⟨Z813,(R (R Z4749 u62 62) u126 126),Z813,Z813⟩,⟨Z1497,(R (R Z5715 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z6574,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z165,Z3521,Z165,Z165⟩,⟨Z1000,(R (R Z4950 u62 62) u126 126),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6008,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6825 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3733,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1144 u88 88),(R Z5133 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1981 102),Z6210,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2688 49),Z7032,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4114 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1338,Z5387,Z1338,Z1338⟩,⟨Z2176,Z6388,Z2176,Z2176⟩,⟨(R Z2969 u62 62),(R Z7325 u16 16),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R Z7574 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4793,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1525,Z5780,Z1525,Z1525⟩,⟨(R u109 Z2328 109),Z6674,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z189,Z3574,Z189,Z189⟩,⟨(R Z1038 u88 88),Z4992,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1781,(R Z6056 u88 88),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z6889 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3793,Z372,Z372⟩,⟨Z1215,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨Z2000,(R (R Z6256 u16 16) u92 92),Z2000,Z2000⟩,⟨(R (R Z2757 u38 38) u56 56),Z7141,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z579,Z4294,Z579,Z579⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z6430,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2998 u126 126),(R (R Z7358 u16 16) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z7653 u88 88),(R u65 Z65 65)⟩,⟨Z927,(R (R Z4857 u62 62) u126 126),Z927,Z927⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5860 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6739,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z5045 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1852,Z6110,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6935,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3830,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1281,(R (R Z5283 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2056,(R Z6310 u92 92),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7227 u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4508 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1417,(R (R Z5508 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u107 Z2238 107),(R Z6476 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R Z7423 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R Z7734 u92 92),(R u65 Z117 65)⟩,⟨Z971,(R Z4911 u78 78),Z971,Z971⟩,⟨(R u95 (R u87 Z1613 87) 95),Z5974,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u49 Z2499 49),Z6787,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z285,Z3660,Z285,Z285⟩,⟨Z1112,(R Z5085 u78 78),Z1112,Z1112⟩,⟨Z1887,Z6158,Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R Z6975 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,⟨Z1313,(R (R Z5350 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u102 Z2090 102),Z6350,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7263,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4666 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1433,(R (R Z5650 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2270 107),Z6526,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3119 45),(R Z7451 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨Z823,(R Z4763 u78 78),Z823,Z823⟩,⟨(R u95 Z1503 95),Z5744,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z173,Z3545,Z173,Z173⟩,⟨Z1004,Z4960,Z1004,Z1004⟩,⟨Z1746,Z6018,Z1746,Z1746⟩,⟨(R u49 Z2524 49),(R Z6843 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3756,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1186 87),(R Z5145 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1985 102),Z6220,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2708 113),(R Z7059 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1342,(R (R Z5401 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2196,(R Z6402 u88 88),Z2196,Z2196⟩,⟨Z2975,(R (R Z7332 u16 16) u88 88),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7598,(R u1 Z37 1)⟩,⟨Z894,Z4798,Z894,Z894⟩,⟨Z1533,Z5797,Z1533,Z1533⟩,⟨(R u45 Z2336 45),Z6690,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z193,Z3582,Z193,Z193⟩,⟨Z1062,(R (R Z5000 u62 62) u126 126),Z1062,Z1062⟩,⟨(R u107 Z1815 107),Z6065,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6904,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨(R (R Z1224 u23 23) u56 56),Z5201,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2012,(R Z6274 u16 16),Z2012,Z2012⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7176 u16 16) u88 88),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4312,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1383 u31 31),(R (R Z5471 u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2225 43),Z6438,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3016 43),Z7398,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R Z7657 u88 88),(R u65 Z69 65)⟩,⟨Z933,(R (R Z4866 u62 62) u126 126),Z933,Z933⟩,⟨(R u95 Z1601 95),(R (R Z5868 u62 62) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R Z2482 u128 128),(R Z6764 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1100,(R Z5057 u78 78),Z1100,Z1100⟩,⟨Z1862,Z6118,Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6942,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨Z1287,(R (R Z5310 u62 62) u126 126),Z1287,Z1287⟩,⟨(R (R Z2075 u38 38) u56 56),Z6322,(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u120 Z2821 120),(R Z7234 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4548 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1421,(R (R Z5596 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2242,(R Z6484 u88 88),Z2242,Z2242⟩,⟨Z3067,(R Z7428 u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R Z7738 u92 92),(R u65 Z130 65)⟩,⟨Z986,Z4924,Z986,Z986⟩,⟨(R u95 Z1617 95),(R Z5982 u88 88),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u113 Z2507 113),(R Z6796 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1126,(R Z5090 u78 78),Z1126,Z1126⟩,⟨(R Z1913 u38 38),Z6176,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2664,(R Z6980 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z495,Z3890,Z495,Z495⟩,⟨Z1317,Z5360,Z1317,Z1317⟩,⟨(R u120 Z2095 120),Z6358,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u49 Z2902 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4701 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1439,(R (R Z5661 u62 62) u126 126),Z1439,Z1439⟩,⟨(R u107 Z2274 107),(R Z6542 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3147 109),Z7457,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3237 u31 31),Z7479,(R u1 Z4 1)⟩,⟨(R u95 Z758 95),(R (R Z4722 u62 62) u126 126),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1483,(R (R Z5678 u62 62) u126 126),Z1483,Z1483⟩,⟨Z2294,(R Z6552 u92 92),Z2294,Z2294⟩⟩,⟨⟨Z158,Z3500,Z7783,Z158⟩,⟨Z993,Z4940,Z993,Z993⟩,⟨(R u64 Z1638 64),(R Z5992 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2512 113),(R Z6808 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3710,Z309,Z309⟩,⟨Z1131,(R Z5101 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R Z6186 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2671 120),Z7002,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3997,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,Z5372,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6368,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3325,Z7536,(R u65 Z25 65)⟩,⟨Z828,Z4769,Z828,Z828⟩,⟨Z1510,Z5756,Z1510,Z1510⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z178,Z3551,Z178,Z178⟩,⟨Z1009,Z4979,Z1009,Z1009⟩,⟨(R u102 Z1769 102),(R Z6040 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2529 49),Z6852,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z5152 u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u102 Z1990 102),(R Z6242 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2720 113),(R Z7109 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,(R (R Z5415 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2203,(R Z6412 u92 92),Z2203,Z2203⟩,⟨Z2988,(R (R Z7338 u16 16) u88 88),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,Z7603,(R u1 Z42 1)⟩,⟨Z908,Z4808,Z908,Z908⟩,⟨(R Z1545 u62 62),(R (R Z5816 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6713,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1070 87),Z5015,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1830 107),Z6084,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z6919 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z392,Z3814,Z392,Z392⟩,⟨Z1255,(R (R Z5220 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2043,Z6296,Z2043,Z2043⟩,⟨(R u120 (R u102 Z2776 102) 120),(R Z7192 u92 92),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨Z1400,(R (R Z5492 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u107 Z2230 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3035 107),Z7406,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z7683 u88 88),(R u1 Z89 1)⟩,⟨(R Z958 u23 23),(R (R Z4896 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u95 (R u87 Z1606 87) 95),Z5958,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u49 Z2491 49),(R Z6773 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z268,Z3635,Z268,Z268⟩,⟨Z1105,(R Z5076 u78 78),Z1105,Z1105⟩,⟨Z1876,(R Z6132 u92 92),Z1876,Z1876⟩,⟨(R Z2649 u56 56),Z6962,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1306,Z5324,Z1306,Z1306⟩,⟨(R u120 Z2081 120),Z6332,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2867 120),(R Z7248 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4582 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1426,(R (R Z5623 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u43 Z2247 43),Z6498,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3099 u128 128),Z7435,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),(R Z7503 u88 88),(R u1 Z9 1)⟩,⟨Z810,(R (R Z4732 u62 62) u126 126),Z810,Z810⟩,⟨(R u95 Z1493 95),(R (R Z5700 u62 62) u126 126),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2301 45),(R Z6560 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z162,Z3506,Z7792,Z162⟩,⟨Z997,Z4946,Z997,Z997⟩,⟨(R u95 Z1654 95),Z6005,(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u113 Z2516 113),(R Z6820 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3719,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1141,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1141,Z1141⟩,⟨(R u102 Z1975 102),(R Z6196 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2678,Z7006,Z2678,Z2678⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4044 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1326,Z5379,Z1326,Z1326⟩,⟨Z2172,Z6382,Z2172,Z2172⟩,⟨Z2956,(R Z7321 u16 16),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R Z7571 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5771,Z1521,Z1521⟩,⟨(R u109 Z2325 109),Z6640,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z186,Z3559,Z186,Z186⟩,⟨Z1031,Z4986,Z1031,Z1031⟩,⟨(R u102 Z1774 102),Z6050,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u102 Z1994 102),(R Z6250 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2734,Z7138,Z2734,Z2734⟩⟩,⟨⟨Z559,Z4276,Z559,Z559⟩,⟨(R Z1357 u92 92),Z5437,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2212 43),Z6424,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2995 u126 126),(R Z7344 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R (R Z7643 u88 88) u92 92),(R u65 Z62 65)⟩,⟨Z923,Z4844,Z923,Z923⟩,⟨Z1556,(R (R Z5852 u62 62) u126 126),Z1556,Z1556⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6725,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3598,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1084 87),(R (R Z5027 u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1841,Z6096,Z1841,Z1841⟩,⟨(R u49 Z2591 49),(R Z6928 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3820,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1276,(R (R Z5266 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2048,(R Z6304 u88 88),Z2048,Z2048⟩,⟨(R (R Z2810 u23 23) u56 56),Z7206,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z612 u92 92),Z4494,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1414,(R (R Z5501 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2235 107),(R Z6468 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3044 107),Z7417,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z7698,(R u1 Z104 1)⟩,⟨(R u87 Z967 87),(R Z4905 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u95 Z1610 95),(R Z5968 u16 16),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u49 Z2495 49),(R Z6781 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z276,Z3653,Z276,Z276⟩,⟨Z1109,(R Z5081 u78 78),Z1109,Z1109⟩,⟨Z1884,Z6152,Z1884,Z1884⟩,⟨(R Z2653 u56 56),Z6969,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1310,Z5346,Z1310,Z1310⟩,⟨(R u120 (R u102 Z2087 102) 120),Z6340,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7260,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4614 u62 62) u126 126),Z688,Z688⟩,⟨Z1430,Z5644,Z1430,Z1430⟩,⟨(R u43 Z2251 43),Z6516,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7447 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3283 64),Z7513,(R u1 Z16 1)⟩,⟨Z820,(R Z4752 u78 78),Z820,Z820⟩,⟨Z1499,(R (R Z5723 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u45 Z2312 45),Z6578,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z166,Z3522,Z166,Z166⟩,⟨Z1001,Z4951,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3735,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1145 u88 88),(R Z5135 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1982 102),Z6214,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2693 49),(R Z7055 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4115 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1339,(R (R Z5388 u62 62) u126 126),Z1339,Z1339⟩,⟨Z2177,Z6390,Z2177,Z2177⟩,⟨Z2970,(R Z7327 u16 16),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7576 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4794,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1527,(R (R Z5781 u62 62) u126 126),Z1527,Z1527⟩,⟨Z2329,Z6676,Z2329,Z2329⟩⟩,⟨⟨Z190,Z3575,Z190,Z190⟩,⟨(R (R Z1040 u88 88) u92 92),Z4996,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1784,Z6060,Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z6892,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3794,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z2002,(R Z6257 u16 16),Z2002,Z2002⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z7142,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4296,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,Z5451,Z1362,Z1362⟩,⟨(R u43 Z2218 43),Z6432,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,(R Z7364 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R Z7654 u88 88),(R u65 Z66 65)⟩,⟨Z930,Z4859,Z930,Z930⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5862 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨Z2435,Z6742,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z231 65),Z3613,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1097,(R (R Z5049 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1853,Z6112,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6936 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3842,Z406,Z406⟩,⟨Z1283,(R (R Z5296 u62 62) u126 126),Z1283,Z1283⟩,⟨Z2058,(R Z6312 u92 92),Z2058,Z2058⟩,⟨(R u120 Z2818 120),(R (R Z7228 u88 88) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z616 u92 92),Z4512,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1418,Z5588,Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z6478 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3063 64),(R (R Z7424 u88 88) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R Z7735 u92 92),(R u65 Z118 65)⟩,⟨(R u87 Z979 87),(R Z4912 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u95 Z1614 95),Z5976,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u49 Z2502 49),Z6788,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3670,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1113,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨Z1888,Z6160,Z1888,Z1888⟩,⟨(R u120 Z2661 120),(R Z6976 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨Z1314,Z5352,Z1314,Z1314⟩,⟨(R u120 (R u102 Z2091 102) 120),Z6352,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7294 u16 16),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4668 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1434,(R (R Z5652 u62 62) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2271 107),(R Z6533 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3121 45),Z7454,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z7532,(R u65 Z21 65)⟩,⟨(R Z824 u78 78),(R Z4765 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1504 95),(R (R Z5745 u62 62) u126 126),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z174,Z3546,Z174,Z174⟩,⟨Z1005,Z4961,Z1005,Z1005⟩,⟨(R Z1754 u38 38),Z6020,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6846 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3758,Z348,Z348⟩,⟨(R u87 Z1187 87),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z1986 102),Z6222,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2712 113),Z7073,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4189,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1343,Z5405,Z1343,Z1343⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨Z2976,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7599,(R u1 Z38 1)⟩,⟨Z904,Z4800,Z904,Z904⟩,⟨Z1536,(R (R Z5800 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3583,Z194,Z194⟩,⟨(R Z1063 u23 23),Z5003,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1818 107),Z6066,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z6905 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z384,Z3800,Z384,Z384⟩,⟨(R (R Z1225 u23 23) u56 56),Z5202,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2018,(R Z6280 u16 16),Z2018,Z2018⟩,⟨(R u120 Z2764 120),(R Z7177 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4362 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z6442,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),(R Z7399 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R Z7658 u88 88),(R u65 Z70 65)⟩,⟨Z934,Z4867,Z934,Z934⟩,⟨(R u95 Z1602 95),(R (R Z5872 u62 62) u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R Z2484 u128 128),(R Z6766 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z1101,(R Z5061 u78 78),Z1101,Z1101⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6944,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,(R (R Z5312 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u102 Z2076 102),Z6324,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7238 u92 92),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4568,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,Z5597,Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z6486 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3070 64),(R Z7429 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z139,Z3493,(R Z7739 u92 92),Z139⟩,⟨Z989,Z4925,Z989,Z989⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z5984 u88 88),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u113 Z2508 113),Z6797,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3688,Z300,Z300⟩,⟨Z1127,(R Z5091 u78 78),Z1127,Z1127⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6178,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u120 Z2665 120),Z6983,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z499,Z3984,Z499,Z499⟩,⟨Z1318,(R (R Z5361 u62 62) u126 126),Z1318,Z1318⟩,⟨Z2102,Z6360,Z2102,Z2102⟩,⟨(R u113 Z2921 113),(R Z7298 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4702 u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1466,Z5662,Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z6544 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),Z7458,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u95 Z3250 95),(R Z7489 u88 88),(R u1 Z5 1)⟩,⟨Z772,(R (R Z4723 u62 62) u126 126),Z772,Z772⟩,⟨(R Z1489 u31 31),(R (R Z5691 u62 62) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2298 45),(R Z6554 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z159,Z3501,Z7787,Z159⟩,⟨Z994,Z4941,Z994,Z994⟩,⟨(R u64 Z1640 64),Z5994,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2513 113),Z6809,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨Z1138,(R Z5115 u78 78),Z1138,Z1138⟩,⟨(R u109 Z1936 109),(R Z6188 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2672 120),Z7003,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4004,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,Z5373,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6374,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,Z7537,(R u65 Z26 65)⟩,⟨(R Z829 u78 78),Z4779,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1517,Z5758,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z6630,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z179,Z3553,Z179,Z179⟩,⟨Z1018,Z4981,Z1018,Z1018⟩,⟨(R u102 Z1770 102),Z6042,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2530 49),Z6853,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R u102 Z1991 102),(R Z6244 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2725 113),(R Z7112 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4246 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1354 u92 92),(R (R Z5417 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,Z6414,Z2204,Z2204⟩,⟨Z2992,(R (R Z7339 u16 16) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,(R (R Z7633 u88 88) u92 92),(R u1 Z43 1)⟩,⟨Z920,(R (R Z4811 u62 62) u126 126),Z920,Z920⟩,⟨Z1546,(R (R Z5841 u62 62) u126 126),Z1546,Z1546⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6718,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1071 87),Z5018,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z394,Z3816,Z394,Z394⟩,⟨Z1260,Z5235,Z1260,Z1260⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨(R u102 Z2779 102),Z7193,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z604,Z4472,Z604,Z604⟩,⟨(R u95 Z1403 95),Z5494,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2232 107),(R Z6458 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),(R Z7411 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R Z7688 u92 92),(R u1 Z91 1)⟩,⟨(R Z959 u23 23),Z4897,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u95 (R u87 Z1607 87) 95),Z5960,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u49 Z2492 49),(R Z6774 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3637,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1106,(R Z5077 u78 78),Z1106,Z1106⟩,⟨Z1879,Z6134,Z1879,Z1879⟩,⟨(R Z2650 u56 56),Z6964,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,⟨Z1307,(R (R Z5325 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u120 Z2083 120),Z6334,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),(R Z7253 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4583 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1427,(R (R Z5636 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2248 43),Z6506,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7440,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3270 64),(R Z7506 u88 88),(R u1 Z11 1)⟩,⟨Z811,Z4736,Z811,Z811⟩,⟨(R u95 Z1494 95),(R (R Z5705 u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2306 45),(R Z6562 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z163,Z3517,Z163,Z163⟩,⟨Z998,Z4947,Z998,Z998⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6006,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6823 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3721,Z328,Z328⟩,⟨(R Z1142 u88 88),(R Z5126 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1976 102),Z6198,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2681,Z7007,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u78 78),Z4074,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R (R Z5380 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2174,Z6384,Z2174,Z2174⟩,⟨Z2962,(R (R Z7322 u16 16) u92 92),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R Z7572 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1522,(R (R Z5772 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u109 Z2326 109),Z6654,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3569,Z187,Z187⟩,⟨(R (R Z1036 u88 88) u92 92),Z4988,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z1775 102),Z6052,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨Z1212,(R Z5180 u78 78),Z1212,Z1212⟩,⟨(R u102 Z1995 102),(R Z6252 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z7139,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z565,Z4278,Z565,Z565⟩,⟨Z1358,(R (R Z5441 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u43 Z2213 43),Z6426,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2996,(R (R Z7353 u16 16) u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R (R Z7646 u88 88) u92 92),(R u65 Z63 65)⟩,⟨Z924,Z4846,Z924,Z924⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5855 u62 62) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3601,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R (R Z5040 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1849,Z6102,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6933,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3823,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1278,(R (R Z5275 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2049,Z6306,Z2049,Z2049⟩,⟨(R u120 Z2815 120),(R Z7215 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z613,Z4496,Z613,Z613⟩,⟨Z1415,Z5502,Z1415,Z1415⟩,⟨(R u107 Z2236 107),(R Z6472 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),Z7418,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7701,(R u65 Z115 65)⟩,⟨(R u87 Z968 87),(R Z4906 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u95 Z1611 95),Z5970,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2496 49),(R Z6783 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3654,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1110,(R Z5082 u78 78),Z1110,Z1110⟩,⟨Z1885,Z6154,Z1885,Z1885⟩,⟨(R Z2654 u56 56),(R (R Z6972 u88 88) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,⟨Z1311,Z5347,Z1311,Z1311⟩,⟨(R u102 Z2088 102),Z6342,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7261,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4616 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1431,(R (R Z5645 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u43 Z2252 43),Z6518,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7448 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7522 u92 92),(R u1 Z18 1)⟩,⟨Z821,(R Z4753 u78 78),Z821,Z821⟩,⟨Z1500,(R (R Z5736 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z167,Z3524,Z167,Z167⟩,⟨Z1002,Z4953,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6839 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z335,Z3737,Z335,Z335⟩,⟨(R Z1147 u88 88),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1983 102),Z6216,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2694 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4116 u62 62) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1340,Z5397,Z1340,Z1340⟩,⟨Z2178,Z6394,Z2178,Z2178⟩,⟨(R Z2971 u62 62),(R Z7328 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7579,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4796,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1530,(R (R Z5786 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3578,Z191,Z191⟩,⟨(R (R Z1041 u88 88) u92 92),Z4997,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),(R Z6062 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6895,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨(R Z1222 u23 23),(R (R (R Z5192 u62 62) u78 78) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2006,(R Z6260 u16 16),Z2006,Z2006⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7173 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4306 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1364,(R (R Z5452 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u43 Z2219 43),Z6434,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3005 43),(R Z7366 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R Z7655 u88 88),(R u65 Z67 65)⟩,⟨Z931,Z4863,Z931,Z931⟩,⟨(R u95 Z1599 95),(R (R Z5866 u62 62) u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R Z2457 u16 16),Z6755,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,(R (R Z5054 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1856,Z6114,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6937,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1284,(R (R Z5301 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2067,Z6314,Z2067,Z2067⟩,⟨(R u120 Z2819 120),(R Z7229 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z617 u92 92),Z4516,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1419,Z5593,Z1419,Z1419⟩,⟨(R u107 Z2240 107),(R Z6480 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3064 64),(R Z7425 u88 88),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z7736 u92 92),(R u65 Z126 65)⟩,⟨(R u87 Z980 87),(R Z4915 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u95 (R u87 Z1615 87) 95),Z5978,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u49 Z2505 49),Z6789,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3680,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R Z5087 u78 78),Z1114,Z1114⟩,⟨Z1889,(R Z6172 u16 16),Z1889,Z1889⟩,⟨Z2662,(R Z6977 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨Z1315,Z5353,Z1315,Z1315⟩,⟨(R u120 Z2092 120),(R Z6354 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7295 u16 16) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4686 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1435,Z5658,Z1435,Z1435⟩,⟨(R u107 Z2272 107),(R Z6534 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),Z7455,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z7533,(R u65 Z22 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1506 95),(R (R Z5750 u62 62) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3547,Z175,Z175⟩,⟨Z1006,Z4963,Z1006,Z1006⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6849,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z5147 u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u102 Z1987 102),Z6226,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2714 113),Z7086,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1350,(R (R Z5406 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2200,Z6406,Z2200,Z2200⟩,⟨Z2982,(R (R Z7334 u16 16) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,Z7600,(R u1 Z39 1)⟩,⟨Z905,Z4801,Z905,Z905⟩,⟨Z1540,(R (R Z5805 u62 62) u126 126),Z1540,Z1540⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6694,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1064 u23 23),Z5009,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1819 107),Z6067,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6908,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨(R (R Z1226 u23 23) u56 56),Z5203,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2020,(R Z6284 u16 16),Z2020,Z2020⟩,⟨(R u102 Z2770 102),(R (R Z7178 u16 16) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z592,(R (R Z4364 u62 62) u126 126),Z592,Z592⟩,⟨(R Z1385 u31 31),Z5476,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2227 107),(R Z6450 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3028 107),(R Z7401 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R Z7669 u88 88),(R u65 Z71 65)⟩,⟨Z936,(R (R Z4874 u62 62) u126 126),Z936,Z936⟩,⟨(R u95 (R u87 Z1603 87) 95),Z5903,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R Z2485 u128 128),(R (R Z6767 u16 16) u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1102,(R Z5070 u78 78),Z1102,Z1102⟩,⟨Z1870,(R Z6124 u88 88),Z1870,Z1870⟩,⟨Z2626,Z6950,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5316,Z1302,Z1302⟩,⟨(R u102 Z2077 102),Z6326,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7239,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u45 Z637 45),Z4572,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1423,(R (R Z5606 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6488 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3076,(R Z7430 u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7778,Z141⟩,⟨Z990,Z4934,Z990,Z990⟩,⟨(R u95 Z1621 95),Z5986,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z302,Z3690,Z302,Z302⟩,⟨Z1128,(R Z5096 u78 78),Z1128,Z1128⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6180,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2666 120),Z6988,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z500,Z3985,Z500,Z500⟩,⟨Z1319,Z5366,Z1319,Z1319⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6362 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7302 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4703 u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1471,Z5665,Z1471,Z1471⟩,⟨(R u107 Z2276 107),(R Z6546 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3151 109),Z7459,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u95 Z3252 95),Z7492,(R u1 Z6 1)⟩,⟨Z808,(R (R Z4724 u62 62) u126 126),Z808,Z808⟩,⟨(R Z1490 u31 31),(R (R Z5696 u62 62) u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2299 45),(R Z6556 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z160,Z3503,Z7788,Z160⟩,⟨Z995,Z4942,Z995,Z995⟩,⟨(R u64 Z1643 64),Z5996,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z318,Z3715,Z318,Z318⟩,⟨Z1139,(R Z5117 u78 78),Z1139,Z1139⟩,⟨(R u102 Z1972 102),Z6190,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u120 Z2673 120),Z7004,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4012,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,Z5375,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6376,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7311 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z7568 u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4782 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R (R Z5759 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z6634,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z184,Z3555,Z184,Z184⟩,⟨Z1019,Z4982,Z1019,Z1019⟩,⟨Z1771,Z6044,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨(R u87 Z1193 87),(R Z5162 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u102 Z1992 102),(R (R Z6245 u16 16) u88 88),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2726 113),Z7119,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4248 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1355 u92 92),Z5432,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,Z6416,Z2205,Z2205⟩,⟨(R Z2993 u126 126),(R (R Z7341 u16 16) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R Z7634 u88 88),(R u1 Z44 1)⟩,⟨Z921,Z4833,Z921,Z921⟩,⟨Z1547,(R (R Z5845 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3593,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1072 87),(R (R Z5019 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z397,Z3817,Z397,Z397⟩,⟨Z1266,(R (R Z5245 u62 62) u126 126),Z1266,Z1266⟩,⟨Z2046,Z6300,Z2046,Z2046⟩,⟨Z2787,Z7198,Z2787,Z2787⟩⟩,⟨⟨Z606,Z4476,Z606,Z606⟩,⟨(R u95 Z1404 95),Z5496,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2233 107),(R Z6460 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),(R Z7413 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R Z7693 u92 92),(R u1 Z100 1)⟩,⟨Z960,(R (R Z4901 u62 62) u126 126),Z960,Z960⟩,⟨(R u95 Z1608 95),Z5962,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u49 Z2493 49),Z6779,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3639,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1107,(R Z5078 u78 78),Z1107,Z1107⟩,⟨Z1882,Z6136,Z1882,Z1882⟩,⟨(R Z2651 u56 56),Z6966,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1308,Z5342,Z1308,Z1308⟩,⟨(R u120 Z2085 120),Z6336,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2872 120),(R Z7255 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4584 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1428,Z5640,Z1428,Z1428⟩,⟨(R u43 Z2249 43),Z6510,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7442,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3271 64),(R Z7507 u88 88),(R u1 Z12 1)⟩,⟨Z812,Z4741,Z812,Z812⟩,⟨(R u95 Z1496 95),(R (R Z5707 u62 62) u126 126),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2308 45),(R Z6564 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z164,Z3519,Z164,Z164⟩,⟨Z999,Z4949,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6007,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6824 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3724,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1143 u88 88),(R Z5132 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1979 102),Z6206,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2682 49),Z7018,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨Z1330,Z5381,Z1330,Z1330⟩,⟨Z2175,Z6386,Z2175,Z2175⟩,⟨(R Z2968 u62 62),(R Z7323 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7573 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4792,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1524,(R (R Z5777 u62 62) u126 126),Z1524,Z1524⟩,⟨(R u109 Z2327 109),Z6666,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z188,Z3572,Z188,Z188⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4989 u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1776 102),(R Z6054 u88 88),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3774,Z369,Z369⟩,⟨Z1213,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1213,Z1213⟩,⟨Z1997,(R (R Z6254 u16 16) u92 92),Z1997,Z1997⟩,⟨(R (R Z2756 u56 56) u62 62),Z7140,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z573,Z4280,Z573,Z573⟩,⟨(R Z1359 u92 92),Z5443,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2214 43),Z6428,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2997 u126 126),(R (R Z7357 u16 16) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R (R Z7647 u88 88) u92 92),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4847 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1569 u78 78) u126 126),Z5856,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6738 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5044,Z1095,Z1095⟩,⟨Z1850,(R Z6108 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z6934 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3825,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1279,Z5280,Z1279,Z1279⟩,⟨Z2054,Z6308,Z2054,Z2054⟩,⟨(R u120 Z2816 120),Z7218,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4506 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1416,(R (R Z5506 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2237 107),(R Z6474 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3047,Z7419,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,Z7703,(R u65 Z116 65)⟩,⟨(R u87 Z969 87),(R Z4908 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u95 (R u87 Z1612 87) 95),Z5972,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u49 Z2497 49),Z6784,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3656,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1111,(R Z5083 u78 78),Z1111,Z1111⟩,⟨Z1886,Z6156,Z1886,Z1886⟩,⟨(R u120 Z2659 120),(R Z6973 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨Z1312,Z5349,Z1312,Z1312⟩,⟨(R u120 (R u102 Z2089 102) 120),Z6344,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7262,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1432,Z5646,Z1432,Z1432⟩,⟨(R u107 Z2269 107),Z6522,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R Z7449 u92 92),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7525 u92 92),(R u65 Z19 65)⟩,⟨Z822,(R Z4758 u78 78),Z822,Z822⟩,⟨Z1501,(R (R Z5741 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z172,Z3525,Z172,Z172⟩,⟨Z1003,Z4954,Z1003,Z1003⟩,⟨Z1731,Z6016,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6842 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3741,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5137 u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨(R u102 Z1984 102),Z6218,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u49 Z2700 49),(R Z7057 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1341,Z5398,Z1341,Z1341⟩,⟨Z2195,Z6396,Z2195,Z2195⟩,⟨(R Z2972 u62 62),(R Z7330 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R Z7588 u92 92),(R u1 Z36 1)⟩,⟨Z883,(R (R Z4797 u62 62) u126 126),Z883,Z883⟩,⟨Z1531,(R (R Z5788 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u45 Z2333 45),Z6682,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z192,Z3581,Z192,Z192⟩,⟨Z1042,Z4999,Z1042,Z1042⟩,⟨(R u43 Z1793 43),(R Z6064 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z6902,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z381,Z3797,Z381,Z381⟩,⟨(R (R Z1223 u23 23) u56 56),Z5197,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2008,(R Z6272 u16 16),Z2008,Z2008⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z7175 u16 16),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4308 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1369,(R (R Z5462 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u43 Z2223 43),Z6436,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R Z7367 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R Z7656 u88 88),(R u65 Z68 65)⟩,⟨Z932,Z4865,Z932,Z932⟩,⟨(R u95 (R u87 Z1600 87) 95),Z5867,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨Z2479,Z6758,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z237 65),Z3616,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R (R Z5056 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1859,Z6116,Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6941,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3845,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1286,(R (R Z5305 u62 62) u126 126),Z1286,Z1286⟩,⟨(R (R Z2072 u38 38) u56 56),Z6316,(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7233 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4546 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1420,Z5595,Z1420,Z1420⟩,⟨(R u107 Z2241 107),(R Z6482 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3065 64),(R Z7427 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R Z7737 u92 92),(R u65 Z128 65)⟩,⟨(R u87 Z981 87),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u95 (R u87 Z1616 87) 95),Z5980,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u113 Z2506 113),(R Z6794 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3683,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1115,(R Z5089 u78 78),Z1115,Z1115⟩,⟨Z1890,Z6174,Z1890,Z1890⟩,⟨Z2663,(R Z6978 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z489,Z3887,Z489,Z489⟩,⟨Z1316,Z5358,Z1316,Z1316⟩,⟨(R u120 Z2094 120),(R Z6356 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2893,(R Z7296 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z724,(R (R Z4688 u62 62) u126 126),Z724,Z724⟩,⟨Z1437,Z5660,Z1437,Z1437⟩,⟨(R u107 Z2273 107),(R Z6536 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),Z7456,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,Z7534,(R u65 Z23 65)⟩,⟨(R Z826 u78 78),(R Z4767 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1507 95),(R (R Z5752 u62 62) u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,Z3548,Z176,Z176⟩,⟨Z1007,(R (R Z4964 u62 62) u126 126),Z1007,Z1007⟩,⟨(R Z1756 u38 38),Z6032,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2527 49),Z6850,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z5148 u78 78),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨(R u102 Z1988 102),(R Z6236 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2718 113),Z7098,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4208,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1351,(R (R Z5410 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2201,Z6408,Z2201,Z2201⟩,⟨Z2986,(R (R Z7336 u16 16) u88 88),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7601,(R u1 Z40 1)⟩,⟨Z906,Z4804,Z906,Z906⟩,⟨(R Z1541 u62 62),(R (R Z5809 u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6696,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3586,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1065 u23 23),(R (R Z5010 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1827 107),Z6068,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z6913,Z2574,Z2574⟩⟩,⟨⟨Z388,Z3811,Z388,Z388⟩,⟨(R Z1227 u56 56),(R (R Z5206 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2021,(R Z6288 u16 16),Z2021,Z2021⟩,⟨(R u120 (R u102 Z2772 102) 120),(R Z7190 u88 88),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z593,(R (R Z4462 u62 62) u126 126),Z593,Z593⟩,⟨(R Z1386 u31 31),(R (R Z5479 u62 62) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2228 107),(R Z6452 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3031 107),Z7402,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z87,Z3451,(R Z7674 u88 88),Z87⟩,⟨Z956,(R (R Z4887 u62 62) u126 126),Z956,Z956⟩,⟨(R u95 Z1604 95),(R Z5906 u88 88),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R Z2486 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z258,Z3632,Z258,Z258⟩,⟨Z1103,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨Z1873,Z6126,Z1873,Z1873⟩,⟨Z2628,(R Z6959 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5317,Z1304,Z1304⟩,⟨(R u120 (R u102 Z2078 102) 120),Z6328,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z2827,Z7244,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z657 109),Z4580,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,Z5614,Z1424,Z1424⟩,⟨(R u43 Z2245 43),(R Z6494 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,(R Z7432 u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z149,Z3496,Z7779,Z149⟩,⟨Z991,(R (R Z4935 u62 62) u126 126),Z991,Z991⟩,⟨Z1625,Z5988,Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z304,Z3707,Z304,Z304⟩,⟨Z1129,(R Z5099 u78 78),Z1129,Z1129⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6182,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2667 120),(R Z6992 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z501,Z3986,Z501,Z501⟩,⟨Z1320,Z5368,Z1320,Z1320⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6364 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7303 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4704 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1474,Z5669,Z1474,Z1474⟩,⟨(R u107 Z2277 107),(R Z6548 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3153 u126 126),Z7470,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39257 ok39257)
