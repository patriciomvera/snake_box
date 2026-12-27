import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s22576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83569326800920) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1071979315988381704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1144019321196298414) (lf 765702107344224292) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16712130743)) (node (node (lf 1006739467) (lf 9150404802561591132190) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 1099000915631702052) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777863) (lf 8707709969688055742500) (lf 1777863) (lf 1777863)) (lf 3359007)) (node (node (lf 46731190542357) (lf 94563100852268) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 6493893499862860808200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942187) (lf 8781505966376422457404) (lf 942187) (lf 942187)) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 116560447045686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105016045559987) (lf 6936723446222775697420) (lf 105016045559987) (lf 105016045559987)) (lf 16040943819) (lf 12080930868))) (node (node (node (lf 1597579) (lf 6442778652) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1062972117002059788) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115941660810297348) (lf 882798996190953514) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523833459)) (node (node (lf 9887652997285959254020) (lf 810743593928343592) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524510351) (lf 1004406082405629994) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510288969) (lf 6936777503711955402790) (lf 6510288969) (lf 6510288969)) (lf 3195179)) (node (node (lf 954862087250813060) (lf 9371783754641110941742) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16443154611) (lf 8560027915313891016712) (lf 16443154611) (lf 16443154611)) (lf 7047258149) (lf 3195245)) (node (node (lf 1368227) (lf 9372062984415078187066) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 8707908114877520871436) (lf 1548349) (lf 1548349)) (lf 17114718439) (lf 136352529055808))) (node (node (node (lf 11074084997) (lf 1144016568389681180) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1004396185324437524) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 882808891795603516) (lf 59928551661581) (lf 59928551661581)) (lf 1148555359906676926)) (node (node (lf 783713206178758790) (lf 102261024309288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 950367285326413872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 104576584825608356753915930) (lf 8707655929791062081578) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473719)) (node (node (lf 1261021641035644936) (lf 136351119769646) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437260579116744491030) (lf 6936777487219280986120) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15369543845) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 16643981384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 8707709957593427836942) (lf 1564735) (lf 1564735)) (lf 130857723297968) (lf 786467))) (node (node (node (lf 13355786375) (lf 10603528222) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 122608701145156) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771093) (lf 7231889378995314442276) (lf 134704738771093) (lf 134704738771093)) (lf 3260685)) (node (node (lf 1450125) (lf 6443089960) (lf 1450125) (lf 1450125)) (node (lf 1450159) (lf 1044957721847988286) (lf 1450159) (lf 1450159)) (node (lf 6510321693) (lf 8560136023695180660784) (lf 6510321693) (lf 6510321693)) (lf 3293509)) (node (node (lf 2080612379) (lf 1116991671688233012) (lf 2080612379) (lf 2080612379)) (node (lf 16711590041) (lf 792721504743063564) (lf 16711590041) (lf 16711590041)) (lf 13282196222757368004648) (lf 107212987531294)) (node (node (lf 8486322024707295297670) (lf 1144050653250650208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 8560027921910960783380) (lf 69823216705567) (lf 69823216705567)) (lf 134706483601589) (lf 10200875032)))) (node (node (node (node (lf 155655) (lf 136349643374616) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 950349690724188172) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371806279240076607646) (lf 882795697656070180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114783927)) (node (node (lf 10403029131) (lf 9150422816960100646942) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743847) (lf 1004400584578973734) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728663) (lf 8781695104366632828964) (lf 1728663) (lf 1728663)) (lf 3490079)) (node (node (lf 83418980840614172431630340) (lf 11543511084) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 6936642379230459625480) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990885) (lf 8781695117560772362300) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 8191075032088930599054) (lf 136351656640566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399648939) (lf 8707628891700623392780) (lf 103916399648939) (lf 103916399648939)) (lf 9224444023324234301610) (lf 100066497511478))) (node (node (node (lf 872488965) (lf 11543085084) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1004393985898496014) (lf 59926403964965) (lf 59926403964965)) (node (lf 116561454579844) (lf 1098971778305130538) (lf 116561454579844) (lf 116561454579844)) (lf 17114816747)) (node (node (lf 11610988677) (lf 95663954444328) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155279) (lf 1004410480452206634) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973286937) (lf 8560136018197622521894) (lf 5973286937) (lf 5973286937)) (lf 3178801)) (node (node (lf 3691241495) (lf 11677466670) (lf 3691241495) (lf 3691241495)) (node (lf 12685058213) (lf 6936723444023752441864) (lf 12685058213) (lf 12685058213)) (lf 7852564549) (lf 3162479)) (node (node (lf 88253503491431971867082756) (lf 589888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 1071944681774759950) (lf 33539064504349) (lf 33539064504349)) (lf 140203773452463) (lf 139651063988288))) (node (node (node (lf 13221601413) (lf 589852) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1004407180440879124) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879339945998) (lf 1098981673909780540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8523817025)) (node (node (lf 1171597) (lf 5100797992) (lf 1171597) (lf 1171597)) (node (lf 8781505959783715618958) (lf 1071979318672736304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810587) (lf 8560136020396645777450) (lf 1810587) (lf 1810587)) (lf 3440955)) (node (node (lf 84122774184073) (lf 837768493180338228) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292339) (lf 8560136001704948105224) (lf 12819292339) (lf 12819292339)) (lf 7449927719) (lf 3383707)) (node (node (lf 56628540203047) (lf 16643981388) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956091) (lf 792721505279934484) (lf 69823350956091) (lf 69823350956091)) (lf 16443662515) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 9371720695450234617886) (lf 11208417415) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 134155385176180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117540287063797563540) (lf 6936768495413189017636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178773)) (node (node (lf 1450145) (lf 136347495694376) (lf 1450145) (lf 1450145)) (node (lf 32439284424723) (lf 1062972120760156228) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810644) (lf 8707718983484380266544) (lf 1810644) (lf 1810644)) (lf 3440973)) (node (node (lf 10671579275) (lf 9372062981116543303732) (lf 10671579275) (lf 10671579275)) (node (lf 136351657132184) (lf 1044923083876270092) (lf 136351657132184) (lf 136351657132184)) (lf 16712016103) (lf 13086752808)) (node (node (lf 26940786663433) (lf 1004380791356112904) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216607263) (lf 7231871355800711905300) (lf 69823216607263) (lf 69823216607263)) (lf 1117027414004498644) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 819741997224149020) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1004396184787566604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362575921) (lf 765703206855852070) (lf 4362575921) (lf 4362575921)) (lf 13872496543863466164312)) (node (node (lf 13624270987) (lf 10603724830) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585067) (lf 1044957720237375526) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630359) (lf 8560054953404329705510) (lf 1630359) (lf 1630359)) (lf 3227941)) (node (node (lf 117108257235077) (lf 6863008546213539004462) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 765699906710355976) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3490145)) (node (node (lf 8191210140077751713934) (lf 12482773050) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 8707655913298387664908) (lf 105015911211163) (lf 105015911211163)) (lf 15906726061) (lf 1144021519950659638))) (node (node (node (lf 1409392645) (lf 1144009971319816220) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 1004400582968360974) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 882802294725836848) (lf 1630279) (lf 1630279)) (lf 2089087)) (node (node (lf 9961448981879698046982) (lf 98962489376808) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 1071972721200316458) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711884953) (lf 8560145025396877279270) (lf 16711884953) (lf 16711884953)) (lf 3326257)) (node (node (lf 12282175639) (lf 95663954690094) (lf 12282175639) (lf 12282175639)) (node (lf 16443154597) (lf 6936741458422261956616) (lf 16443154597) (lf 16443154597)) (lf 16443580645) (lf 3178869)) (node (node (lf 88255274414894044026257412) (lf 786496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221912093) (lf 8781388847497343172622) (lf 35738221912093) (lf 35738221912093)) (lf 16040960177) (lf 1597512))) (node (node (node (lf 7231862348606289805445) (lf 14227767324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 122606687879206) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 6494001601647080685604) (lf 1728707) (lf 1728707)) (lf 3318163)) (node (node (lf 11879587983) (lf 524328) (lf 11879587983) (lf 11879587983)) (node (lf 35737416605737) (lf 1044957721042681906) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056403) (lf 9003056036550084984874) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 10805780629) (lf 12080119860) (lf 10805780629) (lf 10805780629)) (node (lf 12282290327) (lf 8781505937789120135176) (lf 12282290327) (lf 12282290327)) (lf 15638257831) (lf 89620398997528)) (node (node (lf 88859811120682653817520134) (lf 16643981390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356146207) (lf 1062937482922655764) (lf 35738356146207) (lf 35738356146207)) (lf 2007157) (lf 17046986878))) (node (node (node (lf 9740061028098481635332) (lf 783713203023888414) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 1004399484933111844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 729159) (lf 8781442902787499622436) (lf 729159) (lf 729159)) (lf 3408153)) (node (node (lf 10134659219) (lf 1144050653250650152) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 1071986468652433516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778271) (lf 8781695110963702595632) (lf 778271) (lf 778271)) (lf 3457359)) (node (node (lf 837756402512576650) (lf 102266795671606) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399027) (lf 6272631652368769122316) (lf 34638710399027) (lf 34638710399027)) (lf 7315742763) (lf 810742501865848876)) (node (node (lf 57727649128485) (lf 1004393985495842824) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911243935) (lf 7010555462912068419604) (lf 105015911243935) (lf 105015911243935)) (lf 1117027413064843444) (lf 837753097870065688)))) (node (node (node (node (lf 1204359) (lf 95660598951964) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 950363984375562252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630403) (lf 1071947981517602854) (lf 1630403) (lf 1630403)) (lf 16712114393)) (node (node (lf 1155085) (lf 10603986974) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 950356289807319082) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510288981) (lf 8560081975002093977638) (lf 6510288981) (lf 6510288981)) (lf 3162407)) (node (node (lf 954846693886673028) (lf 9371765740242601426990) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 6125057697579801018376) (lf 64324987297813) (lf 64324987297813)) (lf 1876069) (lf 3342691)) (node (node (lf 319523) (lf 12482887738) (lf 319523) (lf 319523)) (node (lf 9224227824150620029082) (lf 8560136003903971360780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69826438094895) (lf 12483584058))) (node (node (node (lf 4630683653) (lf 12214255644) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 122606285127700) (lf 59927477755949) (lf 59927477755949)) (node (lf 12101532535098123534404) (lf 1098975076840013872) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 140204578889919)) (node (node (lf 11745222791) (lf 100062001020968) (lf 11745222791) (lf 11745222791)) (node (lf 105015105872015) (lf 950357389721616432) (lf 105015105872015) (lf 105015105872015)) (node (lf 679963) (lf 6936768498711723900970) (lf 679963) (lf 679963)) (lf 3326259)) (node (node (lf 12282224791) (lf 116559910174766) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 6936768480020026228744) (lf 134702322458773) (lf 134702322458773)) (lf 15906676933) (lf 3342709)) (node (node (lf 810742502000967812) (lf 622664) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103916332548268) (lf 6936768483318561112078) (lf 103916332548268) (lf 103916332548268)) (lf 1941737) (lf 1335374))) (node (node (node (lf 2617368583) (lf 783713199668396062) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 122607358967856) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 8781397866791225835556) (lf 64327135043605) (lf 64327135043605)) (lf 3260681)) (node (node (lf 11879424137) (lf 589864) (lf 11879424137) (lf 11879424137)) (node (lf 1369129474381430828) (lf 1062972120223285308) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 2056347) (lf 8560090987698906873904) (lf 2056347) (lf 2056347)) (lf 3522881)) (node (node (lf 10805780617) (lf 954862082686812212) (lf 10805780617) (lf 10805780617)) (node (lf 9076653868811560468630) (lf 720657313635139596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 1335324)) (node (node (lf 819750800901554310) (lf 1144030862041153620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638576148511) (lf 6493992585651732906004) (lf 34638576148511) (lf 34638576148511)) (lf 112434528969722038816768052) (lf 6641539518842936737816))) (node (node (node (lf 10268778631) (lf 98966650126366) (lf 10268778631) (lf 10268778631)) (node (lf 26941189349391) (lf 1044951123033391140) (lf 26941189349391) (lf 26941189349391)) (node (lf 974871) (lf 9002812838871671652388) (lf 974871) (lf 974871)) (lf 3391773)) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 133603213615283) (lf 6493884492663606050824) (lf 133603213615283) (lf 133603213615283)) (node (lf 843877) (lf 9002857882564526833714) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 10478164998020038606860) (lf 12214403126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94902964506261946789871642) (lf 8707601870102859120652) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16846266603) (lf 107214061273134)) (node (node (lf 32438747504683) (lf 1004407179635572744) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833775) (lf 9002812830075578630164) (lf 140200551833775) (lf 140200551833775)) (lf 8523800631) (lf 83569326751768))))) (node (node (node (node (node (lf 90117) (lf 10201186328) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 1004380791624548364) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298398) (lf 792723705108496420) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 17114783987)) (node (node (lf 2885787659) (lf 100066161770526) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 950352991003951142) (lf 34637904994319) (lf 34637904994319)) (node (lf 2023641) (lf 8781496945983028166692) (lf 2023641) (lf 2023641)) (lf 3408159)) (node (node (lf 46732801155093) (lf 11543314476) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 6936615357632695353352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 106994141370981130044981282) (lf 8560172059089269456956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 10551960982613777367054) (lf 1116992771199860790) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105016045559979) (lf 8560036924712169029644) (lf 105016045559979) (lf 105016045559979)) (lf 16040943787) (lf 13087703092))) (node (node (node (lf 1335443) (lf 327708) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 1071979316256817164) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115943859833552900) (lf 1044928582776586282) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8523833451)) (node (node (lf 9887797121270128132100) (lf 819750793317302312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221931) (lf 950363986388828202) (lf 131403519221931) (lf 131403519221931)) (node (lf 8120967257) (lf 8560090982201348735014) (lf 8120967257) (lf 8120967257)) (lf 3309867)) (node (node (lf 1237015) (lf 95662343979054) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 9002749773083725561864) (lf 103915996995733) (lf 103915996995733)) (lf 7852630117) (lf 3244397)) (node (node (lf 1400995) (lf 139650460008506) (lf 1400995) (lf 1400995)) (node (lf 35738222026805) (lf 747685508603494414) (lf 35738222026805) (lf 35738222026805)) (lf 16040911023) (lf 1335360))) (node (node (node (lf 13221568645) (lf 116553870213148) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 950356288330924052) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249052438445024641036) (lf 1044938478381236284) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1148553160883421374)) (node (node (lf 9597722761) (lf 12482723880) (lf 9597722761) (lf 9597722761)) (node (lf 8781505959783715651750) (lf 1004410480854859824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827037) (lf 6936777505910978658346) (lf 1827037) (lf 1827037)) (lf 3506487)) (node (node (lf 1261056275853262868) (lf 9372062977818008420398) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578662) (lf 8560090965708674318344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892455) (lf 3219847)) (node (node (lf 1368103) (lf 17046683720) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 8781496933888400261134) (lf 35738356244535) (lf 35738356244535)) (lf 7852679219) (lf 1335392))) (node (node (node (lf 10134610055) (lf 1144001175226744862) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 127558315409512) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206549) (lf 8560054952304818077732) (lf 134705007206549) (lf 134705007206549)) (lf 3293453)) (node (node (lf 11879587977) (lf 639016) (lf 11879587977) (lf 11879587977)) (node (lf 1450157) (lf 1062972120357503038) (lf 1450157) (lf 1450157)) (node (lf 6241820749) (lf 8707709976285125509168) (lf 6241820749) (lf 6241820749)) (lf 3342661)) (node (node (lf 3959660571) (lf 12080382004) (lf 3959660571) (lf 3959660571)) (node (lf 12215287960) (lf 846764700271607820) (lf 12215287960) (lf 12215287960)) (lf 13282128667113555558440) (lf 89620801650718)) (node (node (lf 26940786663461) (lf 17046683744) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638307647519) (lf 9002749779680795328532) (lf 34638307647519) (lf 34638307647519)) (lf 136905641205973) (lf 94568200896536)))) (node (node (node (node (lf 155659) (lf 139648178307096) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 1004392886252634124) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 1044925284241702948) (lf 35738356260913) (lf 35738356260913)) (lf 16577781943)) (node (node (lf 11476770955) (lf 102265185058846) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 950362886608748582) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827015) (lf 9003056033251550101540) (lf 1827015) (lf 1827015)) (lf 3522847)) (node (node (lf 83418980840616371454885892) (lf 136350985551916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 7231790284410349322248) (lf 64325524299827) (lf 64325524299827)) (node (lf 1876131) (lf 8781713131959281877052) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 139650191573046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648923) (lf 6936768482219049484300) (lf 103916399648923) (lf 103916399648923)) (lf 1941613) (lf 100066497658934))) (node (node (node (lf 1409359877) (lf 837765192095219740) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 950352989393338382) (lf 33538124898317) (lf 33538124898317)) (node (lf 125357547602052) (lf 801737501433020464) (lf 125357547602052) (lf 125357547602052)) (lf 17114816699)) (node (node (lf 94567463469188) (lf 11677319208) (lf 94567463469188) (lf 94567463469188)) (node (lf 131404458762415) (lf 1044951123436044330) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120901657) (lf 8707709970787567370278) (lf 8120901657) (lf 8120901657)) (lf 3211569)) (node (node (lf 10268893331) (lf 1144009971319963694) (lf 10268893331) (lf 10268893331)) (node (lf 12685058197) (lf 7010510420318724866056) (lf 12685058197) (lf 12685058197)) (lf 7852564517) (lf 3285391)) (node (node (lf 88255274414894044227608610) (lf 622656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064438813) (lf 6125057700878335901710) (lf 33539064438813) (lf 33539064438813)) (lf 1144045712696983726) (lf 13086851144))) (node (node (node (lf 11074183301) (lf 116553870311452) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 1062972117538930708) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339913230) (lf 1099005863165591656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8523620417)) (node (node (lf 10805698697) (lf 5235015720) (lf 10805698697) (lf 10805698697)) (node (lf 1450033) (lf 1099000916437008432) (lf 1450033) (lf 1450033)) (node (lf 2056415) (lf 8707709972986590625834) (lf 2056415) (lf 2056415)) (lf 3506491)) (node (node (lf 10268893333) (lf 102266661453876) (lf 10268893333) (lf 10268893333)) (node (lf 12282388647) (lf 8707709954294892953608) (lf 12282388647) (lf 12282388647)) (lf 16040927463) (lf 3441023)) (node (node (lf 88858040197222780681601030) (lf 17046683724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 801728704534691860) (lf 35738356211759) (lf 35738356211759)) (lf 16577880243) (lf 16644595832))) (node (node (node (lf 13356032135) (lf 6715398556030482104350) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 1004393987374891044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406036) (lf 7010555471708161441828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277077)) (node (node (lf 792721504878035080) (lf 786472) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 92484965266054652776169490) (lf 1062977070374420584) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 794719) (lf 8781505959779352690736) (lf 794719) (lf 794719)) (lf 3457357)) (node (node (lf 12550660251) (lf 139650057355316) (lf 12550660251) (lf 12550660251)) (node (lf 16644489368) (lf 1062937482385784844) (lf 16644489368) (lf 16644489368)) (lf 16712016101) (lf 10939531304)) (node (node (lf 57727649128487) (lf 122606285029384) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309487) (lf 8560036929110215540756) (lf 105015911309487) (lf 105015911309487)) (lf 1117027414004498612) (lf 819738699360550936)))) (node (node (node (node (lf 1204357) (lf 86865713807388) (lf 1204357) (lf 1204357)) (node (lf 8633913991695816810658) (lf 1004399483322499084) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1441187619047702576) (lf 792724804620124198) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16712130805)) (node (node (lf 11476885643) (lf 1144001175226941470) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 1062972118746890278) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023575) (lf 6936768496512700645414) (lf 2023575) (lf 2023575)) (lf 3260709)) (node (node (lf 117110136316053) (lf 819750793988456494) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 792721504474628104) (lf 33538661720085) (lf 33538661720085)) (lf 1925315) (lf 3514795)) (node (node (lf 10805829785) (lf 1144016568389730362) (lf 10805829785) (lf 10805829785)) (node (lf 138001528610987) (lf 9002803818478277361676) (lf 138001528610987) (lf 138001528610987)) (lf 15906676909) (lf 102265520652346))) (node (node (node (lf 2483134469) (lf 837768490630152220) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1004407180038225934) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 1044931881311469616) (lf 5302198343) (lf 5302198343)) (lf 8523735103)) (node (node (lf 10671480971) (lf 12080021544) (lf 10671480971) (lf 10671480971)) (node (lf 105015105904783) (lf 1071979318270083114) (lf 105015105904783) (lf 105015105904783)) (node (lf 761931) (lf 8781695105466144456742) (lf 761931) (lf 761931)) (lf 3162419)) (node (node (lf 10671546515) (lf 11677564974) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 7010528434717234380808) (lf 16443154581) (lf 16443154581)) (lf 15638241477) (lf 3228021)) (node (node (lf 99517413499013) (lf 16643981376) (lf 99517413499013) (lf 99517413499013)) (node (lf 33538661785629) (lf 6494001589552452780046) (lf 33538661785629) (lf 33538661785629)) (lf 1958121) (lf 139651063988296))) (node (node (node (lf 1105927) (lf 786460) (lf 1105927) (lf 1105927)) (node (lf 130304812884139) (lf 116009886548010) (lf 130304812884139) (lf 130304812884139)) (node (lf 1990867) (lf 6567788577942053109796) (lf 1990867) (lf 1990867)) (lf 3350935)) (node (node (lf 1319055) (lf 139646432968744) (lf 1319055) (lf 1319055)) (node (lf 11215908654132681343016) (lf 1071979318806954034) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728667) (lf 6936777509209513541680) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 10268876937) (lf 1144013269854847028) (lf 10268876937) (lf 10268876937)) (node (lf 16577388711) (lf 9003056017858387312648) (lf 16577388711) (lf 16577388711)) (lf 16040911047) (lf 10939990040)) (node (node (lf 127005875364007) (lf 17046683726) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956079) (lf 1071944682177413140) (lf 69823350956079) (lf 69823350956079)) (lf 66528305913909) (lf 17047249022))) (node (node (node (lf 9740205152082650513412) (lf 95668115193886) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1004400584444756004) (lf 1433647) (lf 1433647)) (node (lf 974937) (lf 9002803831672416895012) (lf 974937) (lf 974937)) (lf 3424537)) (node (node (lf 10403094675) (lf 17046683688) (lf 10403094675) (lf 10403094675)) (node (lf 102816619602099) (lf 1099008066416705644) (lf 102816619602099) (lf 102816619602099)) (node (lf 2089183) (lf 9003056039848619868208) (lf 2089183) (lf 2089183)) (lf 3490127)) (node (node (lf 33537050976269) (lf 9371783759039157452854) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399019) (lf 6493992581253686394892) (lf 34638710399019) (lf 34638710399019)) (lf 7449960523) (lf 11544059948)) (node (node (lf 57727112224777) (lf 950352988990685192) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866543) (lf 7231916391796985692180) (lf 140200551866543) (lf 140200551866543)) (lf 2023543) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 98959536488476) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1004407179904008204) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 792727003643379754) (lf 1663171) (lf 1663171)) (lf 16712016089)) (node (node (lf 42333143932939) (lf 136350046027806) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 1004399485335765034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973385289) (lf 8707655927592038826022) (lf 5973385289) (lf 5973385289)) (lf 3211559)) (node (node (lf 954862087250813074) (lf 837765192497971246) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058227) (lf 6272631650169745866760) (lf 12685058227) (lf 12685058227)) (lf 7315726437) (lf 3309929)) (node (node (lf 352291) (lf 116560715481146) (lf 352291) (lf 352291)) (node (lf 9224227824150619963546) (lf 8707709956493916209164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13503584176538450182190) (lf 13087752250))) (node (node (node (lf 4630814725) (lf 102258876825628) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1004392886789505044) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532535098123517960) (lf 846774597218435122) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 140204578824383)) (node (node (lf 11745353871) (lf 12214255656) (lf 11745353871) (lf 11745353871)) (node (lf 131404458746023) (lf 1004400585250062384) (lf 131404458746023) (lf 131404458746023)) (node (lf 1007691) (lf 7010555475006696325162) (lf 1007691) (lf 1007691)) (lf 3359031)) (node (node (lf 12282159239) (lf 1116988373153349678) (lf 12282159239) (lf 12282159239)) (node (lf 9002857884217955877012) (lf 7010555456314998652936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906676901) (lf 3252619)) (node (node (lf 1026919682631049378) (lf 139646433067080) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685099188) (lf 6936777490517815869454) (lf 12685099188) (lf 12685099188)) (lf 15906709681) (lf 1597518))) (node (node (node (lf 9597689991) (lf 837756396002148382) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 122607493185586) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 9002758795676143108132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449)) (node (node (lf 1155209) (lf 116553870311464) (lf 1155209) (lf 1155209)) (node (lf 1369129474381414440) (lf 1071979319478042684) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9224371956932425629850) (lf 9002812845468741419056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 14563942553) (lf 12080218164) (lf 14563942553) (lf 14563942553)) (node (lf 12282405017) (lf 738678309214519308) (lf 12282405017) (lf 12282405017)) (lf 9076870068535266164902) (lf 1597468)) (node (node (lf 1035927981531652258) (lf 136353669906516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216705591) (lf 6567779561946705330196) (lf 69823216705591) (lf 69823216705591)) (lf 13724904574675183108148) (lf 711652308303462424))) (node (node (node (lf 10268778629) (lf 6863008537417445982238) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060971) (lf 1044957720103157796) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511432038938879508502) (lf 7010609514903689986084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602810945683) (lf 6936606350433440595976) (lf 133602810945683) (lf 133602810945683)) (node (lf 876645) (lf 8781695112063214223410) (lf 876645) (lf 876645)) (lf 3424597)) (node (node (lf 85837127663780156267462668) (lf 12214435894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 8781388846397831544844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15906726091) (lf 95668451147822)) (node (node (lf 90067113590792198824411146) (lf 1044951121154342920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551833759) (lf 7010609506107596963860) (lf 140200551833759) (lf 140200551833759)) (lf 16712130803) (lf 954846689524023320))))) (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (node (lf 96218878664843) (lf 1004384090159480844) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019321196232862) (lf 801730904363253796) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16577880247)) (node (node (lf 2885804043) (lf 9371765731446508404766) (lf 2885804043) (lf 2885804043)) (node (lf 61027123601455) (lf 1004396186532397094) (lf 61027123601455) (lf 61027123601455)) (node (lf 1777815) (lf 9002857874867945439268) (lf 1777815) (lf 1777815)) (lf 3440927)) (node (node (lf 46732801187861) (lf 11543363628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7010402333927667777544) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 8707746011679214305340) (lf 1892581) (lf 1892581)) (lf 3440987)) (node (node (lf 105014166282391) (lf 12214599734) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559963) (lf 6494019602851450667020) (lf 105016045559963) (lf 105016045559963)) (lf 16846250155) (lf 1144021519816441908))) (node (node (node (lf 7158066364012550996100) (lf 139646432772124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 1099000914021089292) (lf 33538124898341) (lf 33538124898341)) (node (lf 125908377182341) (lf 1062942981286101034) (lf 125908377182341) (lf 125908377182341)) (lf 8523833403)) (node (node (lf 9887797121271134789636) (lf 837765192095219752) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015240155303) (lf 1004407181917274154) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510288921) (lf 7010609516003201613862) (lf 6510288921) (lf 6510288921)) (lf 3326251)) (node (node (lf 2080579607) (lf 95663954591790) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573477) (lf 6272640657369000624136) (lf 134702322573477) (lf 134702322573477)) (lf 7315693637) (lf 3309933)) (node (node (lf 1466531) (lf 5100863552) (lf 1466531) (lf 1466531)) (node (lf 35738222026797) (lf 792721504877281294) (lf 35738222026797) (lf 35738222026797)) (lf 17114718383) (lf 548928))) (node (node (node (lf 10000375941) (lf 524316) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1004399483859370004) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339946054) (lf 1062952876890751036) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 9408965512754617893054)) (node (node (lf 10805698701) (lf 1144016568389681192) (lf 10805698701) (lf 10805698701)) (node (lf 8781442908838841073806) (lf 1044957720908464176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810635) (lf 8560090984400371990570) (lf 1810635) (lf 1810635)) (lf 3359035)) (node (node (lf 1261056275853262856) (lf 139649654702126) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512784544503578646) (lf 7010609499510527197192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7449944167) (lf 3416479)) (node (node (lf 30239724216359) (lf 14227767372) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 738678309751390228) (lf 35738356244527) (lf 35738356244527)) (lf 16577896691) (lf 786499))) (node (node (node (lf 11208351879) (lf 6862963501421172195358) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 129757338665068) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 8707628904894762926116) (lf 134704470204565) (lf 134704470204565)) (lf 3326221)) (node (node (lf 1319049) (lf 139646433083432) (lf 1319049) (lf 1319049)) (node (lf 1466419) (lf 1071979319612260414) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 8781496952580097933360) (lf 6241820701) (lf 6241820701)) (lf 3408201)) (node (node (lf 3959676955) (lf 1144013269855109172) (lf 3959676955) (lf 3959676955)) (node (lf 16644489396) (lf 855771899526365196) (lf 16644489396) (lf 16644489396)) (lf 13282196222757367775272) (lf 10940039198)) (node (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672815) (lf 6494001592850987663380) (lf 69823216672815) (lf 69823216672815)) (lf 136905641205941) (lf 783709902341521432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86864103194652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498123) (lf 1004393985764278284) (lf 129204227498123) (lf 129204227498123)) (node (lf 4362592317) (lf 1062939682751217700) (lf 4362592317) (lf 4362592317)) (lf 2039929)) (node (node (lf 13624254603) (lf 9371783745845017919518) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 1004406082137194534) (lf 61026049810471) (lf 61026049810471)) (node (lf 2023647) (lf 6494019617145101828134) (lf 2023647) (lf 2023647)) (lf 3178789)) (node (node (lf 117108257235091) (lf 139649520484396) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 9002677715489687502856) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925351) (lf 9003083092232709718120) (lf 1925351) (lf 1925351)) (lf 3440993)) (node (node (lf 8191210140627843104910) (lf 102259413745722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001394393267) (lf 7231916387398939181068) (lf 138001394393267) (lf 138001394393267)) (lf 1639370194860933164) (lf 13087719478))) (node (node (node (lf 2483101701) (lf 95661806960668) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 1004396184921784334) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276495052932) (lf 846773497706807344) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846315707)) (node (node (lf 1171471) (lf 1144009971319816232) (lf 1171471) (lf 1171471)) (node (lf 105015105904807) (lf 1044957720505810986) (lf 105015105904807) (lf 105015105904807)) (node (lf 16711885013) (lf 8781496947082539794470) (lf 16711885013) (lf 16711885013)) (lf 3244337)) (node (node (lf 10671562903) (lf 95663954657326) (lf 10671562903) (lf 10671562903)) (node (lf 16443220149) (lf 8560036922513145774088) (lf 16443220149) (lf 16443220149)) (lf 6778560549) (lf 3342703)) (node (node (lf 88255274378863047984037892) (lf 639040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 6272631653468280750094) (lf 35738221977645) (lf 35738221977645)) (lf 16040960233) (lf 10939531336))) (node (node (node (lf 13221666949) (lf 622620) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 122606553661476) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 1099008062188847212) (lf 696403) (lf 696403)) (lf 8120967233)) (node (node (lf 11879440521) (lf 6442975272) (lf 11879440521) (lf 11879440521)) (node (lf 35737416622125) (lf 1004407182454145074) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826971) (lf 8781496949281563050026) (lf 1826971) (lf 1826971)) (lf 3244349)) (node (node (lf 10805780631) (lf 98962489475124) (lf 10805780631) (lf 10805780631)) (node (lf 16577388723) (lf 8781496930589865377800) (lf 16577388723) (lf 16577388723)) (lf 16577798375) (lf 3539327)) (node (node (lf 88859811120685952419553314) (lf 14227767374) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211743) (lf 846764700808478740) (lf 35738356211743) (lf 35738356211743)) (lf 16846315699) (lf 1144050655733727352))) (node (node (node (lf 1122313) (lf 6862972508620426952734) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 950352990869733412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9002984002601856041108) (lf 8560081973902582349860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293461)) (node (node (lf 3422724115) (lf 139646433230888) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 1099005866588143720) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 778319) (lf 9002866888664269963312) (lf 778319) (lf 778319)) (lf 3359055)) (node (node (lf 12550627475) (lf 837769590544482358) (lf 12550627475) (lf 12550627475)) (node (lf 16644472984) (lf 1071944681640542220) (lf 16644472984) (lf 16644472984)) (lf 136355080093924) (lf 1597480)) (node (node (lf 57727112241161) (lf 950349690455752712) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 6567833605142233874452) (lf 105015911309471) (lf 105015911309471)) (lf 1117027414004367540) (lf 819738701508034584)))) (node (node (node (node (lf 1335429) (lf 954849988058529820) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1004400582834143244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 846768000148668454) (lf 565315) (lf 565315)) (lf 16712130793)) (node (node (lf 13624500363) (lf 116558836432926) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585063) (lf 1071979318001647654) (lf 61027123585063) (lf 61027123585063)) (node (lf 9076798002143725928598) (lf 7010555472807673069606) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3309861)) (node (node (lf 117110136283269) (lf 819750796135940142) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299813) (lf 846764700003172360) (lf 64325524299813) (lf 64325524299813)) (lf 1990819) (lf 3539297)) (node (node (lf 10805821592) (lf 12482838586) (lf 10805821592) (lf 10805821592)) (node (lf 7010609527555859234970) (lf 8560090967907697573900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 130307833233580) (lf 107214866546746))) (node (node (node (lf 4630618117) (lf 12080021532) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 1004410478573158414) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457193447558) (lf 1062946279820984368) (lf 126457193447558) (lf 126457193447558)) (lf 115457101795695841518534718)) (node (node (lf 11745222795) (lf 837769590141796392) (lf 11745222795) (lf 11745222795)) (node (lf 131404458746027) (lf 1098994318964588586) (lf 131404458746027) (lf 131404458746027)) (node (lf 1007709) (lf 9003056034351061729318) (lf 1007709) (lf 1007709)) (lf 3227955)) (node (node (lf 12282159251) (lf 95663954706478) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460773) (lf 8560054936911655288840) (lf 134702859460773) (lf 134702859460773)) (lf 15638241445) (lf 3277173)) (node (node (lf 125906229502117) (lf 17046683712) (lf 125906229502117) (lf 125906229502117)) (node (lf 11658630518499585720364) (lf 6936723447322287325198) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 16040927409) (lf 1597516))) (node (node (node (lf 1006706695) (lf 16643981340) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 122606956314666) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 6936723459416915230756) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 1450127) (lf 116553870278696) (lf 1450127) (lf 1450127)) (node (lf 11215908654132681343016) (lf 1004407183125233724) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056395) (lf 7010564485504485965872) (lf 2056395) (lf 2056395)) (lf 3440961)) (node (node (lf 119307280490633) (lf 98961147363380) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841255) (lf 720654015100207116) (lf 105015642841255) (lf 105015642841255)) (lf 16040911015) (lf 13087473688)) (node (node (lf 127005338427527) (lf 1117009263874277460) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823350956063) (lf 1098966279941685268) (lf 69823350956063) (lf 69823350956063)) (lf 13724918087124272316468) (lf 83567178907672))) (node (node (node (lf 9740205152083657170950) (lf 9371729702649489375262) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941189349415) (lf 1004406082002976804) (lf 26941189349415) (lf 26941189349415)) (node (lf 729111) (lf 6936777502612443775012) (lf 729111) (lf 729111)) (lf 3522841)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 133602945179827) (lf 720652915320127496) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826975) (lf 7010609522600271380530) (lf 1826975) (lf 1826975)) (lf 3539279)) (node (node (lf 10478164980977407000588) (lf 12214337590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 33539064487979) (lf 6936714439023520940044) (lf 33539064487979) (lf 33539064487979)) (lf 7449960491) (lf 13087637548)) (node (node (lf 57727649128457) (lf 1004396184519131144) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866527) (lf 9002803822876323872788) (lf 140200551866527) (lf 140200551866527)) (lf 8121147447) (lf 83569326686232)))) (node (node (node (node (lf 1597575) (lf 100059182333980) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1004410478438940684) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 801734202898137130) (lf 46734412161093) (lf 46734412161093)) (lf 1121531563521933528)) (node (node (lf 42333143932933) (lf 139648580960286) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 950357389318963242) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901717) (lf 8781442903887011250214) (lf 8120901717) (lf 8120901717)) (lf 3326247)) (node (node (lf 7822230218758660702340) (lf 837765194645454894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170917) (lf 6493992579054663139336) (lf 12148170917) (lf 12148170917)) (lf 7852597349) (lf 3342697)) (node (node (lf 417827) (lf 12483035194) (lf 417827) (lf 417827)) (node (lf 9224218816401005428890) (lf 8781496932788888633356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17114718443) (lf 13086818368))) (node (node (node (lf 9463472261) (lf 102261024309276) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 1004393986301149204) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 1098976176351641650) (lf 5302231115) (lf 5302231115)) (lf 1148555360443678942)) (node (node (lf 96217938911371) (lf 102258876825640) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 1004406082808283184) (lf 131403384938639) (lf 131403384938639)) (node (lf 614427) (lf 7231916403891613597738) (lf 614427) (lf 614427)) (lf 3408183)) (node (node (lf 6715326495144419672198) (lf 11677728814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8560081958509419560968) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 14227767368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685099180) (lf 7010609502809062080526) (lf 12685099180) (lf 12685099180)) (lf 1941681) (lf 14228676692))) (node (node (node (lf 10134560903) (lf 86865713889310) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 122608164274236) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762089264516544363790356) (lf 6494019616045590200356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326217)) (node (node (lf 11879587981) (lf 6443073576) (lf 11879587981) (lf 11879587981)) (node (lf 11879702701) (lf 1098994320172548156) (lf 11879702701) (lf 11879702701)) (node (lf 6510321749) (lf 7010609521500759752752) (lf 6510321749) (lf 6510321749)) (lf 3178821)) (node (node (lf 14563877001) (lf 12080234548) (lf 14563877001) (lf 14563877001)) (node (lf 16711606453) (lf 747685508469276684) (lf 16711606453) (lf 16711606453)) (lf 1908841) (lf 139651063988252)) (node (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 34638576082975) (lf 6936714443421567451156) (lf 34638576082975) (lf 34638576082975)) (lf 136905641320661) (lf 711652310450946072))) (node (node (node (lf 83572078723204) (lf 819741997895434270) (lf 83572078723204) (lf 83572078723204)) (node (lf 34637904994343) (lf 1071972720797663268) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777875) (lf 7231970443788607258660) (lf 1777875) (lf 1777875)) (lf 3490077)) (node (node (lf 1220629) (lf 9371783753541599313964) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8559919828922833928200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 876647) (lf 9003056040948131495986) (lf 876647) (lf 876647)) (lf 3473749)) (node (node (lf 1302559) (lf 100062001217590) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 9002749775282748817420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906726059) (lf 13087653934)) (node (node (lf 90068884532267570048622626) (lf 1044957718224109576) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551768223) (lf 9002857866071852417044) (lf 140200551768223) (lf 140200551768223)) (lf 17114800375) (lf 83569326784536))))) (node (node (node (node (node (lf 90119) (lf 10201333784) (lf 90119) (lf 90119)) (node (lf 129204361732267) (lf 122606285062156) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019320927797406) (lf 846766900637040676) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 17114783975)) (node (node (lf 9597722763) (lf 837756396404949022) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 1004399485067329574) (lf 61026184060943) (lf 61026184060943)) (node (lf 2023635) (lf 8707908128071660404772) (lf 2023635) (lf 2023635)) (lf 3473695)) (node (node (lf 83417800140907063963435012) (lf 116559775957036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 6051198663690790535176) (lf 33538661834789) (lf 33538661834789)) (node (lf 1925349) (lf 8707908141265799938108) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 105014166282383) (lf 1144014369366736950) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528627387) (lf 6936741460621285212172) (lf 138001528627387) (lf 138001528627387)) (lf 15772246187) (lf 107214598045750))) (node (node (node (lf 1089541) (lf 810742494416699420) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1004392886386851854) (lf 24741897609229) (lf 24741897609229)) (node (lf 125358554259650) (lf 1071950180540858410) (lf 125358554259650) (lf 125358554259650)) (lf 17114816755)) (node (node (lf 11610988683) (lf 95661806960680) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221927) (lf 950367284923760682) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120901705) (lf 7231970444888118886438) (lf 8120901705) (lf 8120901705)) (lf 3457327)) (node (node (lf 3691192343) (lf 1116988373153087534) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 6494001586253917896712) (lf 134702322573461) (lf 134702322573461)) (lf 7315693605) (lf 3342701)) (node (node (lf 1351717) (lf 116553870278720) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 846764700405825550) (lf 35738222026781) (lf 35738222026781)) (lf 140203773485231) (lf 1597504))) (node (node (node (lf 11074117765) (lf 139646432968732) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 950362885400789012) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322848423038629232654) (lf 1071960076145508412) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8523817057)) (node (node (lf 11879440525) (lf 4832362536) (lf 11879440525) (lf 11879440525)) (node (lf 8781505959783715651726) (lf 1062972119417978928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2056413) (lf 7010609518202224869418) (lf 2056413) (lf 2056413)) (lf 3391803)) (node (node (lf 1261056275853246472) (lf 100067638165556) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503480342) (lf 7231970428395444469768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7047274535) (lf 3359103)) (node (node (lf 30239321546759) (lf 786508) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356244511) (lf 765699907515662356) (lf 35738356244511) (lf 35738356244511)) (lf 16846332147) (lf 1597536))) (node (node (node (lf 13355835527) (lf 94568603549726) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 130856850292846) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 6567833613938326896676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383)) (node (node (lf 1450121) (lf 14227767336) (lf 1450121) (lf 1450121)) (node (lf 32439284441139) (lf 1099000917376532542) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241755165) (lf 9002857881465015205936) (lf 6241755165) (lf 6241755165)) (lf 3424585)) (node (node (lf 10671579283) (lf 136351522422836) (lf 10671579283) (lf 10671579283)) (node (lf 136351657132184) (lf 882793497290637324) (lf 136351657132184) (lf 136351657132184)) (lf 13282196222757233557544) (lf 13087522846)) (node (node (lf 57727112241189) (lf 1004379691844468744) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672799) (lf 6936723450620822208532) (lf 69823216672799) (lf 69823216672799)) (lf 136905641074869) (lf 95667712540696)))) (node (node (node (node (lf 1106053) (lf 783713199668314140) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 950352989259120652) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592305) (lf 1098968479770247204) (lf 4362592305) (lf 4362592305)) (lf 8121131113)) (node (node (lf 11476787339) (lf 954849988058808350) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 1004407181648838694) (lf 34637770743823) (lf 34637770743823)) (node (lf 1826967) (lf 6936741474914936373286) (lf 1826967) (lf 1826967)) (lf 3195173)) (node (node (lf 117110136283283) (lf 98967723868206) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 738678308946083848) (lf 64324987412517) (lf 64324987412517)) (lf 1990887) (lf 3473761)) (node (node (lf 8191210140627843072142) (lf 954865381221597242) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911276715) (lf 8560081960708442816524) (lf 105015911276715) (lf 105015911276715)) (lf 13429720636300764741676) (lf 1144014371850010678))) (node (node (node (lf 4630585349) (lf 11677319196) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 1004399483456716814) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026937276495052932) (lf 855780696961564720) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846250171)) (node (node (lf 43433863667727) (lf 954862082686615592) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 1062965521945559082) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564368537) (lf 9002857875967457067046) (lf 14564368537) (lf 14564368537)) (lf 3309873)) (node (node (lf 10268893319) (lf 11677532206) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 6494019600652427411464) (lf 12148056213) (lf 12148056213)) (lf 15906709733) (lf 3482023)) (node (node (lf 88255274414891845003001860) (lf 14227767360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221977629) (lf 6936714440123032567822) (lf 35738221977629) (lf 35738221977629)) (lf 1958125) (lf 1335368))) (node (node (node (lf 13221798021) (lf 639004) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 116009618112550) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 6272640672762163413028) (lf 1745107) (lf 1745107)) (lf 3162371)) (node (node (lf 1171593) (lf 136347495432232) (lf 1171593) (lf 1171593)) (node (lf 35737416622121) (lf 1044951123972915250) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728715) (lf 8781695107665167712298) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 10268893321) (lf 1116991671687970868) (lf 10268893321) (lf 10268893321)) (node (lf 12819292327) (lf 9002857859474782650376) (lf 12819292327) (lf 12819292327)) (lf 15638257863) (lf 107212584779800)) (node (node (lf 88859811084653856798556166) (lf 786510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956087) (lf 1044923084413141012) (lf 69823350956087) (lf 69823350956087)) (lf 9224480056519836713138) (lf 1144050657881211000))) (node (node (node (lf 40134926082057) (lf 783713200876404766) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 950356289404665892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 8707655926492527198244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375385)) (node (node (lf 3422773267) (lf 16643981352) (lf 3422773267) (lf 3422773267)) (node (lf 92487031301390908245950482) (lf 1099005867393450088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1040479) (lf 9002893910262034235440) (lf 1040479) (lf 1040479)) (lf 3408207)) (node (node (lf 12550627467) (lf 837769592691966006) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1098966279404814348) (lf 1531963) (lf 1531963)) (lf 7449976939) (lf 139651063988264)) (node (node (lf 26940786647049) (lf 1004392885984198664) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866551) (lf 6936768486617095995412) (lf 140200551866551) (lf 140200551866551)) (lf 1103514964915290292) (lf 100065759117336)))) (node (node (node (node (lf 1138823) (lf 10603446300) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1004406080392364044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1614019) (lf 855775199403425830) (lf 1614019) (lf 1614019)) (lf 16712114409)) (node (node (lf 7453250302387237781643) (lf 1116979577060327454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 1099000915765919782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 7231916401692590342182) (lf 1777753) (lf 1777753)) (lf 3326245)) (node (node (lf 810731505810817156) (lf 100067235512366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299797) (lf 1044923083607834632) (lf 64325524299797) (lf 64325524299797)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 303139) (lf 12482871354) (lf 303139) (lf 303139)) (node (lf 9224227824150620029098) (lf 7231970430594467725324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1957999) (lf 107214866579514))) (node (node (node (lf 2483200005) (lf 100059853537308) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 1071979316391034894) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 1071953479075741744) (lf 57729259970569) (lf 57729259970569)) (lf 140204578889967)) (node (node (lf 10671480967) (lf 100059853537320) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971407) (lf 1099000916034355242) (lf 131403384971407) (lf 131403384971407)) (node (lf 761883) (lf 6567833617236861780010) (lf 761883) (lf 761883)) (lf 3309875)) (node (node (lf 10671546503) (lf 11677581358) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 8781415865796572561416) (lf 134702859460757) (lf 134702859460757)) (lf 16443613413) (lf 3309941)) (node (node (lf 125905692565637) (lf 6443073608) (lf 125905692565637) (lf 125905692565637)) (node (lf 103916399665325) (lf 6936741461720796839950) (lf 103916399665325) (lf 103916399665325)) (lf 1958065) (lf 139651063988300))) (node (node (node (lf 2617319431) (lf 17046683676) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 116010289201200) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 8560036937906308562980) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 10805682313) (lf 6443040808) (lf 10805682313) (lf 10805682313)) (node (lf 1369121227842879528) (lf 950367286131720252) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1663131) (lf 7231925414389403238448) (lf 1663131) (lf 1663131)) (lf 3506497)) (node (node (lf 14563877013) (lf 12080185396) (lf 14563877013) (lf 14563877013)) (node (lf 105015642742935) (lf 6936615359831718608908) (lf 105015642742935) (lf 105015642742935)) (lf 16577781927) (lf 1144021517937393688)) (node (node (lf 127005875298439) (lf 14227865684) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148527) (lf 6125057704176870785044) (lf 34638576148527) (lf 34638576148527)) (lf 13724918087124272185396) (lf 10200776728))) (node (node (node (lf 9740205152083657170948) (lf 6862999530218191224862) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637904994347) (lf 1004407181514620964) (lf 34637904994347) (lf 34637904994347)) (node (lf 581655) (lf 8560090981101837107236) (lf 581655) (lf 581655)) (lf 3375389)) (node (node (lf 12013723795) (lf 98967589650476) (lf 12013723795) (lf 12013723795)) (node (lf 102816485367955) (lf 6124949611188743929864) (lf 102816485367955) (lf 102816485367955)) (node (lf 1585320401457348696) (lf 8781496953679609561138) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375445)) (node (node (lf 10478164998020038606868) (lf 1144014369366474806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 8560027917512914272268) (lf 34638576115755) (lf 34638576115755)) (lf 16040960235) (lf 819750800632234030)) (node (node (lf 1400875) (lf 1004399483054063624) (lf 1400875) (lf 1400875)) (node (lf 105015642808479) (lf 6936777493816350752788) (lf 105015642808479) (lf 105015642808479)) (lf 7986896951) (lf 10201071640)))) (node (node (node (node (lf 1204363) (lf 4295295004) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 1044957718492545036) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681079912863791333380) (lf 846770199171924010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056315)) (node (node (lf 42334217805837) (lf 11543085096) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 950362886877184042) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973385241) (lf 9002803832771928522790) (lf 5973385241) (lf 5973385241)) (lf 3162411)) (node (node (lf 954862087049461892) (lf 102266258800686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170901) (lf 6936714436824497684488) (lf 12148170901) (lf 12148170901)) (lf 7047258181) (lf 3178861)) (node (node (lf 1351843) (lf 136351925076026) (lf 1351843) (lf 1351843)) (node (lf 9224227823600260169882) (lf 9002857861673805905932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943791) (lf 13086851136))) (node (node (node (lf 10000343173) (lf 12482723868) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 950352989795991572) (lf 59927477723173) (lf 59927477723173)) (node (lf 128656485138570) (lf 855787294031331388) (lf 128656485138570) (lf 128656485138570)) (lf 1148555360443547838)) (node (node (lf 96217938911367) (lf 102259816349736) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 1004407182319927344) (lf 131404458745999) (lf 131404458745999)) (node (lf 1007643) (lf 8560081977201117233194) (lf 1007643) (lf 1007643)) (lf 3424567)) (node (node (lf 1253401) (lf 1144009971320225838) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 8781442887394336833544) (lf 34638307680295) (lf 34638307680295)) (lf 16443547813) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 786504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12685050028) (lf 8560136005003482988558) (lf 12685050028) (lf 12685050028)) (lf 1908913) (lf 1144030866671910996))) (node (node (node (lf 11208302727) (lf 86867861372958) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 122608298491966) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 6936741473815424745508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178765)) (node (node (lf 1319053) (lf 622632) (lf 1319053) (lf 1319053)) (node (lf 11879702701) (lf 1004410481794383934) (lf 11879702701) (lf 11879702701)) (node (lf 6510321741) (lf 7231970450385677025328) (lf 6510321741) (lf 6510321741)) (lf 3260741)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711606425) (lf 765699906978791436) (lf 16711606425) (lf 16711606425)) (lf 13282196222757368004680) (lf 107212987498526)) (node (node (lf 1035927981061849222) (lf 16643981408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216705583) (lf 7231862348601457147924) (lf 69823216705583) (lf 69823216705583)) (lf 136905641320629) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 819742000042917918) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1071979317867429924) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827033) (lf 8560136017098110894116) (lf 1827033) (lf 1827033)) (lf 3522845)) (node (node (lf 29139004497941) (lf 11543248940) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273753084066) (lf 6272532570977943535624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942183) (lf 8560145037491505184828) (lf 942183) (lf 942183)) (lf 3539285)) (node (node (lf 10551960982613777399830) (lf 12214452278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 6494001588452941152268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846282987) (lf 1144021519413788718)) (node (node (lf 90068884478223274941366282) (lf 1062972116733624328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 860289795624386718) (lf 747687708834709540) (lf 860289795624386718) (lf 860289795624386718)) (lf 16712130791) (lf 10201169944))))))
set_option maxRecDepth 524288 in
private def p22576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a33fc6db0cfd387603784e5020205046de8dc09c371b4420946a7815e1a9a39dc5b30b6e326235ac73b0d6938666f680ff0cf619cc0a04e179a5a125270ac62507b637726bfc4f507f635fa22ec44d08b936660808d989b8b19e436946a79b8a104a14ec72f0d4e0a7237dc4e50df5384e08286fa9c2304140bb4e0f86220c2c0bb4e0d8d0a374c1a34e0b824a050a1f7c4f307dd023627883e301193686248815e8ddb1d243764147834636820a0c14708ea05026fcc3e51bf1382630e8dcb1b25381e35d86d09c0b12fc25a81769c0719cc36a447388ea11cc1a34e01859e0f2c2094dff8bfe15a430e4dfd886a12526fdcc8d17660a4c64e4ddf89e617f431f46f38a22009235fc49f1bbd12ee27786c30d7e1c4c39f86f30e96112425d86349bf307141a34df78e5e1a9a6fac10102ed37ce6de81429be3045408780249bdf13d409c816b032137b60b183a901fe05da6f5c10509ca174c37d4d9f89ea367a6f4c32b06d9379e03d8079004937960b283451bc70df435ec6bd0d8f1d143634701889a107422d46bb8e921aea2d3c5a71bc111ee3a4870108f5378630186070a2d1b6636d86d88de31cbc3784ddf8202050a68bc5f51a2d377617383969bb713d41fa8d189bb3114c26d4089811200926ebc535037513de25084f68d171b6c3454dd58d0a0d146e9c73f0d7d374638686738e7e19ca6d4c5ff0bf6145a399c73b0e65369e275816509ee1c243a4812507ba369a340cda90d01373e25284eb02ca347c0bf4dcd8c52189c28b4dcb88a6189c2e74dc989d613da69cc44f1a71371e1498ce488d7113c2354dc58dae363c0c04467889e119a388c7130e21370e07a82fc9b83058c1d381769b7f05dc6dec6790ce136260b081251b1205fa68fcd1f028536ee09286f89b7313cc1fe85a50c85364e2b58d928b53169c2d485168bbf177c2f285169b6f040437dc44d0df536d629885ee9b670b9c34483970e261b2a6d8c2e719e936be17983989b5b16746d5c5a10a2d36a63a487089b4f1a040bf416982d202cc0c44d99893e11346cc4da58e22368e38986d69b4315f410a47478e921d1a6cfc3ed027234626c0c1d306b10fbe1f78d808df313c41e3816502fd1b9621d86f90e8a1b926cec2e706f9366e19683be9b33117c0a18d978df21d1433846fb88be1bec39f867b02ed36562a5863c9b2717f427985690a2e18a42ce863c9b23113c2f1857f0a2d363e38986888cf31d1433c4d8d8d021d243684d8b82c2346c6c4c1771b0f1a043a486769b0b04b468c4d83894a13da0d6c03b03591a6603986990e82195a2abc5590aae12526c0c62b1aff182431f4d758a3a183c2b04d2d83421564696473983421ce41a984950ab235d239cc1a103b60d942ff873885ab103c16a4d7d8cea1a32350c6a10e861aac16c4d4b8a6615b21bbc19706ee08a46a54d559aaa1a3a6bdc09309b535e629e85ea9aef15d4149808503fd228e02c828b032e228c0e784f909fa06ac6b88d769147065c34c869b0e821d0c34686a1035613ec6bb48a19146228417988a49aef021414581fe9aeb01ac0ee458f89fa163a6b9c21b077d35c634f868c8dc31c1c3704d6f9aa21a326b6c6330b35108620a84590841359613c80851ac9344e2ba8d129ad7065c2958315035535a62b7858c9acf02040504d65832e08740fd4d638b22145a696c06b03bd1ce62ac84948ca70134696464f8ca61ce20b7c16f02da0092006c64f00191cde14282d48a0314042c64423882a14a422c84228d670ca46ac46758e821aca32ac6550ce9042e2ed810b0ca3194439b4d618a061c7c3a08716885f105c2174d5f80d612526aec6df0e6b1cac39a4d5b8b1a0b546aa87209ab3067c02382610371355e03281dc9aab1d0c3554d5383b2076c00b850d04311c9e32987269aa31d0434c4d4f833e013c2a081be8e33140c32987189a9b106403385530869352e2b881fc9a931a643a086a89a8f020c11081fa9a8b1a6c6a1c7430d4134d60cf829f1a8206f428285071a693506007801103ba143410a4d3f8bb21acc3a087309a7b03b4175465f8d3e197a69dc417009e1504215442d882e013c2a0842c9a7312b4236466d82121946328866c9a6f1cc434fc7410d3d34d60ee80170429198e383866296a317241814b3f833e013c2a081bc96771c8c348c73b0d212cde293803703612cce07a85c907120c0a595c7490d012c8e02b8547039d2c165828b2316760a4459f4b2384f609dc5a84b05965e2cdc1428b3296032c045928b2f04fa2cca580cb01165609dc5934b01851209d459d4aff96022bfc599827916092bfe141827715fd2c0659d8b01051e2cba590c08f0afa0862586c5550aee16aa583c1eb03c62c82561cac3161a0c345914ac386220c3c5834ac195862b0424a4a199432286c24a4d3389e6101c53b462f8c5e18b428b4d319a3a0644697c169004934b620b84650a7a10ba2bfc5810afe136a2b3c7450df115962b384f90ac934ae270817509ee34a633c87450e15349e21e84428c7313cc24a863909b5349631586409a4718ac2e683029a43160c10c4d1f8d021d24337439782c60ea41be4395872e13641ca4d1d8266059c0c84d1b89e2058468a4d1982d6062a68bc2e7068934561e6808d825205fa044c089011a136a689c19b05220dcc0fe4d1181ea0c02687c1970359) (ReplayFast.packedGroup 6 0xbfc2e685cb0c7d013602681169d7b131c264839a9d77080c1354eb98b4a190c32084830c0e131c234846b0a7a37322bdc57b0835389e13f8c18831b01140248468826704cc0c64d2f83f232e20c6ce270266063c0c681371a5d02e66f08642816b02d405c80249d2b011c74a45a78c7e169c3204eb78ac63ad638386968be3107421984dd0be13ace0b5818c9d433acc750830d0612301a759cbcb18760c4c602413382ce04cc0c54e3d82ce38f2758c2810c693abe2908e409d5b196c38d4eab81fe13846f9cdf31bd93a8e21e84489a2f345c7518e569d53080c1ca416d82da0c02440c1271101347e080849f02c2347a6f1c2e707b2378c68b4ea7824e04944084d278176063a374c5a50b8117c669385f10dd21b9c21cc60f0871366627281271b313a960b08e209a2f04a468b4ea39b1e1b0a750cbcd060e2f1268bc3d91a2d347e0948d1f1c71247648e864712413a6e74d8ea31d4232e411e8b849d4708741198231170d3a86112822717153a6e74d8c6916e608ac62e4e9b9d362dc411b8c5e9d3f087411a823119953a76112822919c53a6e110821f16e903c6078813c9c6b003c71a4e999d323a6c1f483df10f53a6e43583e112213a6674b83db07ce21b274bc3e307ae0f944464e91824a347c7104e8f809a10ba2a6c54f0a9a12523fcc499093e126c3fc4e8d9d223a341858e8e9d2b14ec13281c0881313d427984088287049c0a14e9198923a4461e4e93883a1172440c12511013a461838c0e9d1f0c546024e8d98760c3c6034e8b84aa051a744c20307353a1e10585168d7b049c17383db0bf2385435e83449a87350c3554e858b4a190a741c0ff028504863408e7a82370484009811a9d03022c10a4e7f9b5a18f273ec5a51a4539ee26e8dc89cf3152c6e64e778926064273acdcd0c7939ce2bb85169ce318ac1cc4e6f8a7210aa345c63d0c7e165c1e0868b089539b60b0817e9cd710d424a45f189c6349c2f8845a8d171bd434581809cd32cac0c04e678a1e17aa732c5c70bd5398e31586449cc305840bb44458bf611ba214c049085102fe2198444817b02f405f80249cbf1a046e44e5d8bfa18f2387c6f10e1d396e22e85671cb31c2c6e44e5787b2059471c4e5587f6062a372c41d09c61b9422e4e53809210aa728c3f51c99393e00c81169c9b18ac31f4e4b8c7e18f41e0859703061124724c6f10d0d181630282f508dd391e0b581909c8b007c08b457f8afe106a721c433088d04ee0218428826b04ec09a45f18dd61bf22f6c5f10a1217b2720cd0f1aaa0b6a71fc43d088d38f609980fa8cab139c08086549c2735f41774df98a6610aa6dbc00d0cd1369e02785410381111621e84449b2313846e14d8988ce11ac08a842a9adb119c6a9c04d0855195620e845d0dfe195435f4d47824e1afa6a0c4e51b861c3469ec6730d7d34ce339870d1b8534c603e8d2b807e010c2344b378276018424a4135826a0092599c5dd1b212c8e2728e12960f13c46c4474989ca36da3a2c4f51a6113ae2758d2a8e8717e46fc4741894a369a39fc5451ad91cf627a8d3289ef13ac27b41ad8a5a06b2397c1a31aa51cb60f48b068e570c8c599419d833a34f2394c1ed16451c860cd8d468e27068c6a0441f832e2cda0c0c4f10301072e0cc81ca85df067417742ed833a0bb2178c19d05e10bae0ce82ea839f06640e741cd833207320ffc19b03fd07ee0cd81fa8403066c10041fd833607f220ac415083d06ae0cb81aa8363065c0d8444789da111a22fc44d08bd116e226845a830713c40c1463589de18d2225c4ed089511162768444889313b422441af832e06ba0d4c197035119f6389867c8d1f1d0c347471d8e861c82375c72f0dd51c5e39f873c8e071d1438146c58e921b12367c6cf0e591c1e367871c8dc71b3c371465b8e0e196a335c72b0cd5140e3a08502801b1d0400647058e821ca2333c7410ccd140e38b850289831c1426047038e06130271dc54703a306640e84e39825205fe278817e9b8712946e44d1589e234526cac4f31b2936160d28dc29aef13d46c244238072108a6abc19b1aed34960d08d569643068c5904b51834a2d42691c4f31a4934860d28d228b9f068c69041c1833e07020dfc19f037d109e20b842688df114c2e740fb88aa03ea0ddc19f037506f60cf81bc8373067c0dc41df8342077a0f0c1a103c108460d1821083bb06840ee41db8342076a0ecc1a103b111b6227846e88d3113c234443f889e11b220dc41b087d10a620b84288857105c2154435883210d210cc1a30431084e0d18212842f068c10b421583460852322c4f30c8918f6279863c8c8313cc3204303834a0c0a180c1a506010bf60d282fc85ff069417f4d11834a34420c7c4f5031d062627a81889a3313d468c418b89ea062a0c6c4f5031918fe279863e8c8713cc3214def87da37ba6e5c6031b9534d61228d349a3b13d468e4e378256057a0c8c4f5032138d600c811c9c67049c6c1c4a509d605146e88d829b9f04946e74e3182d20092717c127068d36563038d949c5b2bec5c081ed173138ae2fe8db882d313d40b44e2985ce3282713c0b3016e0092712c12d1bb536fe6df81409c470cac1b14e2189e204940bf4e1f89ca04046e04dd7833e375a6e2c67302891b9e39f86e69b4712a40a246898d12368c20946db9b8a104a353c2cf09da)) (q (ReplayFast.packedGroup 6 0xdbc139830504fe09f4519838f14623c440e8800905d5290627a8a2580b6030250bc1ab142e149c56c48b584360b5a15fc0d714cd000e0ce8a0b057e000c45a4a17832e06b40d481ab1ad600dc290885b8a4e216a001c00304e60a04143828509e613d450b8a29146628761a78406942f03141a18a5080070c1410d800305ad22d61828a0b033a22d415f4a058aea07fa45ac00304360b5c27a827304f60a0414384fb950a28b4232c065010e0302001c19704361ab435486910d3e06b40d481ab000600b401b851909f61484295852710b60954232827b03fd11965548a41156e1194747485b94962baa15fc19d1416086c15f46538352216c0d542bf942e0c1415f8652915b09cc1408287141a0d0c50142bf90b60afc0d4485b8a5628942908a1f0a5a2874016803713ce3c545024653942e0c140d582bf8d1e1aac20882da833b0b8c0ce424980b20a5c785419d8492282c454821b060a13d45098abd157e06741358a9b0ca61a346a8869f054216bc5648d57145e021c060806500a62a1c1468f0a85430a8456482bb057e2a1c4518a2e854309cc2ba8d5703fe28bc00382b91e162a1a0cec249157e284c505821b060a0954563852703561a346a8819d04e60acc15682b5145e2a1c56480591e1506761828ac70a4e06ac3468675157e13cc27a8407080a0cf41b7838f157606741768a450b860ccc5654249899a132c1e0824907360e6410182f309e60a8442d88ad07d20f444bb48ad90b613cc27a888507a621f242dc4f309ea0f941f183cb11250a8627984f50542216c43a83cf10dd216e1f383cd12550a8627984f5123221ac1ea89128493282c18288ad116a092412f868d1aa2216c5748273053e0a845068a0300b2072a574c4f315d2344c789892107a2264a789cd1315d20f541f4891a9a272ba427984f5111a21b41e9888695d313cc27a8ae91a260f7c1e4886e9a2713cc57484f510ea0f144494ae987c20f1c1ee892a923b0f6449048b5915a282c10d830514260954563852703561a346a8891d15d22a1c579885b867a216c27984f507b60f6445a4af384e607340e5854900b22b2415b8a2e95d3086c1828255158e149c0d5868d1aa2247434b872705622b2410d8d68916b0f0c449485b89e613d442d88b51189247604585cf159224745438343145e0a64452491d89ea152414a81cf00a601640608a2e915b282c454821b060a13cc1718abd04d62a6c1b986530d1a1a5c6a8869f0e0e344c56485ad0aee2b1429088ad161a16ac54385430ac20a2448e48ad84e607f40fd84fd000e02140e78a2f057a2a1a329c19709161234247847f035a06a46b58ac1006e2b2c3298a44914b13cc27a88a5115a0f8442c425f832e086c0d681a9035600b401b85210a56149c7898a4b04be28744f38a051e2a289245ec8bd10b60f544624a4b93fe292c5798ae91e2b11947744f1395d6097c50f4eff89e613d42078efe9e1715240e74e9989e613d474c4a0b91523c2c5054f0d880629da785c0df14993c1e27a819514993bfe5268a7708063be61ad819491cb13cc2c185550b55152e27985830a9616aa454cf0b1df20934454836f09161234279848f09ea11fc4728f0707c23bee2028a1891cb086c77c824d1dfe22a4783848b091a123c23f83e114320acc15682b51406283451180591e2522fe04785ce91533be41268efb09ea22fc470885f1182080c78a88a8917f3be477f824d1df6086c45f82031e0e13cc78688e5115a3c5605780d314053c4627984f5067a101a45fc0e513ce22fc27a885b01a6280c02a80af114a3c4415682b5141a288c789c5490b1d3c4627988c509ea216c50d83d5117922d61f388b482eb058427081749e1f13d4782c15903293be61948f05142e284426684cb063a0e7477c8a149e1313342658f089e1b192c4684f0b89e623ca73dc4991cf53c26179839c9e0f13d44304f0581be3bea781c5630d3b1c1c34e4f0189ea065277fc245049a284a155c48b091a13cc24784f508fe284c5118a190556101277dca07049a098477d4efd8aaa349277dca5d14aa1334265831d14b60e7477cc37511853bde01981a8868713d41a1447984e613d413b8283156628dc1a1c08f00ca03021a0c34308f20d020a4c4b100f903c60a480f09deb023c15782149de700b46874eb78a8a3ada778c0831a853ade2908eb71ddf00cc6874d438aea09ec16b8d4303fd352602c8d489ddb0adc10a4d498a8e163e13f82d71a92073a27cc4f90b1d1976371865c86af124c31e863f0aaa0aec1ab81e09dd717241804ee98a66010c2174ee780ca3b0a340c47108ee3724340817e9dcb12bc03d811102bd3b8e5c58c690482338a770c2130432022c1384c51808637e258ec24d008e02aa58ccb1d03e207ac0fa8b18963b2c740f981e7164d2c766288b1c972731cc11e8b929d03160c7404edf9dbe31fc5cc823319c13b7e76f8b8f04622dda76fc23d046e31b276ec03f00f93b6e0f381eb18d13b6600d801d1bc13b5e29d81bc9dab0ac40ed412189320482769c53f0375396633c8e589da3160c1094bd184522f42628c1ed18a13b3e0938eab894a3aaa766c01f023d36fe27080ff1b7d3b2e29d81ba9d93011408f44b3889212cc6e44ec78c82190c3038dcc9d8b012c02784689d87078430385550c893b0629b85ea809b119c026846a9d7f) (q (ReplayFast.packedGroup 6 0x86c18281a700663bdc34a865b00a6038c0ce82e304da162c0e582ab145d067617180e3060a086c0018ef70d1e1aac0d383b7013209b4128819d035509460698a5881c7014c182821b00063bdc34a865b0d1a199c6a88033076e091c0718251052a2b2414c8a87055628bc1578342855713d402a8071027e065452c429980ae3c2a14ac4f309ea0a5455f82b508090a5612884f3114a0adc1588a2f150e020402a80b115e60f9c1e6825f87b2264a128c4f309ea09cc2028abf1d2e083456485830b5623942a18a17150d08361398299052a28bc1a18a8681c70c1410d80031dee1a3c35583b709e613d416a8273080a09cc16d8a1b00fe2b942e7854b11ca023c5708a8f1a9228ca03fc273050e0a045198343151d014e182821b00063bdc34786ab034e0edc04c82510b16097c07182ab04da014c106807f01020b5c27984f504e6101452085cf14660a1451b40538d1e1aac15f805305aa27e413982850b9e280216ac68f0d5622d2029c21b00a50afe27984f5011e08144f4840505aa27e2106c0030132069c128858b00660c1410d8ef70d2a198c1db825f01c609b4155868f0d560afc0518441041a0dda16ac28305a908361db84f509e60814202821b05ae0a0c1068ade86ef023c51a820d98a2083215fc3051dee1a3c35584f309ea0b5c13980cf080a173c16d8a1b14660a1c57242ab80060c1412883b704be038c4fb80e514b108362798011041a081421585050b561702071c24713ea038c52a425f8b16086c77b868d0d3e069c04c84f309ea07dc2b8808304da07fc1008273080a097c50d82a187ba0f7c449425f84e627e40668a3311460a4c5478ae500be15540ee42518396094456389ff01c62992128c1cb09ea09744fb8f0514b1072e182821b00063bdc34786ab034e0edc04c82cb033a06ac136868f0d56086c0e58af105ae13cc27a8273080a2394571827d1525072e10d84f309ea0b5c1398285080a2b8a0d5c21b09e613d412981ab15660b5c1398285080a2a920d5c2d709e613d41398405161a2a9413e8a84833b0c1410d80031dee1a3c355819d055602640d382cb03ee09b4041821b1dee1a3c3558d4309e62b9416b827304ea2c34547419d80060c1410d8ef70d1e1aac1db805389e613d41bb400384360c145058003076e0674029825b04ce09440d5868d1aa21a7c0e5825f15360a8455f425f8436099c0d5868f0d56094445441cb860a06ac34786ab03960b5c12f41ab832e06b40d481ab006e1484295885a84bf27dc5638a9b0186149c2b88a2f035635c415f41cb89f627dc54d80c3051e28ba029c21b13ce097c50986530d1e1aac0e58a11116a22b40298a228397284c10d848b091a13cc24784f508fe072a1bbc40504e60b5a155c27705ad097e10d824704be0974508868d14421a7c2b882ab057e033450142bf851e02140ff42ab8596086c245848d09e6123c27a847f0555067600183b71416086c182848b091a13cc24784f508fe00b40d4868d0d3e067415f8a13048e28441bb82ab94320aac2028d570552280a1bbc2bf00060674509825d1442091c5088a0b04360ddc147846514050dde182802d03521a3434f837706362852232c27305120a445068efd14450afe0ce83051416086c01681a90d1a1a7c6a88003076e13d412d826704a22b1c54d82a1157e0afc1478273051228bc2328a86857f0c1401681a90d1a1a7c1bb831b15750a8627984f5054210120cec3051416086c01681a90d1e1aac00183b7033a0afc454c4fb05ad0b5610d82d489f713cc27a8273080a22a413b828304fa13ea50dc4f309ea0f4c1e883c5111922a613984f5154a09e413a8a3308ca2a3a15fc21b09161234279848f09ea11fc50881cb85ae09cc13b8efa833b086c128819d144622b416b419d85ae014e27984f504e623942028a0d04fa286a001c21b033a000c0298305141600b40d4868d1aa21a3c35588a90d3e072c16b827309e613d415f858311ca16ac2a182db05d60d54203833d142e10445464a1780ae074227ec4f30c920dd632689e286ab104456a42eb89e613d41e983d110c50afe10d819d0006014c1828a0b005a06a434786ab05ae09cc56d82db09e613d42058a6715ca3be420341cb8596065c10d826b04d20afc1aa82eb0b5e13cc27a8adb152a015c0e581cf067a13f40fe836f06e6100c57242eb89ea0bac043806501820af415c82d315b6102c57242eb89e613d42d78adb05d628da1aac4f315422acc2d68aad0e522a1458682bb154a102c16942bf89ea09cc1aa8087018201940628a5104ea2952029c003033a0b2c454805304d60afc134435584e613cc1aa8b0d06ea28b413a8a2886eb09e413f8a8486ab2acc13c8a36857f16bc15f8a0085d735941b7837506e62b4c57283550805014e001819d1416086c18282eb04aa288c4f385ad143e14840d5868d1aa2285c0298a0d05622392029c4f50a8e073c02980591406023c15b80c0942f13cc27a8273161a283413f8a03011e2892175c003033a0b2c50588a904360c14138808b142e1a3434b868f1aa219d439386ab116a09cc1758a01148228dc13f8283152a2b9427984f514390bae139808b11ca0bac4f8827f13d203144f542eb84e6173c1b7858309e616ac2a188e5060a29041758a2915260a0c2938a8f071e2a24518850105d928c61398f1085d7) (ReplayFast.packedGroup 6 0x216a142c5ad04fa0b14141c55103bd09f602f805b0589097e03f8005099a132c1e08e89078201fc27a80b104be0d6c0ca829484bf13d4448825f07c2264212fc4f3136901fe00283b700fe0b7c12f827d016213cc261847f06560cb41ad846b05060a144da428389ea204c44782830fb50a161f0883b131e1fc4141c101147109f615480b084bf02c427a8ef9081e2962058c4f309ea0b5413e80b104be224a13ec2d509e613d443e897707c225b203fc07f076e13d4279825b90c6100a03fc07f065229da03fc00504e6000c10d830506560c6c1968a49159a2b9c01b85c301da14ac0d8868d0d3e19d4177833d00fe2afc0f881e303de2b8454789f9048f1544040c05f03bd01fe10d848b091a123c23f824704b609745528a1915c6020c029c57103fd001627a84f3000a0edc202800304360c14194832b06360cb4029835514ee2b9c5248acd0a5600dc2e181b10d261cd449484fd0ba9014e27a84f3080a014c19e807f14ee2b9c5248acd0a5600dc2e180ed1c2606c203fc4f5068601fc1f483df110d01fe27984f511260f744c9405389ea13cc20280531d2e3a641a1897680a729dc5738a49159a14ac01b85c301da06c4346867505de0714547885903b21cbc5728065154a0a4c5194005800613cc27a807f10c6014c00281db03b202042a8805f080e199a002c005063a014c431807f000613cc27a8407099a132c1cc827d151e07ac140827515c22b942a58aa484fb13cc27a827d1d2e3a645468a8906e225ca040c28510b211e2029c863000a01fc0018053099a132c261847f063a0cc4197846b01020e6419b8a8f15ce29240f481eb13f22b847748adf08b224e2040c4f309ea101a029c4f309ea076c0ec855100be0c7420384cd09960e6419b8666800b01fc165800300a60204176828306ba0b4c0f18005082213cc15f42d3800601fc165828306ba02041ed82ed00a613cc54a82d308220afe492892b0c8e249a141c00300fe0b2c04082ed00a6086c27984f50506078c54a8407151e102c15f42d3850e09ec51486b515090afe18284cd09962a3c142833706de0e641da8321063e1b3454b8a3d0d2214ac01b81b08507000c03f808105960bb453584f309ea101c329873c810302040ed81d90aa2017c1418a7b054307d44f7428383e207bc15f4081869e0c8c1508a7703e207bc570828313f101fe00184cd099613cc27a82e3157a22842038abf06e60a841cc831d00a62b2403f837705a60202450c35b05c621d67808a5890df101c431c35d10b713cc42d84fd13ca192c4ef485b89e626d44d88647136513ee5288a4d03ca27aa150c4f309ea0d0c27d82a1010121662aa81da904b251449e864712811ad60478a408d5f01940ec466793f207d45704653881609f40404373957e13342658a9b07360dcc27dc4fb0687286c1a144fb89e613d4040888707d2264a232c3db150e27dc0f28a7087b70f6c0f181e913dd0f6e4f881ef14d5020627984f512560204191837786ee21bc1e7886a86ef0f541f3891286ab02041a1c4f309ea0d0c49083d510d90d0e27984f5078e0f2443a433789e613d474c8875123a2462191c4cd099636ba176ca75157a078c54642518aa20942175c05f03b90afe0ed81d90aa2017c4fe42ab80be0762141c05f033b15440ee405380a609ac2a588e50011014e27985ad161a0026004805314d607c4548405383d6078c53d400994e22b140f38a86800b29ac1408a7e8007014c00284cd0996000c1e08e8900d9000e02982dd00a600240ce80050006026427984f504d2080c141834908050a0e15f88d080a72344004819d000a000c04c830505c609a414182ab09ea0bac0298859079a2282141c4f309ea0e3c202420d850601fe03f8285041901fe03f8abe850728dc57282831591002600488d0835712844d34009800a1334265800903560e6417182ab05ab13d416a82db87aa0f3c1e4887a85ab13cc27a82d512e60f1c44242d589e613d41e183cd11190b4e43a83cd12310afe00282ab86aa2afa004c009055313d477c40098012296a0d5c4cd099613cc27a8403080e080c1ce4009860a086c001819d149a3bdc34a865b0d261cd434686750066001452e82a9066629a429585c303560e9c17882ed0baa002419e860d06d604fc0a9807113d50aa651c81730355067600284cd099613cc27a819d11a20c741ce8399048a080c203835b032a29742088a58852b297452c840b14bd09460ee81cb803a145a0cec8d1000a06740e584f503560e9c77c8a5c83970674036800509e613d42018ad5074e06ae27988210c9620920cec4f301c7230432588c480db13cc27a88bd09e613d4029885d07c2234a029c4f309ea014a002c3290009014e1e383c910c5001602983b7000a01b45388eff11a102c61f383db110d020627984f5123621bc1f0892a80db01b453b82dd11a2286c452406d89e613d41548404800b014c194800501d22932002c00300a60ca45138081076e086c18284f309ea29c4036819d000200140188a3b1dfe0cdc19182d3150229cc35686a90b861ad433382ef05e202c419e83d91e1901b6036805309ea27bc7828a4c80db014c1db821b01c601b432d86af065229c40ce8eff05a5067627984f504e60a0c2028a7681c7014c1948a2680db01b4001809909ea0154038813f032a03aa029c0030132)))) (q (q (ReplayFast.packedGroup 6 0x165c1e084b3030212dc25e8dc90e1e1122522c4df1b91290628b862f1bb128f625b8dc889671a1c59586f10e1212ca044c489025e022251dc2dd1d7528e66e58dac946f0fac6c0445f8202117a509c3ab142511b669d846c8aff15fc31f48d3919a191c4694a358452307a519c04b023d28c615980c304d128be1208c3492230f3448848e987d623a2508c1a503420d6216dc3d505b50bce1798a10945b058407f8e90853307a414c4a298762284a513c2c7144b01940ef4887910e0092511c63d0c0e36b2510c12907c602340e28e0c943f36f47054a1b8c7e18f42d283fe80b7016c0124a19824a04a43f74a1790a2212420e884c942b0b3c16888f48a07140c3984a1389ce027c0bc491187a224422f0c5e108dd1ade1f98a0c8cdb03b4015866d0d6d28461f58a0d876e3aa2322c5a50c89282e1d7883e940f39a43684a0388d235e423546fb840609b237ac67f0de9174e24e85d302c204141d786fa88b7107424e84e308b524d62d28934884f14e42134a01838a24f22c3c587083527fe243863c93fb0fcc73e49f9840e1622322c60907f219124fbc60907f23a124fac6090c7927c61ea83cd130d1a6603f80570d3127be2838593043209b24f5c04711f927a62828e6693cf16bc31e49a7865e264e02581be931f0acc59041c1809607024b6c0f5060524ae1f7899c924f07640ed80690aad2476695842a842f15f410b431f81ea0c7c18044798a7606fa12cc53f04b211e248dc6090c8511fe23f84da920310f472541c18a76070247ec53f037d23a610182c691cb080c161432187ba0c82462c6c506fd22f629c8e8e916b14fc2f5488d83f20dfa16dc3cd078e25ca03ac2db00ea2232456ce49088d22a61d183a511ed229663787f11981228e4a885d3135d228620c84510929224e05380a90049221e257810d1c6d221623e848902bd21d609580fa90cb337c673845917dd01de2408da080eb0f1c432400180ea000403b486f87e234620c7c13907ee063a434c4e31d2521961e183c9110909460d0825090c707ac6a4485b82ca378a409c1271d051b9624d86e485db068417647f1843a3a723e7c4e11cc11ad627986b48f43155476a435780d20d5a078c05d01e11d260458b1c8e7b01040dc41ad827239520cbc19703591cae0d2872a8e5b126426e8e5a8c0f0be46e5457f8c0e180c6e68dad0c81024626d80910afd1ca60b581888de710f472146cd8f4e19343e546b588a2106425885fd0929167e58c859f0e5a315c0f78b2c8ccf0e4426d46539dc209aa2a5c6090a9517c62f8864d0c961f3a2f8c7a10c8e1ea22cfcb19167a31b40f28c988b1f12b4234454b8262125227ec3a902c605da27dcd911a5237b2090c12102fd129e1d784a6897f0fd40ca44a7820a13946c5448f97960c3c5e24465876e080c0da826886f70fcc726437986f612fc1bc440d893e1d221ccc08f0b063bb2024c0490a7210ba19bc5a30b3e145a060c00f00220302071c2110426004407142d581163a2a169c46f0a2d0a562c48516836301642c7407f83321ca2036c33700da01fc0d8800301b2037452889eb09f607b42458a6280db0cdc0d8807f00da0a5406c80dd073229344f581f314c6154443181da852b133426582a5053e0e6c18d839e80ff0cdc42d836110ea216c1ae8361052a0e64780807f05a50a8615082d4880b143410a439980da06c400184cd09960ca4023831d037a0e641ce850701160ab410a42958362000c42d8337052a122c23280db03610a56246847f0c3a0cc4004425b9d6a1582036c4f509e6096c036829514bd0f860238ed681c7141c0de406d881a01b420281b100062b541f082d1157a037452e406d880a01b456a800309e6227c1d280e2891714d423cc0470379101600183bc87c313cc27a83e110d20f1c47e43e187aa0f2443243db85720ed61a783778aa2076a1b9c5c305e106c60d8829589ea0a540ca43559212192c48643438c9623a219bc4f3064723ac32588f28643059471042a9894e17c2142c535008206f20d8ca070642123423f81b1050a0ca41968a4d04822994154885a850b000c261847f14ba08f41d88a4d065e0cc459f8a3908d629a4530845910a106c627984f5036229742068a5f05c221ba0d8c30509e613d4194832b06360cb45268a3914b629a4019852b036203b42e1868d0cea0bbc178833d06de0f0c1424321940e0c1427984f514b210442078a5d14be0ca4195831b065a293451c8a5b14d200cc119852b036203b42e1868d0cea0bbc178833d06de100a15fc2211de10aa62dd861c800b11044804003800a0b7c00141cb840e081417681cb03bd0a8615089fd03de29ea150c1f10541097e2aa81de80ff29340f181f114a2091c5314003800601fc12f885b09e613d41ae82858806297a001c07f04be13cc27a800305522afa001c07f04be001400184cb091a13cc27a828503423c041ad81590806199c4fc855103de077c53b801d00ca06d418e833108de145c103859f058d0a1603f825f09e613d414282a98552100a142c003151e07a478789f880ff132c03f84cd000a080c1ce82f7034a3c24001831d04d209ac06f8295057e296414282d393d607bc526428581860a1215fc009057e0b4c16a42ed8a22075401242d594e227dc0f98ac485a73c1c0f781f113f90afe01e805f03be029c379429586c2) (ReplayFast.packedGroup 6 0x7b40e846df967e3084292804704b206e4614830508b2108436f87350bb6170c18e8c1c984b00dc600858b043630d460d8d450472011c5508c1e8e7b00dc600873d183608e460f821b00822a8239ec0371802086c2c5873d01b22f461948b62806f08d4114824118362d7c01b80d9162100de10d858b146a08d411480371aca2f446cd8c2506322b7c34686751ad60c6c60e83731ae30dbc1de4d6b8b1635cc51a437381da0dca6b2c21b0b16359451a4037806e359619583be806f07cc0f280371845352e10d8ed296c7352c5b18b5f045a2daa626cc01181a08b46034c25985208a46264bd197a22f1a51acc25047e28d2612cc25044a31126aec5470d39010e0218e6e9aaf187430085fb06011fee22084590ff5352e6a58c25045631126a5c243045e307a6a4c4590072042e07685c30622042a61acc35047608bc60d4c35984a088461a4d4596c22dac1118b5e911b0e944464343868623c26a1c1ad09b235fa0c7c0bb031d347e1e68d1e960f139408083c7074e2c1a69fcd950ad934f62688e5c9a5717f47044d29896234662fe89690c392586325864912c1253e323894e9a270ec4166841299f3040422e4c798bfa393263ac16b09b5117e272845e98af17f47284c51965639b2615c16b025a064c0c54c0f825a064c3944bf9859e104a456c12d032605a44568de697ef1b6c0bc4be383f2307a084cdb7021116062c0841a8cf734f433d49938a7e264a5eec16b0c560fd41cd469d839e1a742b049119d3609a447f487b83ea310a436c12d031121ae488886d10f60f14435486d87860f2c436454b89e6152a488c3c712212f6e0ef814f0aad2f2e1178c5c9147228c4d940898256022252cc5fd161a16742d08a589753157430e4ba587de2a3c768863c9747103c61f4b3d817e1284387c4df0e1d031e06e80c703111fc659e8e9f0fe232e259ecc691902088c62f4b2d8b6a25a2590c079029e39aa58ec4e51c212c660c98e24961b16cc4b44af382b6053424a4af184ae1cf239cc92706a21ce2575c03f023d2b9e0e28ca495c717d4510470f8e1e372252cc5df0c39295e1e584131b1a2b624b4cd930c4e39724b2c0ff1be5254e3448e388d7304e4349c0bb0321193e2fe86428bb31934325890b1cba2432267c2af0aa2349214ac45108a6133c26882948a5b11644af450188b210846ae85d8883f12141a8831286d30c341888c0e806f16fc01b42ef810615c4100403795c62f2460980370a6a15442b6855114b2295c30686170c3630e4189833d06960d746158d4f062203b42e18c3105de14a422c8d3e806f304c2a88a5914ae2f245718c03006e183430b861b187214ac18c8313067a0d2c61580ed0b860bbc35c864f0ba90c4e69681df00d2125201bcbc9180600dc60985510a5a0da41b58305027e352c2b68c310a3214c42978c39186a11641898c2b063630b411f841f0d261a5c39a87270a02176a189c2e5062514b62a8833d0696352c6158c310a5a30e4298856c8ca325a44a9864d12c914b629680ed061a11642e182ef0d72193c2ed4369979200dc2a881df06d2006409f8d4b0ada30c428485190a620c0461c8c2b06321942571c48309261854573835315c6057c1b54ae78b7e304a572c6cd0f8d0c5e4a0893d0c9a24a218ac315186e389c5d44315862a0a1c14b8c12862b2e941408ba2862730c461c8c2b0ca22f22183c31706262b9418a830717f10c5e5738317190a0c4463a431786120c5c63c4ae797b62f741858be295cb0c4c5fb830f17f90c4e18c8313061a33e2571c353048d0bbe2e182ee95bf14ac18c8037035d2b6e26c819095b302bc0948182915b033c0b381888d0302bc1e881810d0222b2097c12f032602dc0c4465181da11642e181090ca2176a569c34905f9041e0768106864f0c9c68840f785fa361407b815e9097137426f84e110952b3627389c689d70584275465d924e076c2a882a08a3f023c10c44158946138472c87ce87330fd40b58e4d1a46124c1cc81908003147c21b80010cba10520e6c1fb1a8a0732565c47904de06e2564c041158f14d40df4ac5811e084255ec455089e047a54ac5c905fd264e19c899294bb2a5452e4abb812239da55bcec31dce04dc0c84ab3817637ba556c5ef0b1e17aa554c03102e60282552c33111f92a8619481b89537016413f81ce952f017c03e4a95952a2a5c118823317352a5e54a8b91047a3b8a54ac23f048208d45c54a5d952a29745b982431dc5297611c8a5c952b31bc5bc823719012a4e2ab8e6a952317e41a34a8f8b0a084a544c2df066e170208bc0ff160d03ce0798116950f113c22985ee950b16dc31e4a8187de182410c85850c7929fe315863c93d3185c29889e90ad929ee014851b088210dc20a4067871e173a031c06300ce12540ab8e35095a0d9a53ac1011d2128f60808b0693bb26bc32589dc8967060c0c0847514790b6e34384b30de211c4225407585b601d2434c49b10d129ce6ff8dfc839706840e54655893e1952192c32514d717242f74a698c56397214ec29d0d0d1126057844894cf192c3e84a659352192c4e14a639366192c4f243f387e6398a530c5a51cb9297e137847904d1297611d8b7494b714dc2f74a5588aa114c18045038a06175225bc0af096d294638784469497229c05788ca949301bc71944b787a2060a224c63d0c7e)) (q (ReplayFast.packedGroup 6 0x5fc3cb88e918ae1eda224c7670f7605fc3e5844909da1e6c534874f0ebe1e743cf87a90f0e10cc250812907ce17e45228709165611ec25c8e388ebf192c3db87b30f22137c2508dc90e122cac68d875c8e9f29a43a78761024a192c3db87b30ede137c3af4761824a1e743cf84df0ed21d7e0378d828e9f1d7c1af874e8ebf29a4325835f0ead11260bf87bb0b2e1e542248761167a1d7a224c7b10f5612840bf87bb089223a6325879e88931edc47485fd0c5611223d8c7bb0b2e2cf43d847958f2e2cf43ca48e98f2e1efc3db486d85be23a23e9c17f0f351efe2fe837a8f0b1e9c32587d28eab03fc3aa87848f7b13846fa47b5832604b41fe8d268f1b064c693477d817621b2223c43d08661c2438a86ed0db202fc2238287082505fe0bf8ae48ef30b8c14e476d87f635fc09c8ada889311243bc4755882e03f40808a150f7d1cee250808c8d6b397c736417f82fe1e9a2c7c5fd143505fe0bf87c6883319e46e0417f8eda1d9c3b6873b078e0594325841902fe1f4a20cc121024604a435a835f0f2105fe35a812308321144258854b0bfa0f1c1b7841714361ef4263858f0eb603f41d3817e8e771cec3aa476d8c961f4c39d8755025a1ad239dc7c70f6a1cec3ad81230c961db470f86790e1639ea3b6c4f50fa617f445084ad0f791cee3ad8a350f8e1ed4252864b09c21f4c4b287bd0bfa36e420b8511003a12b43c1877d120e179c3c681e108ce18743b684c70aba0b3c0e2873b1cb91ed63b38dbb16561c243e384a5148a1ed251ac55f0eb5285625685e7087d2786257843e921328d462649078c0213d409c88a0920b13442658494920715bc293858d16763bca47dc57d1de913ee27084fa86eb0dd453189e086eb0dd44da477384ae1dca47cc5931ac50c9629f832488b72a9430e4335866a23f221cc43908b51c660cc85490e31140e58f81e918a9117e22f8cf90a52140a47bc3fb02721a4c26c864490df04b40c9886e91eb04b443748a98206382a433c3d5147920a61e88a3c8fc70fec48d435786ae17266af8a9282ff05843e78d8702fd0c9e2e483268ee70cd47694743824e1d0a046c4e102c2397c046455f8cf6387a27fc3e315b10d562fe864f1cf218fa14ec89f09fe0d542fe829d06f6157c47f89f71b72286c30f87728eeb01bc6d147738bfa3a141e08db913ee242447c88670252059472b86830d0a1b1c33987730fc60d844548d9d11ed1dce252814500de240a2afc4ff06aa17f414e837b11f50ee66498bb9051632e214ec3550c6213fc44f829d06ba0d7c1f783b911fe1f8c50a88f511ee23ec1d183c508261b44595832110ce157c6bf813919ba30fc26c85e581a2064214ec4ff053a12c43f1889f053a13fc256890911f2240c48385d989ba292214ec4ff06aa159414e88f48acb13cc42c8d3d124d0a7627f83550bfa227c2b283c10bb229fc1fa88ff0b2e0b3c47c8867120a0714057829d15b117662b284ff06aa17f4279889f11fe0ffc48488f911f607142ec85a10ee60d8c1dc88a90bca23da3b9c7730eea29622ecc8ff11f21dcc3ba84ff06aa176468c86270ba22a841b085e70fc6241c6cc8828954323ec47c88ff077222a447b82ff1c51179654582e71942064c59080f68acb0d5427f88ff0bfa18fc3138c790c9e1dd43b98d931b5a18742f28ebf0772159447b4a758576216251ec161093e29d2503c4a5102525566c78e56921b1b246e983408cfb38540b183a90d9619f458e46e580de0404372490b940e104a39fc4e11c311cf62728a3c8e6b0f0c6d847058bf204a41e683a30c4a0b9c6f246dd974630b22c5cd471b7a387a27fc4ff11fd159647c88fb079622a46d8435586aa23fa2afc90d07f6219a280c4131b4a39ea27fc9090c9a242a210c5e30bba36b2153c66f0ce219cc35d87470cf21b545488e051d62104a12cc1031cf607466e881428337015421b80731d5a159203fc5331ca500de03f81d1045e088c11680370b16086c0cd8c4d167e31020cdc2a70d662cfc5b3407f83a208bc11180370436096403f819b0652375c6ac8b688337300c2df8c0a801b066c0428055001901fe12c81d1045e088c01b821b00fe10dc15383291ab206e40208af4854f157c601428f895e119a03fc25903a208bc111803700fe300c3598b6080ff096439a86b303a2096439a828f04e61494117857104360ca46a581b915e22dbc0258af516b2108436e8d510e0a01fc5ae82a5054e2d9439f8b6c851f08bc10d828f0d660ca40dc8af10376003c57a850503ba2d740f684fe851f08bc359828f16ba151c1458b55019a2bd401781ed0a010a3e1478b650e7a2d5414985b716d91cf61a786ae851f0a24148828f16ba2db477e8b548e6b074411780370abf03845ad4509869e2162280c0570a021c6c32d80728a0314942b144ff8a8e10dc2928f0300fd09662c58037189a2d8c02381d1045a088c616821b0372122c12c8305188631242848bcd0c1e13fc21b80d9162913fe01c85250842140437084ff0e36157a284c21b008e1422210c0390841074601b8c010b16086c0e88c231bae122c5e841d1806e300410d81d10dbf012c284c32f0371074639e8b11006e300410d8b3f184210dc0178c250b162f1c36f8b6316be110453d86dd1aa22a8400983291da606ec614850912aa0c4460e8301067a0d2c60880570a8e) (q (ReplayFast.packedGroup 6 0xc4557845115322a7c11c8057007629b418e8a9d09a2134c1ce8331156a0a74038805b154606d4003819f13e601245558073074e23440f48a830aa20aec14a4073807629b4023879d1bf22a9a038c03b14da113c213899a80b7102c1b88990809327cc2288a9903ea10a446c4031800e00ec1328a6c800f114454c8a9f141e08dc02b803b14da001c00781b30082227c47f89f303ea07a42058aab15062a8c1a78282800f113c22a800702322a7c5078a3f02e6015c01d8a6d089e0c741988a9d0bd22ad2003c45115322a7c507823700ae0c1401d8a6d09a61344244847d027e016c51f803102e60c74198835b153a0e7455a80ed020e170c334866b0cea198432c82f11ace0dc45158aa3009227cc0af818715520ffc00382b900e207a4541405b807629b4197805788aa114c26884d300ae196c1ce4057953e114454c845308aa0c0c54e80571546102c1b8805b00e627cc01d8a6d008e2b1c55584291319016e22a803b14da113c5198a0f153e114c22a8303153a015c5518371147e05cc184883280af114c22a8303153a2a7c2288a99007629b402d8057141e0d3c54180870082012c4f98a3f03d205cc184881a810f114401d8acb14d9015e54e807313e600ec5368e95155e011c19e845115322b1c1a78aab150607d428d842900ae151c7818e3a80b7114c22a8303153a2a7c185845308aa0c0c54e805b141e01cc01d8a6d008e2b1c4f98aab0852255a039ca9f061600ec536844f07c206a46a78ab5147e14b4553405b88a200ec536809900b627cc0208aca80b70264229845506062a7454f8451007629b402d8a83061601cc0258a5f0dbd01ce2288a99153e08dc04c8a3f02e6209c40d8a5f03ea003c1418aaa80b700a454f845308aa0c0c54e830b08a22a640f4803b14da113c02d842d1556151c2288a9903d2015c553843700e6195c5298d51010d016e01d8a6d089e14d434a805b134e2a9c45787bb15691a5601d8d4f14d9196e1808349073517a63ce83da861700ec5368309061628fc4c98ab488a303a4529442788b20f6e2168aa6835301042278455065e054c08e41a7865a016a01dca5301ca00ea02ac0e701b609b201dc03b153216fc555803b153201542db8ab080ab27cc016852103e606a434b87070a8a114201dc9f3059600ec2138aab0b6627cc165803b084e2aac2f48ab0807727cc01681ef03521a5432d82cb0076069c02a8a2b0e6e09b438085af07b51cde39b89f287b72aac4f983db15611cde0f7802d03521a5432d8055019228aa380c03b0436069c507826d0b5e3adc55844278076069c214842704d90f6e01681ef03521a3c355868d1aa200ec10d82990e6e2a0c1ed8aa28bd300b40f781a90d1e1aac3468d510076086c14c8a830aa20b5c13982871a4a28aa14cc2810531109e2278437084e2a9a228c453089e158c2b08d75086e183455a8aa70a7a17a20d4c03b0436343c0d4852b0a420c1455a805b155510a62278428835f113c22a832b15d500ee0d7803b08a2174423e848706ea18746ff85bb0ad616d414a87a314ce1f0a1bac3750f55114601d84d1090e2a120d7c1af0b7a00ea112c32d0e0106be55a829d044a366c54f405b88a6113c6da404982b2294a01dca9908a200ec55a832d0e021d7c557403b95320a741198235141e2abc01d81f103c607bc5558a8313e606842a8824705d6016c024834f058d00ee0d7803a8f77116451f41af860a0c643d98a3e807700ec2958451035e1a3433a83bf06360cac54e8a3f1ae20dca228ca9f04620a720e7c3491dd5021e54d81cf010e28aa024c45308a214bc739403b889e00ec0198aa70092283a214c43708522a9a02ac05500e51ede136829c8f67011455e4087830e09cc1ff405b807a114422a808700b5089611f8225155d11fe23e847e845f087c5cd422b845608bc5c2822d171508be121822f197108ae5c88cc10456338a10ec21d046608ec1108c64843b1ecc5bc821d17111ece111823516e11ec669d899308cd1c0629b8a8686eb18341ba87a90c8e26c224dc49b0e011eae4d987a986ea192c32489de8ccf26a420e89ae8a4f065c2938d0487270e4c333479f82d639c220fc493083d000601780008f3b14a46a4479b893e33e23cbc609174914262088ba280a7088c02942bb857614221b9c31106e50ad60208a9680cf0ad4033458789c22b321f0c0411549099613283e0812b02542c34795855e34942868ef48f2305fc539478d8c56288a3c3c4ab1d21182e0668a308813182c51b41e1881207840348d5e8d6b138435a477f825a3b94099476f94ba09c414e4737881e1cda3b3c2bd1df9149e2938d0e80a709e404280528ec308d411d8b5a8ebf08d414e475d8a4e3bca3abc43f09d11d5615b88be8e9f1d3c60c827b18211d3e1408275184d1b3660a8c2d0502311a289c0af07a206020bfc17f0f8d12e62498e508673119c19c846888f7297444f4449825a1e320bfc17f0c1a1b320e8c161030105fe3e387cb0f76144c288844902fe137c23d87d318ae1ecc25084b90b560744276cd9f01a637ba0e8c4df18ae1ecc25084b90a2200743c881e109da064c6e4875703a21d72276cc5709be1ecc25084b90efe144c0108b3d1b921c2437686f3015a0a4c14b831518220b8c10a44b990de2acc3ab87910eba370c0e8c75503a111ee318878482ff) (ReplayFast.packedGroup 6 0x3fc3c3428b87a20f144454123830218ac125832f059610641458123123e1fcc1e886891d49048e14583630c12060420c8161065e0b2c181862b04960eec30f84d109e60f1c48584130da22cac3628dbb0df20e5c1bf87e702460b941bc863b069e1152145c1810832058419782cb060618ac12583bb0c3e1344279852d06be12c41ff886b124e32944858953082625c448b86d105162312296c62b0a5a267c326899c8a5b0d940988609030210640b0832f05960c0c315824b0776187c26884f3078e242c20986d10d8a0e5c1bf82e506f218ec1a784551282193449e445585160a4c656437986b20de461f4419865e0b2c18181810c56092c1dd8627111621cc1e2841908aa0d7c234c89b0c9a226222ac88b05fe220c1ff8734883318ac44587df01fe226420984e108321b4a211c15b02a20d7c501432f86060604315824b0776189c26884f3084611a4296815b02b205442b1853d10e621841e282cf06122fbc649845519a60ffc197831106be22d4673453d8ac6058c313862b098e0f1c29e865706be0bfc1ff87351175195e47785d31406239a29ec6270c56131c184863b07fe0d7c29e89410ba6280c49c453d859e242c29e8c928ac718ac48f88c311160f4416781610612242c649863b0a7b0a5c672452d88d20c0c0ca446989e6134431583bb04960604181842308d230b460a852d118621843f088eb078e03fc6e7452d859e07a449e891f0e7e1f9a234c52d0c4e18ac2638c2d182a11a40a98b1503d2230c43088ab078e1b3431d8c3e88d32f34082856308d211ac6a7853d1d4217ac2f4c35f05fd158e47382cf127114b60ae84af02ae30b458a8bcd182a04140f488e688471ce41bc8423096212bc0ab83650bda0d2c213cc3b179a0c44624442386f20d8c1a786dc86f31ce40ad8194860718ac1dd86270c52136421183790c1204e41fd8191084e147c06280d10a362b2c009830306b21d9c48d451b84d213e674d829c89a709ac3f8829c88ab3484009862b0c4e25b45f78b39192607b41978ac719c1114652e829c884f23dc1bcc423030218ac12583bb0c4e0bfc213863b07fa114422a893d06f2267222ac62b0496060421184270c760ff4228862705fe0eec270819308aa0de43f98d33140d115648f8ecf0fcd0de6173837919ed114622881930fdd11464c2862b09f625c2213c62b0846060412583bb084e0d8c315862705fe1cd44c28163098e056c0a88451078a245c7158989094637ac501898088a318ac31382ff0e6a131c67a8bfb020a0c344c08c7b1a9e11a2213c62b0846092c1dd84d109e625c41b1899d02b619344cf8e2b123e230c39c83cb15cd108e315824b077613640d6842308a2109c0c5445189b206b4314862b0c760ff448f8429988e10a40c48427825a0d8a211c62b0c4e13640d682ff0302092c1dd8629084630ec17384270312062c31d83fd188e245c214c51f183e0a343578c14884f048c0968eab0fdd108e315862709b206b417f824b077630ec173898486fb0a5c1468bbb0a3e330a0c0c62b04960eec313883f03020bfc41c83c305ce33d431d8cf706fa205c1fe882f18760de61e182e719ea061c5dd82870526104c1bc83db8d8a1b421bec62b107e0b9c1e1824b0c3e05941be832192aa1b2a0c0c62b077627dc417840b10aa108c315883f078a092c0c0863b187e0d7c0ca41818c3e18ac41f83c5102e05941258321015a060434186c706fe0d7c0ca8c4704f6242a190c8170c56092c41f83c507b618ec1af87d7032a0c845d38c4716560a1c70d43db8c5620fc1e284d907b6213a211c62b107e27dc417824b078a0fec1dd862909b204e40c8851f198e07e414e81ad0eb21d6c313891b1b5a164c06f80d104dd102e326885287b72ef40578817027206421b8cb3903da3382197cc691db60c6467089e919cd0c2e0f98c548613329466e81e303d607a463d8cff15922d12129c6091d09092e1d18a0a83830a1c16b41a984a60a720d3c24f0539046608c81f103de27ea08cc9ed03ea29e2083c1b51da1029629a8516810f092c14e4073869e0ae435740718aea00142a286a500b71b3c2cd405789a227fa024c1b5053900ee0d9829c8063098c14e40078cbe028a002c27b1409000601d8a6d000e000400283291591001601d8a6d0002010400384511532114c2278455155601245538031141e0f8455a81af065228fc23c8459155e110446d895903d60c445418a9d06960c02000c00708a22a6401d8a6d089e27cc02b813f00b62aac00281f50062098c5078aaf07b61104000405b807629b4003832913e6114454c844f0a6a069c5638ab51ab2375c6a789a7001e283c1318aa7147e2abc220845911b625640f4831115062a741a5828280af00ec53680070652113c02b8535034e2b1c55a8d591bae353c4d38027141e086c1318aa7147e2abc22084590ff6108c4ac86e301fe19940524057807629b400389f308a22a6455581f50062283c002821b04c62abc28d8049154e10dc53d84410dc21c9438d84f90ac5012601d8a6d089e10b2002caab006200ec5368007065227cc6d38aa7086e001411281c1156a012451f4005954e283c2288a99155e08ec002404993e600ec53680070652369c553843708a22a640fa844f08b22352018c03b14da1acc003c03b14da015c19780070062035c5294031947e))))) (q (q (q (ReplayFast.packedGroup 6 0x12e44eb409d874e266a04dc09b013a042236fc3b1053915fe0b18a12865f0cbc2bf46dd951e39721edc3db11191b364c08e5711291b2e06981908d930fec1978d7e8d8f1e5c5f146c587762f3234ec1931b3d1a660528e5c85b702bc16d4695859e254a335c5f9144119a62cb88e48ccb04941e88e6c8cc30edc1018bdc8cbf36a424a465b87322f7225cc9db0c9a26ba23ac4b91bb5090e315824288db0fec19cc35d090d090e0b584f507ea394423a8d22847f0ce4236423d847a08fc63f824316ed08fe11f8241173108f65d08c87047a341a1c9c09507250ce669d83388c6f0d4c1a885c888db3b143d888fd08d90cee0cf81a5067618dc3b846598f321d641d387a28caf18a44a845cd89ea0c0417e8a550b9a31d2134ce9b04d2227a328c047158d18de0d2819f060d18a641a83a712950c8e19188d0873b192c4b54343873a0d0a307c60f0c9a192c4a1460f927e192449d45e98ca225844a7894c8ba7192c32687cc8b53234c467439d8c9a1924476423789920e72118c2370b5208c41198b9e8b532e4c6734237990a31cc11b8b7c8b1f0c6466d45638d5e0aac075451d81be301a271c00f002e02aa20cc51d0c1e106211ccccd050e2eda0cdc02f033508b614e821f8fe2138c116821f04723192116cc6f045a3172271c7f11d3e08fc452422184420a721bfc37f1b8a1b2210ec21d0539126e271849a845f05fc19b422b845607ac0f48afc84572bdc0fa8b8284532be45bf81ed171d088611582290ac6088411745638452332c11b8b88845308e411d8223170d089e13f8c8e823f0054011811e843b08743b08c0d04662daa10ecc03145e2d82108c21d044d06261088ac50127024c0c44227844e08a41208bca84532dcc1148b848a9b15342b6453d80223b32299c41d0e5914c6101829c8a5b049425286b486430c8445944878bfa029431f42f985f211ba190c8231186218445d83210c3e18942c788f2844f08746378cc1044e2e421bec37d116111d62438aba888f0fd43cf44298a4207cc68741ff8aea0a340ff42d3934a26dc32589ba805300a434c40678346019c1694427895a125205cc6270c5216a405c432f8c4e18a419744238cee11d4628440d801e393a1bcc99306f10c0e1818b28872f30542118c42861719ec3de4253802239120c5c12f1c61048e5658910814b0294422840d014a18ac4c883a90776048c21386270c52187c3f182ff12ea0b9c67b818b07820ff41cb830b1251062e20680a50c56109c091862704a604b426c84c70316193c21441238246111a214c15113220ea42144123814a048c44844158a6614c4233412382c2094c20680a50c4e18ac30f84c713220ea4190897506be26cc2518deb135e048c07e841484a7109c20680a50c5614b429e844709c2264444883a91d9e045c12989748a7b14b4213840d014a26c431584e10a7a19e46f689908a7b19c450387e312e914b605287f686430f641908ddc884f109c31b863b0b2e103405286270c56136426884c709e626444d887f70752058c270852d112204b40c880ad0a7a26cc2518deb135e12bc091849501fa26b421881770dea112a29ec63709a213cc2588d4d092914b620680a50c5626441d484270fee26c41dd863b0c4e14b41af862b0c4e18ec4c883a90a5a04c40b1863709a2131c27989b3094637ac4d784af024625b41ac85a50e7110a609189af020a10a2296c99105fe25d417383d919e9109e2138447814a26c2214c5ed0776228c5fe4427814a103431584fb132110364a880a58c560eec052883512c61034315894b10f213843268967084e0d7c4fb87e90e82243a213c87909c2251c68d8b2b0e1237242508956881b19344b3862b12960e9c31484d91c56243c1e2840d0c760fec21481930fd225744ab8d91088e256a206c62b129638ac48783c50f061e040b183a709b2131c2798c3f0c9e064c2d087e901a6064468e848502720bf469585d1166610344af441980b2151c13f869c86fb22e417388c0865f36ac05c430b86fa2432181c30b19510a966f3815e84a70f0448d41818aa610d2091c4af1405029609189f706c6094c3158181014a0f0419783c7079a0d7c4b841818c4e18ac2f440a584a60604181862b0c3e02941af88bb10c2106446140a584a612c42fe81230c56092c1dd86270c52134426384f306be0a940a8814d02b22bcc4508d2d014a109c6548b2903e618741bc8c54884f094c315824b0776109c0f681eb01d22ce2213c5fd0c4e131c5a481e50c3a31fc1bccd4f0a7e2ab2052c6170a9a0c1c0cf80a4854b17f42688c3f0c76311c1bc8c2d054a30542118c430c2e109c746846980962b1a211c55d03da079c30e8b1507c2301a1bcc27309e618c41688379182a0ae41568313174e307c2a8808500e2310a1bcc1e903d6078c58a8c431592301a197c3030c56222c12583bb0c4e0cbc17f873511050cbe4fb812284a70c0c3158123065e094c44583c3110618241e08e8484a70f0431583c7079a094c4b8432f82460c0c0c0862b0c3e11a4197899f06f20fe44c484199b66346a1bcc62b065e267c0c083bb04960c0c3138c3f032a0de417f873513110de631384c702a2108c5fd810513b50cbe0c0862b0776092c181812308d20584326832f100e174c32686270c56187c263899d13ae216c2578a03130a0fe40a88c3e865f) (ReplayFast.packedGroup 6 0x14044a2445f9396192c4e344238c96280447542cb930e23b40e2893e85930b3c0e4c3a70db503be04480ef03920b2c19b84570236139408082c90c960eec39b8963133a0f2427e8bfb0cf20fdc36988eb17f224f2165c80b13c6268c27d896a8393022407781c906ba0b220e4c1c906ba262a0e4c33d03920b2632587348393268c2c5880a81df022407784ed083d03be22b80ef0236022423285f9079e192c380880712c604040938d47039219bc3388673127a1aec3a386790daa0fc45488e0508262fec0e18635059619a41df40ef86ba022420f808905920c14232864b127a201c3e287c101dd107e211898a85930fc40fc835d09ea02ec170817f054e1744164841f0847192c4c2441f9b320cde3258806859313d40fc83f101760b840bf82a70ba20d744058d9913150a9e2498489090a37fc30e841f0ad60b0416481a3066e18bc17c413787e228341db81a5026d07261d7810107a617e46a38127054d03be1e985f91a8e3664093858b0cde19c433984230d761d1c2b3852915220d140e480ee889b0e9c1d7894881df170c24f84ef09ca113422f85d50c461cc431a86750ae60bc407784c08a170fdc35c447b82c2127c1d7850a88cb272c40589c3024e195209bc2dd040605ac05d83f103f23474160839b058e04dc23285550c5d07e60b583f10d25022623d80a50112145432281f91136259c18b8161075e2c7433b8b2b0a2507e623d875a83130a740fc818888f711ec1ad85148d0310f434045138a262742344cd1b079a1a222f2c3a7133d14562f280890a2a262444d816102520f3409046bf944e239228ac0890a2a11ec2f28b1913122504044899f074e12644e48a450e2a1b6430fce0111dd179604489de8313062460f45158f6a11ea285c8a91b7a2c720d6c60907f604e431f84d90bca06b223dc0891012142c23d89f70112226c414831688f7142c044847b1102350223dc47b1305142e04488090a160fd41fd85148a17142c2f7c1391afe350c26c86ca8a17142c28ac0891312162c4cf450b88ea034c0a1447b9a3e225a211c4e50d7e365c3cd433b842a09c600881bc845b35fc1b3421f88ea03440a142139772371c65c41d18c8619042498ada828739441fa84931c8d047e1fa816b073d02260a184b10bfa115c1b080a51cba02242858515023e07442f781a30c3a16b42da83bb04d6084a0e8c45706c2047c28a850b06be12c427285ef014a39742fe861d0b6a16b428a81a3033e142c2d085a5090e0f0430f8161042609ac13683a1013205e433b8b2b1a3607443c480af0eed084e0d1819f077e087c19d408982860d840528e5d0b4212c42fe8089043a18742db82128127173c3aa809284271cdc1dd85a50b3a02944f382130dea194c2e7801111f9084e1098ed309a508761af817f096217f427986171b2634ac229872505f902260a1835f06c2121c1e084b10bfa08b430e85d10dc60224165821d07621de210ec42308261b445958d1b128d02260a183610bfa02944f3814306c2029472e84b10bfa08b430e85a10b3a121c279845701121c0c769408982860d840528e5d096217f4116861d090e115c15d859d0b4a13cc23d821d04e20e0c1c2808884e31bd439e8270843b0efc14e821d1d02087a23dc15901be167c23d826d070609c223dc3bf08f51b8e0a18361014a39742db814306c217f405289e70bfa39440a18361014a3974258822d0c3a1c6c24382bb0b4216742d284f308ae1b8c3b28383070a0224381c53f150e1c0a044c0a509e609b40bf80df01b602a405384e90836022426d8abd02bd1d9610d8e5109e61bd43b2827111fa14fc00780c1150e10d45798c43174e30544318c2c8ecb13cc39ec0df01b602a42748393157a2212371c71b077e3b4c37184d2845b029472e848702fe15ac30b85ad0b6a34ac1c0838f04d606ec116426b84d619441374725803204ac735470382fe13a41c986f5070a290420d8011014e06fc13646f584d627ac13746e3853a3a0452e46c584d608b2108c2110f6d187e2fe8a691ca216740bf87650a2d13c61f783628287115c0a1811b090e0f04278817d032a28f4371836307de1fa408286c489e3050c24384570236187c1f783fb032a13c436283a7075e21da30fc14306c513c608281010fb1050e0a1835d02fa17f43b88a1b0e4a187c278886b0e7a1bd2278c7f90bfa3a141e0873d09e2286435a44f182c213c4272844d0fda346c3418703100210f43fe47718ff217f472683c1147a286435a88068deb1f843f387ef10060b3c52b414382860d743c087870dea1c943b841438f0e11b40a18725874e1c944b88127132e19544ca479985a2104a2afc8f90b81050e3c386f50ff21cd40a187f30fce1f841e28501859e14020a1c143117625c470e8978828704040a181270ce6157c36a891f1c02230a39ac735100d1e1e2fe8e5107de1f7c44c88830f07049c6a047818932127c3ee47718fbe21cc44188610202050c7018e008deb27dc71589fd0dea1f7a211c16108451d8677084d288472c742118b2284bb097414e475f9b9a39723adc0a51afd1cfe1d3899c8e6f0ebc32b446585ba224c2324735933a162c4c24725874e1fca38dc3af10f11c061d789628cf704940b0810109ca19ec0bb46db8db613f237cc3a30db637b237ac88b0b16220a371c3af0fd11b8625c89d48213)) (q (ReplayFast.packedGroup 6 0x22644f881950bce0c14044827305c2107c0948d1b0d0a374c01183a707621cfc36f841113c6080c61c8c1b0bf20d142e185d70e621a7c33a81fb00160bc2011c01b1132107c68d8b2b0da21a146e98673025227c420989e3100e23ac09b8a90803712b40bf801b00460d7c1f787370776121c1e086990b4a17f40ca808509c2024c0b080bf022e0d241a787e10ea634ac30b839681271f7c43c887310c2024c445408587761cdc0ca834f127a23ac16783970b6a30b2011c01b0d3216940118161010a138409e83af12ba243c340895a827b02140b086990b4a121c1e08597027a25fc48b86a7117504f627081610782254c09e82cf094d04f645588e30d02237a05fc95d121e1a9c459408582c21a642d2848707821c0404288b9122a1a9c4be40858d32165c68d868716561bc436880851c02238446e80bf11ad02162d28597126a24c405f892c8047006c24383c10d3216940bf871b004613844418873010a2182011c5a5095a21fc42f876310e238040e286d10d760d0417284211a55006e0bf85fd09e612b422785e706ba18746ff83610ad6059c00d8023027a1e420b3cdcd0f1a286a0a2c39502da0e6a07bc64b113903be026808901de275c27089c513ba1a6444a85a501ed03be026808906ba03bc4eb84e113361b3459583610e12370c40240ef81de275c27089c5112a03de49c89cd02c21a02077c7bf0139034615885aa81270b3c37c4085838a380436886d70d761c442398dc8809b024c044804d01ee021431880d1066e03bc1af841e81df064c39b83bb0c620cf41e78c3f08021df426484d702ce173461d864b133a0b9c4b140d186c20cda042c64b010a1c041b08806810b021434e8806810b05ac256844f0c6213d4403812d032635dc772886f025e249c0b4817f083e1f0c475893d004a07140868e3d07023052026c08901260214026864b0e7d0136325813f01ee0344077899d12c601341e480ff127a23ac1678587039103be318841f133a1af44b140d186ba03dc318841f0f8e23ac06882a71279034631888eb133a189420f81270bf203bc27a80bb01a2165c31a874b0e9a19cc6e986d91522104c09bc1e9028a12a44df40d185c2179c475899d02c6049c3e184ad1bfe113c06885fb026e23e42e0856b1b1236a426284c713f104de4ce829d0f321b4c33c857f138d03464758dff06260b144df81f7095201bc1bf40858126192c0448093010a03dc256844f09ea04dc3008ab30272367c1f68def092a034449e89cf11d60f4c2cc82cf1a9a33aa09bc13f06c502161b78089012603dc256844f09ea0c142f3835d03c20ec43e381370846261436f893d0bf20b8c20888eb124e1d0c0e286c11ba632546098c9f1bee1d2c0c38bb306fa18d414d86230c4202142eb8d3704010df62cc89ce826f04dc36f41e186ba03dc2f386310f8e107c0f0893d11d60a9e3a18e071c0103de318809d93ba275a049c0930112161c07b809d0912278c4d182a703260d841dd837d07390a9e40582a709f60e72153c80b06ba0a9c20f437d86be107c1e182e70efa30ec0b382fc813b12b422784f506fa278c1ce83af07ee064c437869d124e23cc4a2809d083d0fde4f189cb095a113c27a880b094a0fdc30081391bde1254056843113a61c3c71f43f793c6202c1be839d083e281c339870d1b210df62c3835d083e0d8440589e3054f23cc0fcca4914c9078627a80bb07e20b8415381f881ef27744ec404d827213d430084ad089e02ec1fb850b1a3a13240268b510b920d6204ec1c5059e305460982e3077d024e2fe8e511c5611b404e844f095a119405283bb0e6e121c72e85970b42078407b8363025a064c7728c150126307c2538275185a0b8c2d8829d0372242207bc44f0bfa38ac72884ad08da121c0528e5d0b42078439b83bb09ea0d8c0c98b2101ee30ec3e1837d043a0e5a232c4ad02fe11b471585fd1ca2161c2f383610c3a15ac6c484c71cba165c2ce85ad0b6a127c26084ef1a560c6c18e84650ca61b7a277c7af167a1ee2260c7ff12f6237c52489b8894f24dc4998b3d125d127e2b2873f08ca34ac00d80150f161dec3b587510f5a01f40e282cf00de2c9a232c31b063a1d8204ec089138a02740528e5d0b2e275c4e68b3d13790276044846d0bfa39444c0809d1c560d8423288051272239c70086d708f71c446c844658112275a1e1c401078630fa080c3af12d502d60bf80b4812305840b18888811302243d4847b0122040424f84650c960d7c4b184a7130911ee0808091011211ea24fc361020112261d389a288f70d7c1b0889d1316129c4b541778bfe17ec47c410181220224080847b066e0224048810102ee11ee405848911390406044810105e70cdc405410181220224080817790ce02442324101893e0404272889d02c220a423d8d1f1c1619c433c81770dbe25144b582f31315122658389a288cb192c44c43c3878625cc1e2891888470f4c1e7891487870f2c1e1892081df0f3c1e4896e812303bc044809108461194325849909ca25ac4d181051cb23702232c9e3133a258c33e835f13090246077835f0121108e1b080ee812303bc044886f181e30ac1e0845709d205ac09781d9032613d41b084650912107c1d784230c96305452788eb139e24f41df83870122166416782e3193912261ce896288cb25ac1d789e311e6) (q (ReplayFast.packedGroup 6 0x26c09f800b06d5026e098806d0c92061c04d818913c605e40e3806d0e7e1c0436f89850d6e17d41e682e5017105e64f1809b030e05e41ad83ef0899071e1ad870082f306240b0806d127a07dc475409b841e026c4fb89e28137083c100818904c6278c4c2806d0bea0f3405c89fd133a0ba40948d1b0d0a374c1a386e70e2e23ac0f581e90136275c24e84e50c22362c22c843b137d026e094806d0bea0f3468d86851ba60d1c47581c70d0619e43e287c102c20c1422b89c709ce362c04d817884db0ef414e87971a5d08060e180a5041e19140c489fd00da08044c2426383121a244c2420f8312083c49e824b859e23aa107c161127a0f4448580af139d08064ce8d1712c506260c4889883ef2b8c4c2418980da19240988189030e1ed44f14189826206220e4cee5110d06260e48187038604b40c98b1904360ec400583bd062e06244ce41e186360e6408f41d1863638f20e4c131039207441ad818683a307243ad89e28393061c0e4829d0326002c39f831705c626141e588eb038a0b3c6168c2f18260aec1bb856304ce17020e4c1871632070e00587a8830f01b4326880682db0b3452b4167849618a208fc62b023d05160168428826718b417c41318c9a01b2005c60d001504562d0859d020305fc28b40fd8c9201b205cc1291baa346a048c603143501d61fe85a51d7201d40e8408985be1bea036c00b13be05b4005806d0202022405c8091032605fc2f2812d09ea12bc22780fd0226057c493812d032605a418b89890f9223bc6f381c51c7a0c6c60a40fd801602241b24091822a002c03685e50122040404483171312345459586d10c3d02260058089097202e4098816703263b9407e817f0c120fec508813281fb002c0368145017212bc0b3819306b6040400585f10bd2174c307864b0efe0f144788349030e03f40c6ce3d021d059e005889b01720d6c005810100da02e422784af031a152c21886090122029418b816713a106360058a62830f138416441458c962682080c0b9030e05140804187801602e40c3811509c2262468d8b2b0e1213dc4e041878f6a0dd20b6c089001612e20b3c0af0d150516322835b014901b6005806d07de0dd209ec18d1d8a09b2036c06d00160d9208ac00b113501b60058115017204f444d837506b6262468d86851ba627f44a083d102c2044c257844f00da0c141b7813f01120514171892711de0b3c0e28a2118262f941a085f702b203b4178866d164d051600581150172226c1ba835b1312346c59586d113fa25041e8829d0dbe1e64477413d801602243704115801604543188374822b002c4f28b190171043e096819302d20a9205cc0b90203002c3d440bf82c60f6c68940b98016202405c810f0016040405f83ef09c2226c3a0899e821f002c05f89f7062d040605f80ef87f617ba05fc00b06d502f61fe85a50176074205cc00b13bd021666e8c95065a0ca418d832b038a33b46358cd517e20dcc6be8ade80eb045408780bc809b02e42d340238bfa045c2f385dd0bfa029473f401b814a2982005c04d01de002c00d835f0045006e03a80bf0036192c0b088eb130a19ac49e401b80ea02fc0b0800b009a03bc00d8101083e0f344798695128901d605f804d01de002c00d8075027a051404286130c2a192c1ea85f302c223ac4b1898512a604a468d86830d0a19e46e98a91068a07ac62585871c1d051602680ef001601d405f813d0be6006c25681010c26278c20f84e1079a04a468d8d8b0d0a0e7407e8dd3087e0d146a78368827b006c09e80850c960f540b088eb12c61f1c4c287c30e0a254c0948d1b0bf2045c4ce82d10d0a0a746e98a91068a078c0f582e5028a177430b8a891886098c60541458406045c2568dff0c5e11bc117851711f203da09ec01b13c6107c1e6812914ca04de25086b480eb0b8405f804d01de002c01184ad00ea0f5409b85f30c2605440ac8615087e353c32588eb130a167c0948d1b0386383209bc0bf00ea0b8402680ef0016008c00d815102b2021432583d502c212b447589630f8e1f0c4c281291a3617e44a981170d0a0b446e9829d15220d140e181e903d604dc2ee86170b3e2a241318b48826f10fc6a78ac2810b0ebc1ce870080eb02fc02680ef0016008c00d84ad026e01d42ff85fb0c26054430a843f1a9e02141dd82ff060e0e72042cd4f05c2021429c80df0df60efc2284075809a03bc0058023017e04dc00d810105c2113c09e83bb080601d456a8af3064234b4184413d85c212b42278117029a056409e85dd0c2e021428685a30b82034c2ca8203058a155c2618379054223ca042c10105c205840428785083e254c47987d105a208bc2af829c810b0f041e6878f010904f60a884ad089e11ac21f84c315e618742b4842b001e10d2042c2e1045e05fc04285170c5e0efc1078144826f006c4f14117895a178c2b5861c81ef16242628d6d08d502fe02680ef00362264325804d1139024e256861c810b080c35f40238036008c042864b010a040440584a5073a03fc50f87ce810b278c40383d50e02258c2c381168047006c07b889880170d741b080ef009a006c00580230c96107c4058d1b094a2cac3848a451395008e00d80f6801701340ca80ef00da006c256844f113205844f8800b080e107c4938c17059617e449e8a2111d5002e02680ef0036) (ReplayFast.packedGroup 6 0xb40338ce1022a0fbc42c8c931db6208a152c1951859019e168802d0b3a0a8c0bf856b06aa019c15282cb04410a962d0817f0ad6167415882a50ca1019e15185a102fe15ac6e685fd0b3a134c033876e85cf29944df42e583ca2ce2151c19f0346134a033c08b0c2e019a08ac4d30b061d8204ac02d05be0252008c017002201f204ac2d1005a09b4417809505ca041c11080c9044e216415d8338820f067c0bf85fd0b3a13cc083863b01720a8c08a42a5863a28e205cc53f022e187423e80b8822b05fc083863b033e16742798115037e114c00880b90bba0a92083c19f090e31e4083832e85cb067c0bf859d0ad60cbc17282cb85960cea172c19f02fe16842b58dcd1b26167411082b10ca2122c51c86050c0e0bec42c83ff112602dc11340b989d202e204ac26d02fe00b42ce82d109a61dbc3b0808b1d0231e41f7821b14ea025406f80c90591025604a8c79072218ac0d185a10b3a13cc2b58d93054a29042ee84e885bf169413640b9812a0e4c05c42d1908a102c42a42cd859a078c0f58c7e859b31540f88ca88313067c0c442cb82fe067c2b5832f0b42373430b82a51472007c104831d15a50b266218c1510c62e9a158c19f0bbe27aa154caa51bfd0a9e3c287c6816302c456a42a582fe16842ce8de100ce0cba151c31d066228e210ac017042909e60bf85a10b3a13cc08a8de11b9a114c1ab4227844e2edc13a8bb4844f09e4113429b960609e4598410b98aa2ebc63f8419190903462c1855501a100e61988378805f117c4d5402d805e00b42e08d3b19be338c01c8b8b0882213201cc07f19be14d44d38bef007214940238651154a0c74673810b19a5083e10788d0853318743008362852b34fc1ba402f805e1702137cdcd13e9092e1fc891a82bb1204241814f8ab639d2017c02d049600bc0bf8221033e0254137802d019e05fc29a819f0ada15440e3854f06ea0c5c1978d9507f2131c26884d906d605740a78638805f00b469d817f033e00bc137c96904db211401dc8530c96215a017c02d0a6a15b42a88375108a365410780a505a200ec01741c7838e32b413f8bc284c732bc653845917cd094657d8b4b08822d1a110c26f0441092e06d824b0b81088e59882231695092e0168749005a011c6fc80df0192070c563848b049600bc16288188497000c0168535033e15442b68295108a14241a78130849326c44d989af135226b415489aa847307d40f48ca8805f2b1c29a802f168e2a944d3831d169e2c243ce8b40805f2b1c29a81e91956329c0178525154a269c18e8caf17ce3284085c459021508d6240861c841f083c477421995ba2b5c22c8a468263154430d8130841f1934475405396622d2c0298b02838708e413d82791785026e664827b1a1100b601681c30edd00b610c809b005a083c0f7851d0edd08b635882d881371dbc06d809a81af035c603409b805a026c64181ef169907de0fb8b1f03ea31fa0fbc1f103de2d2204dc22d005a087c3b784d30b8201fc11a8c8118fa2ebc2b78525050e026c63d840f05b207dc35542358ede00b40f780df162908b6016821f09a6133c2e0421f8a0607bc0f18b288433036c3b7402d805a1dbc06f80db1629083e58f82351695071e1408287176907061248d6f032d026e15683b4805b17043b7809b005a070c0e3829d046a1472016c07f043607046348ce5005a149c3468d51049203245dc41c18436083c06481c11786320c13f82d7005a355429341c185321a6c6a8868f0d521d740e08bae841f342c6408299005a35bc29341f78e3a163204dc51d0136070c14e8235038f037c62241c381be30b204dc21b0192026c6498c55195632b45da875d1aaa070204dc21b00fe134c04d8273055a070c6348c8118fa320c63d856f0a4a103c6ad41c384e600b4293868f0d560b5c0e3409b813631a46418baf050e206204dc21b09a600b41da809b0a323bcc0fb86970d1e1c9c35581c30401026e1bb834b06a60ed42a881dd00d201ac0458a810ada186c30b890508de094410580df013630fa100cce31ad233920fbcbc312062f020e3cce3120633920e1c1c11a02103c72041ad848a0a8c2c1833a8323154414f82ea831314fc117417982a63b7209fc353092904c630a83128137026c09883c507a62102098c82b079220c205fc5850a3d02e66bd8218813720b441d83df108d00de01b8c44810b03d4764406d820a26ba005c0b90dbe04c405c806d013604fc0be8195053a002c0428985038605e41f789f7077a1b1c49e408580da02e414e81611a361a0c33c8a29138d01b6098889900da02f40e1406d831202e4036800b053a0ec404280bf053a19341ba831702f206b4166826c817f19341b78178810b021405c829d076201b4326800b062e26741668163017e0f1425a8bf7013e271a042c0b9053a0ec4036800b02d60dbc3268375062e261410f83f50c560b341e58ab701090626098806d0c92026c09f800b13c62264052822c817f0f1405f40fd988e0a3460f40b9826202e407e89f70385061e0f88c0681fb02e404d800b030e0dbc1d380fd03860c5c0c483c51132199459586d10496104a0c4c60907f604e46bf81ad1a86284426c817f065e064406281b5016627ba07ec09b030e03f405c806d0956002c4f180a5062e35fc4b183c5145a22620c3c0b9001605e649583748173)))) (q (q (ReplayFast.packedGroup 6 0xb9c073806700a5039e43d80e199be10dc67040b186be077a03ec5b3003901761ae8374803b00dc016800b000606842e0855100ba08843b7853501c205fc2b68d3b003a02c403e819d06ee003c1ae8ac680fb000c01b876f0aa214d42b682e700fa00ba058c5510a6a15b4123835f056901f600181a10aa200dc110876f055a14d4016800b04a201bc3fb84b100fa080c1038da90a2e114c1af80b1062501f629a81bd1bae003c1ad828280bb01f402e808b006e170400180e715020dda073c17f006e170400181a100fa2c3402e80e1013200b400582ad0c86190424184c7082a092203ec0370b8201f4064800301b61544016800b034215b400e80e706ee0d7c17382fb0fee01bc59c8b4d050e2c0a073c003034200dc2e0802d001601f42a8856d003a01743a480df01b6039c0c7835f054a301c0f78b1481cf017400182ad034200dc2e0802d001601f42a8856d003a1d240bf855d1a5a0a0c007801900d2138c0e58a3b040e114c2fd80b106720bc4173802f0fee1b9404e40e182fe15440d08dcd065e27d4156837680fb15ac1ba405d800600dc2e080db0aa200b400581a109a6011c2458535158e086c0bf80c90ada25a400e82e706c21fdc0378b390536014e59c86a100a500de00180371a6a0174640829f05c61e54389830903362f043cb807d1a0e039c5a5842b03e603b4682407d800600dc14f82e306121e5c02e819101d22d2a02ec2e3000600dc69a829f0f2a0a7438983090f2e066c03e80e100ba0ca411e842b03320c820cdc5050a0e08540ee4199886e0b4c2208b7503e603b6196860d0335017669a80e101ce017203ec03700060a7c184879700fa03a61ba832304da0d7c00582e700de1fda03ec003006e064414e8d3500fa017206ec14908b500de171829d01d200da06bc29105f501f606e8b1480db34cc409406784462ce2030c2971ab9017658f824115f5013e11383b88057010447e40038006019c083802c803b1da44b48322801b0dc40f581e91691000e001800d01ca3052006c0670006324c655802d00162ca410f8239003a2e0400689a900de1fdc1b08d4f06a9007629a89a7008e122c328824d154a086c182831d191e32bc65085710a46170c2c687230e66176c22b842f04c5003629a89a71652019c016800b001a2e0400e8caf0056353c45189e106d900ae6498cab04760a74016800b036637e41aa401d8a6a30545468a8b06620db40a6815b0a99003629a89a717ce00ac6558067005a002c023848b0ca20934552821b063a323c6578ca10ae2148c076858d0f4a1c7c00680c91769000e033804f00da07ac00180e51885000e02780d707c2010403382a30a6a0a1456489a700060c740cc861b0c2a0d8403e801d00ba018469582f1092a3ba410c809c8333035c0278ac9063a0a1429a89a707c2019c036806705462b941ba8a3901b6033c11081c7052a0c5c26c89f7040a0dac071c8751bcd035e033804f00da078c06b876e81ab16941ba406d81ca30b2027c067017200b400580d500da07a4027800b136213840f581e9169226a4563836106ba1fdc524897480db00b40058b3903da338429a861b0c2e269c5f789a900de1fdc1b08d4f12a210fc03640d5854600b400580d503d607a45a58b4901c60dd457287a5009e2d3c2918535158e06f418e821b168228e42e18b4d050215bc38c822c81c72a94027c04f008e09444d540d5805a002c6718b3903da3384071837515ca1e9406a8ce319ce148c29a819905462b1c0de831d0436334c51c85c319ca08042a4856f1ac1038e0058aa501ab013c0238cdf06a62e2a05cc21f05ca31a2033c0e100ce079406a8245167e0b843cb80b9068a083a05cc24505c2038c315817f09e6068c2fe8307165a31e42c180b903590d161688345001632ac5c08355994e0d4e22089aa81ab03541a3c823020f002c46840d583ca019c0d180e105c20b8c0bf8797053a041c1a28b2d01a90d1618b81c505a20ba6005897483cb019c070832303ca091459f82e883cb0c8c2df80d581ce0792033c2e1068a16dc06a8066868b20bc005892885d30b8c14e826d005e027c5c085bf01ce0ba21a1c5550f42077400b83ef0b9d0d06191864f041d0be659882f916990ce62b584b10cbd0c0e5ab8bb5177e0c0c5d7425b8606151c12d8afa866f34246648293177d0cb61a185a88657076c0ec8505001e06f2154c04105d6017c0a482a885d30ba412881ed1a0e11045cc41e789620d8a04ac1e70129082e39781d903b6082c53f85051db104562a2825a812b025408a832b0607151c29085611d6a3bba0f2c1e50605079e08a81e70657342414b8bbe817f29a405f8e5c86532f045ab8241175d0c865cb824118f90c260ec81db002e1012183ca690db9041e0838caa83cb07940f381ed163d096e29081f304b6051217fcb31169a0a4c58142fb925224f4325894485f30a3459441e598fe2d240f28ca885e3113c21342e99a062d1c0f68ca681fb03f460a42df80ae13cc48d86430906249a165c41d013904566418297175d041e5c0824118a902565ce829716ad019e0338cad191e0a4c5da406780ce11541468bc280cf333414b8bb6805b00b416f82d1012a09b4033811505960884168810700590b2e2fe804708b612c425682a510a6208c42488510fae11b426e806f1c6620e208ac09504da) (q (ReplayFast.packedGroup 6 0xe0298011019e0034008876700ca01340ce8003003a083c19180770192146a001c00d00221d9c02686af0082000c006801100860194026819d0d5e1d9c17d837506460b9c039835d160a353c02c80e0809b000c008800d057201341328767068216e400e404d809a0034008876704960dd41ae8011009a00343b3824b055e146c0e983750c020a9c15c834100ca06840018ecb11f20d2c1a880670c2e186c21a890508dd01360018011001a0abc28d853b05721d9c03281a1144a0a0c288804d0682019e1ba82af0a360ae4139876701a6025410d8c43185a07d45a68b4915f62cc45a280830c6601c2030c4df149101660fa809a809f005c0174043849e23ea020c34f05bd00e61a8813e805b017c1af84b103be14146ff8361150e016200bc2cb05cd0046001801104ca005c06c802d05aa16ec2d88039062e022c19b82ff03e6083a01cc017000616c40068011005a00e416f8a691cba13641a781d907fe01a40634039802e000c2d8801101b200b42dd82d504ca0bec191808f011500b61708017800600441328041002e0b54016803901b600744554039802e01040bf800d0342000c2a8852f06ee09bc01c4017800600441328043002e036c00e820e802f01040bf8011001a068400185510a5e00e44fb8dcd050618f400780170c0623e40554043808205fc001801104ca00340d0803912d2036c00e83468073000c008826501fa036c00e83228023000c2de8041001a000c00880390086013c28d87970611013e29d832b0b2a15e44fa404380220104006803905be010c03e851a808700340018593008205fc0d080390b22378431e8dcd0ab2004416f805709e6093c01688ab062e0aa40758af3069e20bc00585870fca248c4898a49124900e60208003001a004401c809f001a000c027832b1d9600b41ae882480730104001800d002216e40bf81a10b2616441ba82fb064600bc1738da9005a013c00e82eb055603940218559069e0d4410682f105963102008c17f001a0684001801113ee00e4030832f055a146c0de800f03be14342ca40618a0a14ec0ef851b002e018201cc01113ee000c00681a1008205fc2c98591065e3784156863d0a36131c26a84d90c4e373404b81d5134e00e4052831d0366009407d8875090a37fc1b54011801a000c033829d01fa0dd419180950a363b7c00e857d055a017c07285950a0a02c400840958a763b2c0de859506ba0252008c011042e3acc0c382a480cf000c19185b900ce00740728c43030e30b2033c003001a01040bf83750b7206840bb824f058e0d3c05c805f00cd02e60068d2d000605fc1ba802f0b7234ec2c989a7034205dc19180eb017e143c05c833100720d8c54384c315e502e617383751bfe12b404e82cb017102fe0018d3b0b26269c173800d03420dd40bb802f064623e40ef8021001e02741658aa50173219468181f5168d027e28d857d0336165204ac00f0a1a077a047c33703e60bfa045cc83175e0a4c62f407d869e082a02cc05f09622f6a027c57d049e14ec19d403b801600ea020c5af0005003600185af0019008625685dd0c39003602780030042093c29d800d04e20182010c003009e003402981a30042086c12a8593008205fc02c860d12d201f404588ab038e0254649408b800600842c9800d009e01040bf81a30afa378431e8dcd00a6095402c89690c1a086c03e83030a8609cc04580e501d1022e03e809f01720b5c0d886ad18aa32a43488144808301045728077817e0acc32740418afa068c6f08ec714fe263a010c003009e0034029857d03460a7403080210116023c068820f0c1a25a4020859480c3051c4fe821680b3034410740419dbe146429b823101ba01046498ce51772016403040418466042a006c05301fa01dc0278003049e14ec0de8041001a0c8a074c0430592324c6348ce51772070466f40dd97162e0420c8b5681732c7c594825b1691027e03e8c9318d2096c670407781fa014c03e832280cf010406e404f80ce027c0208077000614ec0cf804f0bfa05fc4b4815d08b5013e04f8053019e013a04fc05300ee019c00180fd001a027a027c04f058a0bea04fc53b033e0c8c72e84c70c4e208c00587690ebe057401c8dfe801b0034649800d04722ca203bc05301da01dc18b80b9013e032c3a7409f80a6000c03b83170172083c17c85b9047101de001806706ea014c076809f0b22033c125800315ca14ec0cf80fd01d2034c4d3807706d503f62dc8002813f019c001820f04ca14ec14e81bd00820b4400585b91c5a027c4d540ed809e0b1418b40e99bc2053a073c2350ab5019e029806701ce09a4455804f018a03f2073c053000603462dc807c8173324c65c828d19c9019e02982c500ce0324134406780a60b0c16280670c16030c27c407d859a324c76d8ce080cf02e410f8c9280a716f40014037958e003c141402d8386084a00ec1f718d22ce40f98ce0800700dc001801d0aaa00b42d281dd03b60d0c30484d30442138c02981b5014a0aec31f40538aaa16940ee80170b3a106c00c876703b61db41f781710c12003c0bf81a1037e145c6e6827905ea11fc2f084e8805b000c00e8037005a0344110402d800600740688003003a00dc2aa84d3008e00b40ed85ab0a0e01740df402d806e01f42698d3b000600743b380db01be00b400582730646) (ReplayFast.packedGroup 6 0x5ac05f40bb817e0fc40d4825d017616bc16341b3825e0fca0bec85f00ca2332092cc5b17ae0c4462940978a1e2ab2032c06506de02fa045c34f0589019604580bf07de1ea4032835f0117025c005883880cb022c0d9864b0116025c0be83a10fe625c44d1860913ee019448f88c3024a0b3c20986d1165612dc4cc408b812e002c136800b0115025e01d8097002202940058e5d0b2e026c05f87bf105e01c416d84fe836f00444a8800b002220d20dac0ef0fa906ce005883c834b33a464d82891981038607081a48363059417841ad807606ae13680151361069642283a5107d011e10d804681ef03dc14e408981120a720d1c86d0539068637d829c827b04f414e416d82da0a720cec26b0539015602a829c82bb057414e4145828a0a720cdc25705390666133829c8327098414e4191840e0a720c7c21b037506362c8829c83170b7414e41878b260a720bfc1b70539031e10d80c6814f029c14e40a981520a720bdc2090539048612f812081b7170406d825f0b3d05de2068edc81ef05fc07b417382fe0632047c17f011d05c60bf82b082df05fc3af402382fe008a0b6c17f02ed05a60bf8a3882cb05fc6d4416382fe0cba0aec17f11f1053e0bf8d28828f05fc695414582fe224a09ac17f0269050e0bf816e827f05fc2ef413b82fe364a097c17f1bc104b60bf8dcc824705fc317402582fe0092076c0ed18b209fc5d8412185061702071c17f02a6038a089c3ad1089043e29b8a6a805310dc014410b88c613a2084c7a300161d62023cecb0372011c11040fd8822000a05acc6718e60c445ec406b816a03aa01cc06b007103de0d18e8681db03b46278293175503b614b828d175903a642e800b10190376453800b103103362578d4f1d8a23f414740cb8c6e167a062c0830399014640881c5101d01360268051161e07d460540c383b60ddc49385050bfe2a1c30e40bd8b960c7a05bc1db03b2143c00c830080db0aac32e4051809a07c40f78b16802b00540288b1900d90146028800b132101b600587a300d902560828532811f04b40c9818a80db0dd400589b5001601b44a88785008200540c9835f181e21bc047832301da25d405689ad05f6277408284990b3217e40e284e109762a4423b844b0dde159c027845c811f05ac097812d02d21ca46bb8ee50392030c0128153019a38f41c0838f024501b61b0801480a3002c3d1836f0082014400a836115ca044c257812d032622b40af405186de0104028860d001626bc00880031356092433381730e5901460088003002a002c03983a906c2254200ac00b002a25443fb8051094a1384005806d12e9014627680150083002c05f80030cae00761d48990802b03a407b817f05c602f404a80fd01de002c4d5810b021200540bf801100160dbc1fa844717ba39440a184750412010417b8493016e0314065832f011e37c40da842500a100560058d910e121bb435d83170022000c06e865901f60ba419783c100e6007400a89ac812b04e41f7860901ba0252085c0bd05c605fc008800308ae13a412180dd0cb21b243c182e881fb03bc270835d05d2041c52480fb801626a2074c01101ee196c07440f786ea002c270835d01de25d40fc832281df002c3fb40ed92520f944ba40e9801623fc008800301c3002c1d5899081bb004428381b50b26194a06cc85906ee1702068c91d027500862fd8020818f00441df40bf80220eea05cc0110f6502ce2b4821c80ef141c07b405d845608a2014c1ed005100563798297167900460558011002a26d40058856802b00543238072802b0d843258015108a1fdc4ba84e111a229244d4401580ba004600a809b002101961e0828b1d0a247a00ac07706c202cc008800b074200541de89fd07de205c032829c802b01dc1ae8011001601dc05987d7076e20fc40b8165024a0f1c00a812110a102ce03b836100ee11b4008800b0fae01dc41c801510a213744118a49109101de04b801180220d8403b4075893206aa020c1a50346047c3c94011802201d41ae89b2802326c43fb836b0bfa0e844ba8845024e00544d780410616394400840158bfa179c25681171c460c6c00a40b18bce024a00ac43f082e10ac00a8d2a811f1d14059802480ef26cc03ac60d012e26c4326884500ea02c4033808f00ee24a4251808c811f01d43068929011e0a741db89910162019c42284e10e821fda058c0b90f461e9c25180b1135e01c44d58a450e161c342b386e71352199c2198438817302e40778974817318343fb8845011e0a741db899100ea24a41eb88d1038a007423d86c2816312bc08981d1021d01d603a80ab813626c203ac64d0946183403a808f053a019c1db88451322027c4fb8974813f04a41ec86b480eb01d400588530c9a01d64d883fd0892183404788ff0cc2264442281630f461e9c1d087f711ee25d4093830b00ea042204dc00b10a5023e047809780160b42047c08f108a26c4448821b077a128c4fe83ef125202344ba409587f62844364408f843607841de408b87de20e203ec6fd0dfe1bac33f8443097a05ea03bc35b12e901ce42a800b136501c6427800b1359019e448800b102d0196427883902da20ba02cc88f00162052029c369187a0c64602404d962630cc0f98c02808722441f3897480831fdc33d8890803b17d4717401182c62642006c00b0fad))) (q (ReplayFast.packedGroup 6 0x155a019c5af006500e6004855500a6061c084803902d100ce12e8031005a061c0298005001206a462e8c7114e229bc00881090e72055c0de816301ae31aa004c009000a00c40198c0b017e061c0c681090b5a015c1ba816d0ad2185c08a4057825e29fa019c05302a202fc029818703520044084811b032a05ac08f8057006612440c2839f024616bc2dc855a80af04240b68374806706a408f84f500120014029803103320974008805b06ea061c0c68109036200cc0ae85dd022900ce2b4855318da2ddc631803f057e3222004c1090012015c0b6835f0066065405f813900b70fb41ac40338012015c008835f0aba014c018825d006605dc2cf4033801200140d480310332097401980be80af1574029803104ba015c0a9859f041d015e6f4805280670dbc19e8c0118062ffc5ad854704ea0312004c01106ca0044029855d006606ec0044033802209740188053006600fe2cf815306c500ce1128053030e00b40088109064613cc0b180bb07fe0e1c1c2810b0046136c29e857a801304240b68ba8800b016c01f8033001200142ae8053030e0634018825d002204240db8d5302b6017c279812f02c618f4096805700da053c0de80e680db0db41b2815302ae032a02fc10906ea013c0b68092807f0024002855d00a6061c12e8109036e05a41ba802f02da024c45e801702b500ce02d8009000a14840298187033209746a980330d2e1c1c0088109041e0c8c3068163029e06f401f405b800a07c405f8009030e0634084817d064500e60088225005a13cc0ee81db023a00e2004c009017e00440678187021206cc1c3816e807f15842a285470b5e3272019c1971dde2e32004c011019e014c11280050aba00b40d4803104ba00cc2cf80090382054c1b18b3702f100ce0f881c10e7201b426584cd069e0e7c5748abe800b014c01681a904ba004402d85b9000a00cc11281ad03821ce2019c1b7002200fc1878ad1159e336439c81ef02ae00cc5a1403f80222bb46798aef03de1ce45a98155006700fc02f81491bd100162dc802d035209740db81a3000a0c3c6688cf30b5e343413d88aa800b068c2dc81a90332097467e8b9519b2331429580330106343c346869f000a16bc67d40cf821205b4067411d8032003c23085ed096204720d1c05b0346014a0e0c61908c217b20d6c4f509e6132c2668a1d073e2ba457041a3844a061c0168011021206b40d181d9069e06ce0b18322835b120c24687388347061c01680110212068c0ae8a5b0bd6075c23085650645068e2e3816f93ce0c8a0adccef061e335a02dc1a9033209742dc805b171e056c5c1405b805a06a412e816f193232fc2d7808319e20a342a4857503fe0bec352863100b505be0d4816f02b7078c0ad802d115505be0c3802d0352042464885af010632cc13d8575000a0c5c17d86a502de18c436785430b35056e13a82810b5e333a05dcc57017d014e02980bb01a7056c05f40bb8176014e02980111d8217140c38e6513ce0dd205dc5b900a60894016803104ba068c0ca84b106be039405d80d2834716bc01680bf14d216e40d181b3080d068e2d7825d006206a40168053017e29a42dc8225035a0bec0d184b106be0c8c036874f185d06b62d781ad017e29a42dc8891005a0bec1f183e912ee06ce1af81a2835b019403341a38062066412e81b704da00ec3fb80ff178a2f245e78b5900660702029c0bf0212061c0c6805306ea05f6097816914fd014e02984b1017e04240b68dff0229014e05f805302b7315c0d64115830e0574091846e80a700c40db819500a502d605a80f981f22fb41878bf481f30c342c740dd81ba290a05bc34b016d03761868ab881a703740be80d10016217445b873b118d014e02980d281e31d5c26d40d3891e2f52068c80d00ca207a067c5c51d8102ee036859e812f00441c580f905f900b601680f10b7216bc0c3818d035200c40cc825d036e025c05d80cf009a09b401d87f701fe2f1c5ac8bc9057e2f4a067c109036602fa05dc0bb0329025e01685b90b5e061c0c681a900620974084809702b6034c05f81a3058a06cc1ba816d0c3a0c8c696822505422bca04bc02d038d022e04582c6805b03c42dc85af030e063405d81a90062066412e8109036e02fc0d98375007609b40b6802d032a1fdc07f8bc716b22f245e28bd3179e07c415f402d86ea16e42d7801109620d7c30e8323005a130c00480d1012e0202016c02d019e0b12078c0f1021216bc0c3818d017e06cc05d81c30b7216bc018825d02120dd4306816d039606546198b131806045461b41cb86ea16e419182a10b3e055c0a5835f0c3a089470b41c98b3e0c8a0e3c1090b5e061c0c680bf036616e4018825d009a0c8a078c1871aa603c405f836f0b7202ec13981a90062066412e81c30392065406981c68393013416b86ad0d521a4434f819718421c845b341c7833209740a880ea838716bc0d4825d04fa05e2078c011021216bc0c3818d017e06cc05d8273035209740e1803f04fa2af406780e503460b1407881871aa600c40848c09149a0dd4027816d095a00b43c884631a61070e0c38d53017e0dbc2dc85af035200c40cc81c3038e1a7c354803b05b1071e39081fd0aea2dea0e1cb1b18c6318421b82e6838307c475741bf8c7a0dd20dec34f06c506ee25684b1023506e6067859e82d7) (q (ReplayFast.packedGroup 6 0x1464d887f70a5a2242027c4bf0011013600480028003000402d4047800203f201ec001008d00de000819c806b0004110403380023af2015c0011d4100a6000851a804f000436240258c4e0242004c65702ce0022001c0010005005e0008093016d0006000801700020dd2008c4a312ea02344484001817e0fbc008836300020d9200fc2f30fed007620f8974803300541364017807606ac136800b036e0e8400b800706460584173806f1b7e26c200bc00101dd002600e8844800b04cc080400186be002400880051dd6004c47e8a9502560e2419384b1018e000400b805502bd005e06380010ef2037c3db400780762242002c0090c2e184c1af84b1021200640b980bf000e005c063810902e606dc000818b000a068405480a7004a007c08c80dd14dd009603c814301c5007e2cf82a11a5a0c4c24a812b05d9005e13980090c2e0d7c00886b31a9e14fc0c7877300560cd4043800f004e001400f805d002e00cc01b8b2f197e00a465e401f866a003c008853f031e00043b98120802f00043df827306de002430b861309620044084805d010607ec35186630146028400f803d008a022c07585dd0302005c0a68ac0803f002c04186a103f5001e05f836f09620044084801902e6002430b835f003e00943598d4f0a7e063c3b98335010e003c0ec8035000a101c02e804d000e013c13a82fa809f0bec580827703ea32c2003c407000200ec17d8975034a07140038c96809b101c0198051006e32ec65b833f12e900de0f581e9166900d60048335001e004429f8a870ee61acc30984f314fe00b40c08af280672c9464881f5191900b602980ea804b007c004861706be031c01280010ef203640e44025803e12c4084801902e60d7c2588565018e002430b80050ef2167a00fc0bf0022042400c8009005601ec03c814310ea038c0638001028a05ec3bc82108033031c00080bf001200944c9861706be004400c80050ef2036401f4019800230ac60783830ef20324108400981a6002400c801f017e031c1af84b1021237fc0a3856b04da048c2228109020203dc173812300021de43db8099005e161c038809d006601dc264822f080e00b2004c019003e0d7c00880090bfe17f40638001017e0c8c3bc80350102076c04480df009900d60db8011007e019200cc01f018e000405f835f096200441c4838118f200d46ab801906461de406d87b6806b16fc05f8389003e031c00087b700fe02fc1c4801f096237fc1c08c7900220d7c52a80351a72119c68884c30bf604c40a58153064600ec4ba806305820bec57f81c50b6637ec0f780ec806b004406380bf0712007c00087b7010a12c46ff838118f20d7c01a81df010201a406f815e806b06dc191826d013a013c0828bf317d2078c5ef401f818e02fc25881b70022353c0cd806b070231e4191826d1bfe00d400f8ac908d210fc04e804f020a2fcc58581e917d1007e05f806b0022353c063800106be29541c68097033612c400f403586be12c4008803703be00646ab401f8012355c2e0848d00da007c2c080f0800f00d404182ef0882001a035c011021212c40a380c7010e066c6a786b3017e0d7c03e84c709920e7c2748d39021a04440a88153011e01ac203407d821212c40a38011019a027401d826d05ce00bc0db8095136101c60db83a1020a107403e8868809331e405f80ad00e217f43278e8518f201243bc80b28093067c0b18049090d02be00a8844815b377c313864f18f202fc03880bf000619642d0815c80e3000c63c80e080cb02d4038812503d60192038c0f903e2078c5f58ca3062232d2032cc8b17c20c4463b405180160194028403d8c2e1ba42e082bd015e185c2e082bd056e165c37480ad0ba200f40c485dd013a0b9c017849b0dee1bb47518070807b084401e81c8815f0c8c47e81b880c7018c735404585c202ba012c2e1017e031c4c980010342034405f80c70c2e184c19981c1017201140c9802501aa054c0a5815111ea001401f82a11c2d03561998362804b04241af83eb0236094c01280f30bba178c09a8409005903466f483330bda02fc08880d1154a031c000808881a302fc06380010a62035419980c901170b842e0861701160d92067c8cd00162082065c18b00d503161ae80b68087010c4da40938126000a060c9a90746265205ec3a30fe502ce05985830aee1b1205dc5b70d3102de05b8950815f08bc2e04039887a0f440578039030612cc23b8a50816f002c41a40b39dc21b12049c3b3022501b61a680bc80bf0424059405b898e08da02bc0fb1091014e58c837b018100e659587090d0e1bc452284711c7d00c609b89a8805b048c07b839e804b000400881090236094c206872b01ea118c09e8024800b041c0684001802200b400080b7000a16e40c3803104ba04240b183230b3e039412e85b9006200440168001016e00142d781870212058c19181b9062a0bea019c4af051e354c235400983ce1872002c001070202fa000c009000a00b40d48031000200e427a84f30996133450e839f15d229da000c0330012001402981a9006206640848453000206bc504815d0aaa154453e8119057d00e6004801100a6016c0c3803902120dd40b18dcb069e057402b83668073016c02f803906e9017e0c380111cca033c0df405b8012014c016801103761ce202bc14b02ae) (ReplayFast.packedGroup 5 0x182d1001626c40018001000e27f418b800500120b44005801100e5001e00080050012000c168800b00e602ac17484a300ce027c4c8400580060b44005807300260002001c10900060004007835d00120d1c002800b001a3a9c02b87750ce61c34055801510990016000800f06ba0024001800713fa015c00287db0fea1fac3ea873b0fc900164d880010bfa003c0038a690b3a1684002811700ae0d74004834700920f0402988430bb220da003c0030002003c1ae8009068e01241e085fd015600940da813b0162212c02b8a4900a620da001c003000300ec4d880570942005c00f8019000e000417d837504da02341af801c802f0c8c1ba8017003a006c6e1870d018a19cc037814101fe09b200dc4e104d900061ba832300ae00041b0801f06ba007400bc26d015613845244005827e0594002401387de21144c8801300822244306835b13ee0c5c1ee8050802b128452240098026002c004860d05a1004e05789b08013026c00588550016002423688388013000c00580570fae0d1c030884c80070d840074001802e003c13680b70006000417080090a6200a404c800b1362005444880130fee03fc2528e0b1b7a05d2009c00b13620054448800f06be25d402181290061000600982e1002e006c01a80990002003c05b803b04da027408289b1002a12642758006803714c402640018026005c1708109095a00042b58569006e353c2348191087e17740804001821212b4009801705c2170401080450312045c0bf8541087e0a640368467021a054c0a880cb0e9200040264013802e003c001803b04da00244d8800f005e11e402580131a9e069c05b82e7012a0274256823f1a7200040e78032801f121c34c80bb00aa17f4084800f0c3a051c2d6834906c6017c1c78027007a00da007c003016e0424011805d090e02ec0048063001e046c027802b009e02dc216801b0016011c50b8c308037016c03a89b0801f015405b801b0012315c05d805d09e6030c30b80a50bfa00b40a68159001e167c02c80e9007204a452588c91202232a007c69900aa17f4279845b0a7e003c5438181092900b602a800901761a642ce85a10bfa00fc22d817107c200b201fc10900aa02dc00d800918ae02ec243802300c613cc06183c1005600fc02c80cf01d200e409480750d6a207a031c38f064a043c013405d87de013201cc3a311be23ac45588e3118600e462b886080ab017425884ad016e13c402a405d896212b424b80b7009a0fbc02dc7f7136226bc12c897480ab000c06083a300aa266c4ce8533132d016640e800b116d01561d1899b020602f2029c52d10fa049c2968d4100b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22576 : (runProg 6 (evenMask 217) (s22576,get4 s22576 0) p22576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h72 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u104 (R u72 Z2085 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2091 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2094 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2095 72) 104) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5037 u103 103) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,Z6020,Z1067,Z1067⟩,⟨(R Z1620 u96 96),(R Z7294 u16 16),(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u1 Z195 1),Z5255,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,Z6344,Z1155,Z1155⟩,⟨(R u107 Z2228 107),Z7457,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3460⟩,⟨⟨Z472,(R (R Z5473 u100 100) u102 102),Z472,Z472⟩,⟨Z1304,Z6736,Z1304,Z1304⟩,⟨(R u49 Z2499 49),Z7773,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3716⟩,⟨⟨(R Z748 u16 16),(R (R Z5696 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1493,Z6950,Z1493,Z1493⟩,(R u113 Z2719 113),(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z6088,Z1098,Z1098⟩,⟨Z1755,(R Z7325 u16 16),Z1755,Z1755⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z268 u8 8),(R Z5327 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1177,Z6416,Z1177,Z1177⟩,⟨(R u43 Z2247 43),Z7513,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3519⟩,⟨⟨(R Z511 u78 78),Z5541,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1337 92),Z6788,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u49 Z2526 49),Z3811⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5751,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1519,Z7027,Z1519,Z1519⟩,(R u120 Z2818 120),(R Z4580 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5147 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6184,Z1114,Z1114⟩,⟨Z1962,(R Z7363 u16 16),Z1962,Z1962⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z5368 u84 84) u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1195,Z6466,Z1195,Z1195⟩,⟨(R u45 Z2312 45),Z7574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3577⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5584 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z6830,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨Z934,(R (R (R Z5814 u62 62) u100 100) u126 126),Z934,Z934⟩,⟨Z1572,Z7141,Z1572,Z1572⟩,(R (R u120 Z2888 120) u128 128),(R (R (R Z4701 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R Z6268 u16 16),Z1138,Z1138⟩,⟨Z2197,Z7416,Z2197,Z2197⟩,Z3376⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R (R Z5398 u84 84) u103 103) u112 112),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z6612,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u45 Z2333 45),Z7655,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3639⟩,⟨⟨(R u45 Z622 45),(R Z5644 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1455 92),(R Z6920 u16 16),(R u92 Z1455 92),(R u92 Z1455 92)⟩,(R Z2650 u56 56),(R Z4224 u102 102)⟩,⟨⟨Z988,(R Z5867 u112 112),Z988,Z988⟩,⟨Z1588,Z7197,Z1588,Z1588⟩,Z2982,(R (R (R Z4950 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5054 u62 62) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,Z6042,Z1076,Z1076⟩,⟨Z1624,(R Z7300 u16 16),Z1624,Z1624⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z225 65),Z5265,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1159,Z6360,Z1159,Z1159⟩,⟨(R u107 Z2234 107),Z7480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465⟩,⟨⟨Z483,(R (R (R Z5501 u62 62) u112 112) u126 126),Z483,Z483⟩,⟨Z1313,Z6755,Z1313,Z1313⟩,⟨(R u113 Z2508 113),Z7788,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨Z772,(R (R Z5705 u62 62) u126 126),Z772,Z772⟩,⟨Z1497,Z6967,Z1497,Z1497⟩,Z2731,(R Z4486 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z6116,Z1102,Z1102⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z7330 u16 16),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z285 72),(R (R Z5335 u84 84) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1182,Z6424,Z1182,Z1182⟩,⟨(R u43 Z2251 43),Z7534,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3545⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5549 u62 62) u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1344 92),Z6797,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u49 Z2530 49),Z3818⟩,⟨⟨Z904,(R (R (R (R Z5759 u62 62) u96 96) u100 100) u126 126),Z904,Z904⟩,⟨Z1525,(R Z7065 u16 16),Z1525,Z1525⟩,Z2831,(R Z4588 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5163 u62 62) u78 78) u100 100) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,Z6204,Z1124,Z1124⟩,⟨(R Z2020 u40 40),(R Z7368 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R (R Z5374 u84 84) u96 96) u102 102),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1199,Z6484,Z1199,Z1199⟩,⟨(R u109 Z2317 109),Z7600,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3593⟩,⟨⟨Z593,(R Z5603 u112 112),Z593,Z593⟩,⟨(R u92 Z1387 92),Z6851,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u49 Z2588 49),Z3881⟩,⟨⟨Z954,(R (R (R Z5835 u62 62) u102 102) u126 126),Z954,Z954⟩,⟨Z1576,(R Z7176 u16 16),Z1576,Z1576⟩,(R u113 Z2928 113),(R (R Z4722 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5221,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,(R Z6288 u16 16),Z1142,Z1142⟩,⟨Z2203,Z7425,Z2203,Z2203⟩,Z3412⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R Z5409 u84 84) u112 112),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1266,Z6640,Z1266,Z1266⟩,⟨(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),Z7663,(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126)⟩,Z3674⟩,⟨⟨(R u109 Z659 109),Z5651,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 (R Z1463 u84 84) 92),(R Z6927 u16 16),(R u92 (R Z1463 u84 84) 92),(R u92 (R Z1463 u84 84) 92)⟩,(R u120 Z2659 120),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨Z995,Z5960,Z995,Z995⟩,⟨Z1592,Z7208,Z1592,Z1592⟩,(R Z2993 u126 126),(R (R Z4989 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5061 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,Z6052,Z1089,Z1089⟩,⟨(R u64 Z1640 64),(R Z7307 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5275 u62 62) u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1163,Z6384,Z1163,Z1163⟩,⟨(R u107 Z2239 107),Z7496,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3491⟩,⟨⟨Z500,Z5521,Z500,Z500⟩,⟨Z1317,(R Z6766 u16 16),Z1317,Z1317⟩,(R u113 Z2513 113),Z3762⟩,⟨⟨Z776,(R (R (R Z5715 u62 62) u96 96) u126 126),Z776,Z776⟩,⟨Z1506,Z6978,Z1506,Z1506⟩,(R u120 Z2764 120),Z4512⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5114 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z6128,Z1106,Z1106⟩,⟨Z1784,(R Z7336 u16 16),Z1784,Z1784⟩,Z3211⟩,⟨⟨(R Z321 u8 8),(R (R Z5347 u84 84) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1187,Z6438,Z1187,Z1187⟩,⟨(R u107 Z2278 107),Z7541,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3551⟩,⟨⟨(R u107 Z548 107),(R (R Z5561 u102 102) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1348 92),Z6809,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u113 Z2550 113),Z3842⟩,⟨⟨Z908,(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),Z908,Z908⟩,⟨Z1533,Z7079,Z1533,Z1533⟩,(R u120 Z2870 120),(R (R (R Z4616 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5181 u62 62) u78 78) u126 126),Z87,Z87⟩,⟨Z1129,(R Z6240 u16 16),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7399,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3326⟩,⟨⟨(R u72 Z387 72),(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1212,Z6516,Z1212,Z1212⟩,⟨(R u109 Z2323 109),Z7625,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨(R u92 Z603 92),(R (R (R Z5615 u62 62) u96 96) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1394 92),Z6860,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u113 Z2605 113),(R Z4102 u112 112)⟩,⟨⟨Z960,(R (R (R Z5850 u62 62) u103 103) u126 126),Z960,Z960⟩,⟨Z1580,(R Z7184 u16 16),Z1580,Z1580⟩,Z2946,(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5230 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1147,Z6304,Z1147,Z1147⟩,⟨(R u43 Z2212 43),Z7431,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3433⟩,⟨⟨(R u65 Z434 65),(R Z5416 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1279,Z6692,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7679,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3684⟩,⟨⟨(R Z665 u78 78),(R (R Z5661 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1467,Z6933,Z1467,Z1467⟩,(R u49 Z2688 49),Z4318⟩,⟨⟨Z1002,Z5976,Z1002,Z1002⟩,⟨Z1612,Z7230,Z1612,Z1612⟩,(R Z2998 u126 126),(R Z5002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5074 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1094,Z6070,Z1094,Z1094⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7317 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u92 Z3094 92)⟩,⟨⟨Z247,(R (R (R Z5305 u62 62) u112 112) u126 126),Z247,Z247⟩,⟨Z1168,Z6402,Z1168,Z1168⟩,⟨(R u43 Z2243 43),Z7507,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3498⟩,⟨⟨(R Z507 u78 78),Z5531,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z6779,Z1327,Z1327⟩,Z2522,Z3774⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1515,Z7004,Z1515,Z1515⟩,Z2807,(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,(R Z6172 u16 16),Z1110,Z1110⟩,⟨(R Z1858 u40 40),(R Z7341 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z3250⟩,⟨⟨(R u72 Z332 72),(R (R Z5358 u84 84) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1191,Z6450,Z1191,Z1191⟩,⟨(R u45 Z2308 45),Z7569,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3561⟩,⟨⟨(R u107 Z557 107),(R (R Z5575 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,Z6820,Z1353,Z1353⟩,(R u113 Z2554 113),Z3849⟩,⟨⟨(R Z930 u84 84),(R (R (R (R Z5794 u62 62) u100 100) u102 102) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1567 u96 96) u126 126),Z7109,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,(R u120 (R u104 Z2878 104) 120),(R (R (R Z4666 u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5194 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R Z6248 u16 16),Z1133,Z1133⟩,⟨Z2175,Z7408,Z2175,Z2175⟩,Z3355⟩,⟨⟨(R u72 Z391 72),(R (R (R (R Z5388 u62 62) u84 84) u100 100) u126 126),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6588,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2327 109),Z7638,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3619⟩,⟨⟨(R u92 Z608 92),(R Z5626 u102 102),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1412,(R Z6901 u16 16),Z1412,Z1412⟩,(R u113 Z2617 113),(R (R (R Z4182 u62 62) u78 78) u126 126)⟩,⟨⟨(R Z983 u84 84),(R Z5856 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1584,Z7190,Z1584,Z1584⟩,Z2970,Z4924⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5245 u62 62) u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1151,Z6330,Z1151,Z1151⟩,⟨(R u43 Z2224 43),Z7442,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3452⟩,⟨⟨(R u65 Z449 65),(R (R Z5452 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,Z6719,Z1287,Z1287⟩,⟨(R u49 Z2490 49),Z7703,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5678 u62 62) u100 100) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1487,Z6942,Z1487,Z1487⟩,(R u113 Z2712 113),(R Z4392 u102 102)⟩,⟨⟨Z1044,Z6000,Z1044,Z1044⟩,⟨Z1616,Z7246,Z1616,Z1616⟩,(R u43 Z3018 43),(R (R Z5024 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5040 u62 62) u103 103) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,Z6032,Z1070,Z1070⟩,⟨(R Z1621 u96 96),(R Z7295 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z200 1),(R (R Z5256 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1156,Z6350,Z1156,Z1156⟩,⟨(R u107 Z2229 107),Z7458,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3462⟩,⟨⟨Z475,(R (R (R Z5479 u62 62) u100 100) u126 126),Z475,Z475⟩,⟨Z1305,Z6739,Z1305,Z1305⟩,⟨(R u49 Z2505 49),Z7777,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨(R Z749 u16 16),(R Z5699 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1494,Z6954,Z1494,Z1494⟩,(R u113 Z2720 113),(R (R Z4464 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,Z6092,Z1099,Z1099⟩,⟨Z1756,(R Z7327 u16 16),Z1756,Z1756⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z270 u8 8),(R Z5328 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1178,Z6418,Z1178,Z1178⟩,⟨(R u43 Z2248 43),Z7517,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3524⟩,⟨⟨Z512,(R (R Z5542 u96 96) u100 100),Z512,Z512⟩,⟨Z1339,Z6791,Z1339,Z1339⟩,(R u49 Z2527 49),Z3813⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5752 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1520,(R Z7054 u16 16),Z1520,Z1520⟩,(R u120 Z2820 120),(R (R (R Z4582 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5151 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,Z6186,Z1115,Z1115⟩,⟨(R Z1965 u40 40),(R Z7365 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1196,Z6468,Z1196,Z1196⟩,⟨(R u109 Z2313 109),Z7579,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3578⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5585,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),Z6834,(R Z1382 u28 28),(R Z1382 u28 28)⟩,Z2575,Z3868⟩,⟨⟨Z936,(R (R (R Z5816 u62 62) u100 100) u126 126),Z936,Z936⟩,⟨Z1573,Z7142,Z1573,Z1573⟩,(R u49 Z2902 49),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5207 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R Z6276 u16 16),Z1139,Z1139⟩,⟨Z2200,Z7418,Z2200,Z2200⟩,Z3378⟩,⟨⟨(R u72 Z396 72),(R (R (R (R Z5401 u62 62) u84 84) u103 103) u126 126),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z6616,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u45 Z2334 45),Z7656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3641⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z6923 u16 16),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,(R Z2651 u56 56),(R Z4234 u112 112)⟩,⟨⟨Z990,(R (R (R Z5868 u62 62) u112 112) u126 126),Z990,Z990⟩,⟨Z1589,Z7200,Z1589,Z1589⟩,Z2986,(R (R Z4964 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5056 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,Z6044,Z1077,Z1077⟩,⟨Z1627,(R Z7302 u16 16),Z1627,Z1627⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z226 65),(R (R Z5266 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,Z6366,Z1160,Z1160⟩,⟨(R u107 Z2235 107),Z7481,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467⟩,⟨⟨Z484,(R (R Z5506 u62 62) u126 126),Z484,Z484⟩,⟨Z1314,Z6757,Z1314,Z1314⟩,⟨(R u113 Z2510 113),Z7791,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨Z773,(R (R Z5707 u62 62) u126 126),Z773,Z773⟩,⟨Z1498,Z6973,Z1498,Z1498⟩,Z2734,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5104 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z6118,Z1103,Z1103⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z7332 u16 16),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z5338 u62 62) u84 84) u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1183,Z6430,Z1183,Z1183⟩,⟨(R u43 Z2252 43),Z7535,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3546⟩,⟨⟨(R u107 Z542 107),(R Z5550 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1345 92),Z6798,(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u49 Z2531 49),Z3823⟩,⟨⟨Z905,(R (R (R (R Z5766 u62 62) u96 96) u102 102) u126 126),Z905,Z905⟩,⟨Z1527,Z7068,Z1527,Z1527⟩,(R Z2839 u103 103),(R (R Z4592 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5166 u78 78) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z6220,Z1126,Z1126⟩,⟨(R Z2021 u40 40),(R Z7390 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u72 Z384 72),(R (R (R Z5375 u84 84) u96 96) u103 103),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1201,Z6488,Z1201,Z1201⟩,⟨(R u109 Z2320 109),Z7601,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3595⟩,⟨⟨(R u92 Z594 92),(R (R Z5606 u62 62) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),Z6852,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨Z957,(R (R (R Z5837 u62 62) u102 102) u126 126),Z957,Z957⟩,⟨Z1577,(R Z7177 u16 16),Z1577,Z1577⟩,(R u113 Z2934 113),(R (R Z4724 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5223,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z6296,Z1143,Z1143⟩,⟨Z2204,Z7426,Z2204,Z2204⟩,Z3417⟩,⟨⟨(R u72 Z400 72),(R (R (R (R Z5410 u62 62) u84 84) u112 112) u126 126),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1275,Z6676,Z1275,Z1275⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7664,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3675⟩,⟨⟨(R u109 Z660 109),(R (R Z5652 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),(R Z6928 u16 16),(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,(R u120 Z2665 120),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨Z996,(R Z5968 u16 16),Z996,Z996⟩,⟨Z1609,Z7210,Z1609,Z1609⟩,(R Z2994 u126 126),(R Z4992 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5063 u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,Z6056,Z1090,Z1090⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z7308 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u92 Z3082 92)⟩,⟨⟨(R u65 Z237 65),(R Z5276 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,Z6388,Z1164,Z1164⟩,⟨(R u107 Z2240 107),Z7503,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3493⟩,⟨⟨Z501,(R Z5522 u96 96),Z501,Z501⟩,⟨Z1324,(R Z6767 u16 16),Z1324,Z1324⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨(R u72 Z808 72),(R Z5716 u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1507,Z6980,Z1507,Z1507⟩,(R u120 Z2773 120),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5116 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z6140,Z1107,Z1107⟩,⟨(R u43 Z1789 43),(R Z7338 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1188,Z6440,Z1188,Z1188⟩,⟨(R u45 Z2299 45),Z7558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3553⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5564 u62 62) u102 102) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1349 92),Z6810,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u113 Z2551 113),Z3845⟩,⟨⟨Z926,(R (R (R Z5786 u62 62) u96 96) u126 126),Z926,Z926⟩,⟨Z1536,Z7083,Z1536,Z1536⟩,(R u120 (R u104 Z2872 104) 120),(R Z4620 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5185 u62 62) u78 78) u112 112) u126 126),Z88,Z88⟩,⟨Z1130,(R Z6242 u16 16),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7400,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3328⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z5381 u84 84) u96 96),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R Z1222 u8 8),Z6524,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2324 109),Z7634,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨(R u92 Z605 92),(R Z5616 u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1395 92),Z6876,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2613 113),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z980,(R (R (R Z5852 u62 62) u103 103) u126 126),Z980,Z980⟩,⟨Z1581,(R Z7185 u16 16),Z1581,Z1581⟩,Z2962,(R (R Z4732 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5233 u62 62) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z6308,Z1148,Z1148⟩,⟨(R u43 Z2213 43),Z7432,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3434⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1281,Z6696,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7680,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3686⟩,⟨⟨Z688,Z5662,Z688,Z688⟩,⟨Z1468,Z6934,Z1468,Z1468⟩,(R u49 Z2693 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z1005,Z5978,Z1005,Z1005⟩,⟨Z1613,Z7231,Z1613,Z1613⟩,Z2999,(R (R Z5010 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5075 u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z6072,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7320 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u92 Z3098 92)⟩,⟨⟨Z256,(R (R Z5310 u62 62) u126 126),Z256,Z256⟩,⟨Z1170,Z6404,Z1170,Z1170⟩,⟨(R u43 Z2244 43),Z7508,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3500⟩,⟨⟨(R Z508 u78 78),(R Z5532 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1334 92),Z6780,(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u49 Z2523 49),Z3799⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5741 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1516,Z7005,Z1516,Z1516⟩,(R Z2809 u56 56),(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5138 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z6176,Z1111,Z1111⟩,⟨(R Z1863 u40 40),(R Z7344 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z3252⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1192,Z6452,Z1192,Z1192⟩,⟨(R u45 Z2309 45),Z7570,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3572⟩,⟨⟨(R u107 Z558 107),(R Z5578 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1358,Z6821,Z1358,Z1358⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨(R Z931 u84 84),(R (R Z5795 u100 100) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z7119,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u120 Z2879 120),(R (R (R Z4668 u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5197 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R Z6252 u16 16),Z1135,Z1135⟩,⟨Z2176,Z7409,Z2176,Z2176⟩,Z3357⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5391 u84 84) u102 102),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6592,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2328 109),Z7641,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨(R u92 Z610 92),(R (R (R Z5630 u62 62) u102 102) u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1442 92),(R Z6917 u16 16),(R u92 Z1442 92),(R u92 Z1442 92)⟩,Z2626,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩,⟨⟨(R Z984 u84 84),(R (R Z5860 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1585,Z7191,Z1585,Z1585⟩,(R Z2971 u62 62),(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5247,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1152,Z6332,Z1152,Z1152⟩,⟨(R u43 Z2225 43),Z7453,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3454⟩,⟨⟨Z455,(R (R Z5462 u62 62) u126 126),Z455,Z455⟩,⟨Z1290,Z6722,Z1290,Z1290⟩,⟨(R u49 Z2491 49),Z7724,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3710⟩,⟨⟨Z696,(R (R (R Z5685 u62 62) u102 102) u126 126),Z696,Z696⟩,⟨Z1488,Z6943,Z1488,Z1488⟩,(R u113 Z2713 113),(R Z4402 u112 112)⟩,⟨⟨Z1063,Z6010,Z1063,Z1063⟩,⟨Z1617,Z7257,Z1617,Z1617⟩,(R u107 Z3028 107),(R Z5030 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5045 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1071,Z6036,Z1071,Z1071⟩,⟨(R Z1622 u96 96),(R Z7296 u16 16),(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z206 1),Z5257,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1157,Z6352,Z1157,Z1157⟩,⟨(R u107 Z2230 107),Z7459,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3463⟩,⟨⟨Z478,(R (R (R Z5492 u62 62) u103 103) u126 126),Z478,Z478⟩,⟨Z1307,Z6740,Z1307,Z1307⟩,⟨(R u113 Z2506 113),Z7778,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737⟩,⟨⟨Z756,(R (R (R Z5700 u62 62) u112 112) u126 126),Z756,Z756⟩,⟨Z1495,Z6959,Z1495,Z1495⟩,(R u113 Z2725 113),Z4468⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5087 u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z6096,Z1100,Z1100⟩,⟨Z1777,(R Z7328 u16 16),Z1777,Z1777⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z273 u8 8),(R Z5329 u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1179,Z6420,Z1179,Z1179⟩,⟨(R u43 Z2249 43),Z7531,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3525⟩,⟨⟨(R u43 Z519 43),(R (R Z5546 u96 96) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1342,Z6793,Z1342,Z1342⟩,(R u49 Z2528 49),Z3816⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5753 u96 96) u100 100) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1521,(R Z7056 u16 16),Z1521,Z1521⟩,(R u120 Z2822 120),(R (R (R Z4583 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,Z6188,Z1122,Z1122⟩,⟨(R Z2017 u40 40),(R Z7366 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3263⟩,⟨⟨(R u72 Z381 72),(R Z5372 u84 84),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1197,Z6476,Z1197,Z1197⟩,⟨(R u109 Z2315 109),Z7583,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3589⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5586 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z6848,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨Z941,(R (R (R Z5826 u62 62) u102 102) u126 126),Z941,Z941⟩,⟨Z1574,(R Z7173 u16 16),Z1574,Z1574⟩,(R u113 Z2921 113),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R Z6280 u16 16),Z1140,Z1140⟩,⟨Z2201,Z7419,Z2201,Z2201⟩,Z3380⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z5402 u84 84) u103 103),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1254,Z6620,Z1254,Z1254⟩,⟨(R u45 Z2336 45),Z7657,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3653⟩,⟨⟨(R u45 Z634 45),(R Z5646 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),(R Z6924 u16 16),(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,(R Z2653 u56 56),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z992,(R (R Z5872 u62 62) u126 126),Z992,Z992⟩,⟨Z1590,Z7203,Z1590,Z1590⟩,Z2987,(R Z4969 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5057 u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1078,Z6048,Z1078,Z1078⟩,⟨(R u64 Z1629 64),(R Z7303 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,Z3052⟩,⟨⟨(R u65 Z227 65),Z5267,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z6368,Z1161,Z1161⟩,⟨(R u107 Z2236 107),Z7489,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3488⟩,⟨⟨Z489,(R (R Z5508 u62 62) u126 126),Z489,Z489⟩,⟨Z1315,Z6762,Z1315,Z1315⟩,⟨(R u113 Z2511 113),Z7846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3760⟩,⟨⟨Z774,(R (R Z5708 u96 96) u100 100),Z774,Z774⟩,⟨Z1499,Z6975,Z1499,Z1499⟩,(R (R Z2756 u56 56) u62 62),(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5105 u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,Z6120,Z1104,Z1104⟩,⟨(R Z1781 u100 100),(R Z7334 u16 16),(R Z1781 u100 100),(R Z1781 u100 100)⟩,(R u109 Z3150 109)⟩,⟨⟨Z300,(R Z5339 u84 84),Z300,Z300⟩,⟨Z1185,Z6432,Z1185,Z1185⟩,⟨(R u107 Z2271 107),Z7536,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3547⟩,⟨⟨(R u107 Z545 107),(R (R Z5554 u100 100) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1346 92),Z6801,(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u49 Z2532 49),Z3825⟩,⟨⟨Z906,(R (R (R (R Z5772 u62 62) u96 96) u103 103) u126 126),Z906,Z906⟩,⟨Z1530,Z7069,Z1530,Z1530⟩,(R u120 Z2867 120),(R (R Z4602 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R Z6236 u16 16),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u72 Z385 72),(R (R (R Z5377 u84 84) u96 96) u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1203,Z6504,Z1203,Z1203⟩,⟨(R u109 Z2321 109),Z7602,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3601⟩,⟨⟨(R u92 Z597 92),(R (R Z5612 u96 96) u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1390 92),Z6853,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨Z958,(R (R (R Z5841 u62 62) u103 103) u126 126),Z958,Z958⟩,⟨Z1578,(R Z7179 u16 16),Z1578,Z1578⟩,(R u113 Z2937 113),Z4726⟩⟩,⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨Z1144,Z6298,Z1144,Z1144⟩,⟨Z2205,Z7429,Z2205,Z2205⟩,Z3418⟩,⟨⟨(R u1 Z414 1),(R (R Z5411 u84 84) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1276,Z6682,Z1276,Z1276⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7665,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3680⟩,⟨⟨(R u109 Z663 109),(R Z5653 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R Z6929 u16 16),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,(R (R Z2678 u84 84) u100 100),(R (R (R Z4308 u62 62) u84 84) u126 126)⟩,⟨⟨Z999,Z5970,Z999,Z999⟩,⟨Z1610,Z7227,Z1610,Z1610⟩,(R Z2995 u126 126),(R Z4997 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5067 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z6060,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7311 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u65 Z239 65),(R (R Z5301 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1166,Z6392,Z1166,Z1166⟩,⟨(R u107 Z2241 107),Z7504,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3495⟩,⟨⟨Z505,(R Z5527 u112 112),Z505,Z505⟩,⟨Z1325,(R Z6770 u16 16),Z1325,Z1325⟩,(R u113 Z2519 113),Z3764⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z5723 u62 62) u100 100) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1513,Z6987,Z1513,Z1513⟩,(R (R Z2785 u102 102) u126 126),(R Z4520 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z6144,Z1108,Z1108⟩,⟨(R (R Z1833 u100 100) u103 103),(R Z7339 u16 16),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,Z3237⟩,⟨⟨(R u72 Z329 72),(R Z5352 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1189,Z6442,Z1189,Z1189⟩,⟨(R u45 Z2300 45),Z7559,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3557⟩,⟨⟨(R u107 Z554 107),(R (R Z5567 u103 103) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1351,Z6813,Z1351,Z1351⟩,(R u113 Z2552 113),Z3847⟩,⟨⟨Z927,(R (R (R Z5788 u62 62) u96 96) u126 126),Z927,Z927⟩,⟨(R Z1541 u62 62),Z7086,(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u120 Z2873 120),(R (R (R Z4644 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R Z6244 u16 16),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7402,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3339⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z5384 u84 84) u100 100),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R Z1223 u56 56),Z6572,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2325 109),Z7635,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩,⟨⟨Z606,(R (R Z5617 u100 100) u102 102),Z606,Z606⟩,⟨Z1397,(R Z6885 u16 16),Z1397,Z1397⟩,(R u113 Z2614 113),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z981,(R Z5854 u112 112),Z981,Z981⟩,⟨Z1582,(R Z7186 u16 16),Z1582,Z1582⟩,(R Z2968 u62 62),(R (R Z4911 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5234,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1149,Z6316,Z1149,Z1149⟩,⟨(R u43 Z2214 43),Z7435,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3439⟩,⟨⟨(R u65 Z440 65),(R (R Z5429 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1284,(R Z6715 u16 16),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7697,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3688⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5670 u62 62) u96 96) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1471,Z6937,Z1471,Z1471⟩,(R u49 Z2694 49),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z1008,Z5980,Z1008,Z1008⟩,⟨Z1614,Z7236,Z1614,Z1614⟩,(R u43 Z3009 43),(R (R Z5016 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5076 u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,Z6076,Z1096,Z1096⟩,⟨Z1742,(R Z7321 u16 16),Z1742,Z1742⟩,(R Z3099 u128 128)⟩,⟨⟨Z265,(R (R Z5312 u62 62) u126 126),Z265,Z265⟩,⟨Z1173,Z6406,Z1173,Z1173⟩,⟨(R u43 Z2245 43),Z7509,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3506⟩,⟨⟨Z509,(R Z5537 u112 112),Z509,Z509⟩,⟨(R u92 Z1335 92),Z6781,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u49 Z2524 49),Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5745 u62 62) u112 112) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1517,Z7006,Z1517,Z1517⟩,(R u120 Z2815 120),(R (R Z4556 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5143 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z6180,Z1112,Z1112⟩,⟨(R u45 Z1892 45),(R Z7351 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z340,(R (R Z5363 u84 84) u96 96),Z340,Z340⟩,⟨Z1193,Z6460,Z1193,Z1193⟩,⟨(R u45 Z2310 45),Z7571,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3574⟩,⟨⟨Z559,(R (R (R Z5579 u62 62) u112 112) u126 126),Z559,Z559⟩,⟨Z1360,Z6824,Z1360,Z1360⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5805 u62 62) u100 100) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z7137,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u120 (R u104 Z2882 104) 120),(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5198 u84 84) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z6260 u16 16),Z1136,Z1136⟩,⟨Z2177,Z7411,Z2177,Z2177⟩,Z3359⟩,⟨⟨(R u72 Z393 72),(R (R (R Z5392 u84 84) u102 102) u112 112),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u72 Z1230 72),Z6594,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z2330 45),Z7652,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3632⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5636 u62 62) u103 103) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1443 92),(R Z6918 u16 16),(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2628,(R Z4188 u78 78)⟩,⟨⟨(R Z985 u84 84),(R (R Z5862 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1586,Z7193,Z1586,Z1586⟩,Z2975,(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5248 u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1153,Z6338,Z1153,Z1153⟩,⟨(R u107 Z2226 107),Z7454,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3456⟩,⟨⟨Z459,Z5463,Z459,Z459⟩,⟨Z1301,Z6726,Z1301,Z1301⟩,⟨(R u49 Z2495 49),Z7725,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3712⟩,⟨⟨Z724,(R (R Z5688 u103 103) u112 112),Z724,Z724⟩,⟨Z1489,Z6944,Z1489,Z1489⟩,(R u113 Z2714 113),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨Z1064,Z6012,Z1064,Z1064⟩,⟨Z1618,Z7263,Z1618,Z1618⟩,(R u107 Z3031 107),(R (R Z5031 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5049 u62 62) u112 112) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R Z6040 u16 16),Z1072,Z1072⟩,⟨(R Z1623 u96 96),(R Z7298 u16 16),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z221 65),(R Z5258 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z6356,Z1158,Z1158⟩,⟨(R u107 Z2233 107),Z7479,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3464⟩,⟨⟨Z480,(R (R Z5497 u62 62) u126 126),Z480,Z480⟩,⟨Z1312,Z6749,Z1312,Z1312⟩,⟨(R u113 Z2507 113),Z7787,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨Z758,(R Z5701 u112 112),Z758,Z758⟩,⟨Z1496,Z6962,Z1496,Z1496⟩,(R u113 Z2726 113),(R Z4476 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5089 u78 78),Z35,Z35⟩,⟨Z1101,Z6112,Z1101,Z1101⟩,⟨(R (R Z1778 u100 100) u102 102),(R Z7329 u16 16),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u72 Z276 72),(R (R Z5330 u84 84) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1181,Z6422,Z1181,Z1181⟩,⟨(R u43 Z2250 43),Z7532,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3540⟩,⟨⟨(R u43 Z522 43),(R Z5548 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1343,Z6794,Z1343,Z1343⟩,(R u49 Z2529 49),Z3817⟩,⟨⟨Z883,(R (R Z5755 u96 96) u100 100),Z883,Z883⟩,⟨Z1522,(R Z7059 u16 16),Z1522,Z1522⟩,Z2828,(R (R (R Z4584 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5156 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,Z6198,Z1123,Z1123⟩,⟨(R Z2018 u40 40),(R Z7367 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u72 Z382 72),(R (R (R Z5373 u84 84) u96 96) u100 100),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1198,Z6480,Z1198,Z1198⟩,⟨(R u109 Z2316 109),Z7597,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3591⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5596 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z6849,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2579 49),Z3880⟩,⟨⟨Z944,(R (R (R (R Z5830 u62 62) u102 102) u112 112) u126 126),Z944,Z944⟩,⟨Z1575,(R Z7175 u16 16),Z1575,Z1575⟩,(R u113 Z2924 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5220 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R Z6284 u16 16),Z1141,Z1141⟩,⟨Z2202,Z7423,Z2202,Z2202⟩,Z3382⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1255,Z6624,Z1255,Z1255⟩,⟨(R u45 Z2338 45),Z7658,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),(R (R Z5650 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z6925 u16 16),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,(R Z2654 u56 56),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z993,Z5956,Z993,Z993⟩,⟨Z1591,Z7206,Z1591,Z1591⟩,Z2988,(R (R Z4977 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5059 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z6050,Z1083,Z1083⟩,⟨(R u64 Z1634 64),(R Z7305 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u65 Z232 65),(R Z5271 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1162,Z6372,Z1162,Z1162⟩,⟨(R u107 Z2237 107),Z7492,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3489⟩,⟨⟨Z495,(R (R Z5519 u62 62) u126 126),Z495,Z495⟩,⟨Z1316,(R Z6764 u16 16),Z1316,Z1316⟩,(R u113 Z2512 113),Z3761⟩,⟨⟨Z775,(R Z5711 u96 96),Z775,Z775⟩,⟨Z1503,Z6977,Z1503,Z1503⟩,(R Z2757 u56 56),Z4510⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z6124,Z1105,Z1105⟩,⟨(R Z1782 u102 102),(R Z7335 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u109 Z3151 109)⟩,⟨⟨Z320,(R Z5346 u84 84),Z320,Z320⟩,⟨Z1186,Z6434,Z1186,Z1186⟩,⟨(R u107 Z2272 107),Z7537,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3550⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5557 u62 62) u100 100) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1347 92),Z6806,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u113 Z2549 113),Z3830⟩,⟨⟨Z907,(R (R (R Z5777 u62 62) u96 96) u126 126),Z907,Z907⟩,⟨Z1531,Z7073,Z1531,Z1531⟩,(R u120 (R u104 Z2869 104) 120),(R (R (R Z4614 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5176 u62 62) u78 78) u103 103) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z6238 u16 16),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7398,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3317⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5379 u84 84) u96 96),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1206,Z6514,Z1206,Z1206⟩,⟨(R u109 Z2322 109),Z7624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩,⟨⟨(R u92 Z599 92),(R Z5614 u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1391 92),Z6854,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u113 Z2604 113),(R Z4084 u96 96)⟩,⟨⟨Z959,(R (R (R (R Z5845 u62 62) u103 103) u112 112) u126 126),Z959,Z959⟩,⟨Z1579,(R Z7183 u16 16),Z1579,Z1579⟩,Z2942,Z4728⟩⟩,⟨⟨⟨Z161,(R Z5225 u96 96),Z161,Z161⟩,⟨Z1145,Z6302,Z1145,Z1145⟩,⟨Z2206,Z7430,Z2206,Z2206⟩,Z3432⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1278,Z6684,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7671,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3682⟩,⟨⟨(R u109 Z664 109),(R Z5658 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R Z6930 u16 16),Z1466,Z1466⟩,(R u49 Z2682 49),(R Z4312 u84 84)⟩,⟨⟨Z1001,Z5972,Z1001,Z1001⟩,⟨Z1611,Z7229,Z1611,Z1611⟩,(R Z2997 u126 126),(R (R Z5000 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z6068,Z1093,Z1093⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7312 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u92 Z3093 92)⟩,⟨⟨Z244,(R Z5304 u112 112),Z244,Z244⟩,⟨Z1167,Z6396,Z1167,Z1167⟩,⟨Z2242,Z7505,Z2242,Z2242⟩,Z3496⟩,⟨⟨(R Z506 u78 78),(R (R Z5530 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R Z6774 u16 16),Z1326,Z1326⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1514,Z7002,Z1514,Z1514⟩,Z2787,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5128 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z6160,Z1109,Z1109⟩,⟨Z1853,(R Z7340 u16 16),Z1853,Z1853⟩,Z3248⟩,⟨⟨(R u72 Z331 72),(R (R Z5353 u84 84) u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1190,Z6444,Z1190,Z1190⟩,⟨(R u45 Z2301 45),Z7567,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3560⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5570 u62 62) u103 103) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1352,Z6815,Z1352,Z1352⟩,(R u113 Z2553 113),Z3848⟩,⟨⟨Z928,(R (R (R Z5791 u100 100) u102 102) u112 112),Z928,Z928⟩,⟨Z1550,Z7098,Z1550,Z1550⟩,(R u120 (R u104 Z2876 104) 120),(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,(R Z6246 u16 16),Z1132,Z1132⟩,⟨Z2155,Z7406,Z2155,Z2155⟩,Z3351⟩,⟨⟨(R u72 Z390 72),(R (R (R Z5385 u84 84) u100 100) u112 112),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6574,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2326 109),Z7636,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3618⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5623 u62 62) u100 100) u126 126),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1403,Z6892,Z1403,Z1403⟩,(R u113 Z2616 113),Z4120⟩,⟨⟨Z982,(R (R (R Z5855 u62 62) u112 112) u126 126),Z982,Z982⟩,⟨Z1583,Z7188,Z1583,Z1583⟩,(R Z2969 u62 62),(R (R (R Z4919 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5236,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1150,Z6320,Z1150,Z1150⟩,⟨(R u43 Z2223 43),Z7439,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3451⟩,⟨⟨(R u65 Z446 65),(R (R Z5441 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1286,Z6717,Z1286,Z1286⟩,⟨(R (R Z2457 u16 16) u40 40),Z7702,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3707⟩,⟨⟨(R Z694 u16 16),(R Z5671 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,Z6941,Z1477,Z1477⟩,(R u113 Z2708 113),Z4374⟩,⟨⟨Z1042,Z5984,Z1042,Z1042⟩,⟨Z1615,Z7239,Z1615,Z1615⟩,(R u43 Z3015 43),(R (R (R Z5019 u62 62) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,Z6084,Z1097,Z1097⟩,⟨Z1754,(R Z7323 u16 16),Z1754,Z1754⟩,Z3105⟩,⟨⟨Z267,(R (R (R Z5325 u62 62) u84 84) u126 126),Z267,Z267⟩,⟨Z1175,Z6414,Z1175,Z1175⟩,⟨(R u43 Z2246 43),Z7510,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3517⟩,⟨⟨(R Z510 u78 78),(R (R Z5540 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1336 92),Z6784,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u49 Z2525 49),Z3810⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5750 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1518,Z7007,Z1518,Z1518⟩,(R u120 Z2817 120),(R (R Z4560 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z6182,Z1113,Z1113⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z7362 u16 16),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,(R Z3260 u128 128)⟩,⟨⟨Z343,(R (R Z5366 u84 84) u103 103),Z343,Z343⟩,⟨Z1194,Z6464,Z1194,Z1194⟩,⟨(R u45 Z2311 45),Z7573,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3575⟩,⟨⟨Z565,(R Z5580 u112 112),Z565,Z565⟩,⟨Z1371,Z6826,Z1371,Z1371⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R Z933 u84 84),(R (R (R (R Z5809 u62 62) u100 100) u112 112) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z7140,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u120 (R u104 Z2885 104) 120),Z4692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5203 u84 84) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R Z6264 u16 16),Z1137,Z1137⟩,⟨Z2178,Z7414,Z2178,Z2178⟩,Z3372⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R (R (R Z5395 u62 62) u84 84) u102 102) u126 126),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u120 Z1231 120),Z6604,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z2331 45),Z7653,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3637⟩,⟨⟨Z613,(R (R Z5641 u62 62) u126 126),Z613,Z613⟩,⟨(R u92 Z1449 92),(R Z6919 u16 16),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R Z2649 u56 56),(R Z4220 u100 100)⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5866 u62 62) u112 112) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1587,Z7195,Z1587,Z1587⟩,Z2976,(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5253 u112 112),Z194,Z194⟩,⟨Z1154,Z6340,Z1154,Z1154⟩,⟨(R u107 Z2227 107),Z7456,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3458⟩,⟨⟨Z471,(R (R (R Z5471 u62 62) u96 96) u126 126),Z471,Z471⟩,⟨Z1302,Z6735,Z1302,Z1302⟩,⟨(R u49 Z2496 49),Z7771,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3715⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5691 u62 62) u103 103) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,Z6947,Z1490,Z1490⟩,(R u113 Z2718 113),Z4420⟩,⟨⟨Z1065,Z6016,Z1065,Z1065⟩,⟨(R Z1619 u96 96),(R Z7293 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u107 Z3033 107),(R (R (R Z5034 u62 62) u102 102) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22576 ok22576)
