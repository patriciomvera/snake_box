import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s24310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861569552) (lf 57349) (lf 57349)) (node (lf 88521290481808) (lf 783718697226534940) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228243487) (lf 122605076414478) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 107762877497392) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869320014209028) (lf 900827139132686376) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 1116985077168144414) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 1044957721713770556) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 8560136018197622521894) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 1116976280135467024) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 1008901985585709100) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632852) (lf 6936642381429482881036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148553160883421374)) (node (node (lf 954862087250813060) (lf 954846689523630104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 1117004869988352054) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 846754799298215950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797))) (node (node (node (lf 1335435) (lf 954852741401444376) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 139649519812636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 14966587448) (lf 4228325425) (lf 4228325425)) (node (lf 13282128667113555558440) (lf 747687703466000420) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767399558) (lf 123156846370860) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 1008906382692761630) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 630578719991365640) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 9002857878166480322602) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 1116979578670399504) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 1144026467081486380) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777875) (lf 6936714439023520940044) (lf 1777875) (lf 1777875)) (lf 3440913)) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 139653010751560) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 738671706507608084) (lf 1827023) (lf 1827023)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 109962102112284) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 136351521865756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 1071979318001647654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150634525732254580904) (lf 801730897383931940) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 24740957921293) (lf 927848737836482614) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 747672308692598792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1103514964915290292) (lf 104458973855792) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 79724190736521) (lf 1008901983706660880) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1008918478394589230) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 882782497342357516) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 1269787) (lf 1008905282778464280) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 139653010849876) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 855765297222058004) (lf 1876131) (lf 1876131)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 878297595452440606) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 139651667558428) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 127558314950704) (lf 13893181639) (lf 13893181639)) (node (lf 13429720636300764741676) (lf 1062939679261327396) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918813498284261508) (lf 139651802751054) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 1008916278968647720) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998018190) (lf 8560136001704948105224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905708437720) (lf 882808886426894396) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46732801155093) (lf 7822347307946563190800) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 1144014372990271540) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007643) (lf 666610813934665742) (lf 1007643) (lf 1007643)) (lf 3227943)) (node (node (lf 10551960982613777399830) (lf 1008922874964770840) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126003272882405530) (lf 1062972116733624328) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7315693637) (lf 91270202982438) (lf 7315693637) (lf 7315693637)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 878297594512916496) (lf 155655) (lf 155655)) (node (lf 123156108083344) (lf 927833887449874460) (lf 123156108083344) (lf 123156108083344)) (node (lf 17114325175) (lf 1044957718626762766) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 130852622024752) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 783720904101576748) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 1116987276191432734) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1071979319612260414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9372022478413690945710) (lf 882798990016774186) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113810124955787) (lf 783705503086903312) (lf 113810124955787) (lf 113810124955787)) (node (lf 25841409253391) (lf 7527082324569524437036) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406084) (lf 87970325856268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326211)) (node (node (lf 3691241495) (lf 6346391613663047041048) (lf 3691241495) (lf 3691241495)) (node (lf 99517816152213) (lf 1117005969499996214) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 8560136005003482988558) (lf 6241820701) (lf 6241820701)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 139648916717592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 918829986595848220) (lf 99517145063557) (lf 99517145063557)) (node (lf 499769) (lf 122606552743972) (lf 499769) (lf 499769)) (node (lf 15638257865) (lf 7010528450110397169700) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 139651064365100) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 7822338308443889827870) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 765699906710355976) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852433461) (lf 103358120001584) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854089) (lf 6641584550441164013584) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 1144027566593130540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777815) (lf 747674507715854348) (lf 1777815) (lf 1777815)) (lf 3178773)) (node (node (lf 10330573028832560988168) (lf 6420241640352802766872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407757334) (lf 1117009269511323724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1013431976714764448) (lf 765693303735009300) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408201))) (node (node (node (lf 11074117765) (lf 113260637044764) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 954863182198259740) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 1004407181917274154) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960235) (lf 846766893926121508) (lf 16040960235) (lf 16040960235))) (node (node (lf 80999653353768227677749252) (lf 136352529563702) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 7822194198753371848744) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 6936741458422261956616) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 1062977062656868400) (lf 17114800375) (lf 17114800375))) (node (node (lf 79724123619464) (lf 1116991673298485264) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289920812058490978322) (lf 1117005968963125294) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16711885013) (lf 846753699786588172) (lf 16711885013) (lf 16711885013)) (lf 3408159)) (node (node (lf 10671579283) (lf 1116992773347000344) (lf 10671579283) (lf 10671579283)) (node (lf 3825541145) (lf 1004379691844468744) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 8707709960891962720276) (lf 1990891) (lf 1990891)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 139651801792540) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 122607492333618) (lf 13893165191) (lf 13893165191)) (node (lf 15906676909) (lf 91263223595046) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 136353670520916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 1008919577503580200) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523123217) (lf 855758701360300040) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816755) (lf 8707908141265799938108) (lf 17114816755) (lf 17114816755))) (node (node (lf 83418980840616371454885892) (lf 1144030863249014800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 1117004869854134324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 846764700405825550) (lf 1810635) (lf 1810635)) (lf 3244331)) (node (node (lf 88521357615247) (lf 139653010358296) (lf 88521357615247) (lf 88521357615247)) (node (lf 499765) (lf 1004392886252634124) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 93469226237994) (lf 6778560549) (lf 6778560549)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 927848735286345744) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 139649251344412) (lf 417827) (lf 417827)) (node (lf 105015642808479) (lf 122605479002132) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040911015) (lf 855787294031331388) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 900814494413422636) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 1144009973467299870) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 1062977070374420584) (lf 5302231115) (lf 5302231115)) (node (lf 15973843176) (lf 1098971775351783466) (lf 15973843176) (lf 15973843176))) (node (node (lf 113811198697607) (lf 918813493921284112) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105904807) (lf 1008906383632285740) (lf 105015105904807) (lf 105015105904807)) (node (lf 9003002017000365523092) (lf 882793497290637324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 12282175639) (lf 7526983234382605828120) (lf 12282175639) (lf 12282175639)) (node (lf 134702859460773) (lf 136354475720758) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305045) (lf 1062927584633421838) (lf 15101305045) (lf 15101305045)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 92369915805724) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 136351119163420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1044957720103157796) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 801730896981262372) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 123156980588590) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 1117005967889383454) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 6125057697579801018376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706483601589) (lf 127550328602672) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361882121) (lf 1144006673992843280) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719401) (lf 136354475638828) (lf 3288719401) (lf 3288719401)) (node (lf 2023647) (lf 7010528436916257636364) (lf 2023647) (lf 2023647)) (lf 3375385)) (node (node (lf 88520954912905) (lf 1144008873553002520) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 139654621397068) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 81367618945044) (lf 843877) (lf 843877)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 15033720860) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 918844280247222300) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172896167502018) (lf 1099000916034355242) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846282987) (lf 1098968476816965668) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136398098436) (lf 927853686511222860) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 1008901985317273640) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 74772159791112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 855787287454646328) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 1116992772810129424) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 1144030865262280750) (lf 16308936883) (lf 16308936883)) (node (lf 15101272217) (lf 846753701128798220) (lf 15101272217) (lf 15101272217)) (lf 3522847)) (node (node (lf 1269899) (lf 1117002668951797784) (lf 1269899) (lf 1269899)) (node (lf 16845873331) (lf 1004392885984198664) (lf 16845873331) (lf 16845873331)) (node (lf 1990819) (lf 747687708834709540) (lf 1990819) (lf 1990819)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 123156242350110) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 16644833308) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 122608297689144) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493627318318) (lf 1044926379994775590) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 43433863553039) (lf 16644833475) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877763674276) (lf 136354475606056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1745107) (lf 639588116121894924) (lf 1745107) (lf 1745107)) (lf 2056427)) (node (node (lf 99516071190661) (lf 711652306021744664) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538930286613) (lf 1117005969365778484) (lf 33538930286613) (lf 33538930286613)) (node (lf 2056415) (lf 6936723447322287325198) (lf 2056415) (lf 2056415)) (lf 3506479)) (node (node (lf 8191210140627843104918) (lf 819741997224149020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074925) (lf 950362884863918092) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 1044928582776586282) (lf 15638241445) (lf 15638241445)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 107212584484888) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 918828887084204060) (lf 1466531) (lf 1466531)) (node (lf 1144019320927797406) (lf 122606687879206) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1908841) (lf 882809991307231294) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 927836092177694764) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 1144013272002232350) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 5239505895649074839560) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 846770193803214890) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 139647640633360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746027) (lf 1117002670293975084) (lf 131404458746027) (lf 131404458746027)) (node (lf 974919) (lf 1098966279404814348) (lf 974919) (lf 974919)) (lf 3244301)) (node (node (lf 12282224791) (lf 1116979579207270424) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319574692) (lf 1008922878185996360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 846764700808478740) (lf 1826911) (lf 1826911)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 107214061027356) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 918833285130780700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 122606687027238) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 90165322580004) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 123157383241780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 1144030864188538910) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 6936714436824497684488) (lf 121509793800333) (lf 121509793800333)) (node (lf 134705544077493) (lf 1044938474622779440) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389073414974177288) (lf 1144008873016131600) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941055115281) (lf 1116991675311751214) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023575) (lf 9002776796880513089548) (lf 2023575) (lf 2023575)) (lf 3522841)) (node (node (lf 972865490711134356) (lf 6715425574329711493144) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3825655861) (lf 136354475917390) (lf 3825655861) (lf 3825655861)) (node (lf 942183) (lf 801722101290909716) (lf 942183) (lf 942183)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 17046986780) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 139651399090204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 122608297689136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 8560136017098110894116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 139651668533324) (lf 112709673787525) (lf 112709673787525)) (node (lf 59927477723173) (lf 1008905283852206120) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 74772159856648) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554793) (lf 1062952873400696888) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1144024266179149840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 9150593986187708924056) (lf 855760900383555596) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3309861)) (node (node (lf 10478164998020038606860) (lf 1144026465739309080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855787295240175770) (lf 122604673761288) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7852597349) (lf 855774099891798052) (lf 7852597349) (lf 7852597349)) (lf 3178857))) (node (node (node (lf 79791760533807327459983364) (lf 139648916766750) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 6641584558137745408030) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 130856849883192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718439) (lf 1044926379994841126) (lf 17114718439) (lf 17114718439))) (node (node (lf 113809185431691) (lf 17047486659) (lf 113809185431691) (lf 113809185431691)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 720657313635139596) (lf 1744981) (lf 1744981)) (lf 14020074998952721350716)) (node (node (lf 810731505810817156) (lf 819738698689249304) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 136354475704372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728667) (lf 765690007347609614) (lf 1728667) (lf 1728667)) (lf 3244337)) (node (node (lf 88521357598865) (lf 123155905757212) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685050028) (lf 1004393985898496014) (lf 12685050028) (lf 12685050028)) (node (lf 16443547845) (lf 97867272699952) (lf 16443547845) (lf 16443547845)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 107212047613968) (lf 90117) (lf 90117)) (node (lf 123156108132504) (lf 810740295393411100) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638307647519) (lf 1004406080526581774) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 10738073648) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 123158389915688) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 1144006674932367390) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296258756) (lf 1062972120223285308) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040714415) (lf 9002866883166711824422) (lf 16040714415) (lf 16040714415))) (node (node (lf 113810124972175) (lf 1143997877899690000) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 1116988376642601004) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726246480931749908) (lf 7231790286609372577804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 123155503087640) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 1144026467752575030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 78070694739982) (lf 1810525) (lf 1810525)) (lf 3424565))) (node (node (node (lf 1597579) (lf 123156242300952) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 810743593928343580) (lf 99517413531813) (lf 99517413531813)) (node (lf 516153) (lf 122608164274236) (lf 516153) (lf 516153)) (node (lf 1621353597059530792) (lf 8560036937906308562980) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7379454317793767399556) (lf 123158389948460) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 1116992773749653534) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 639585917098639368) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 8707718980185845383210) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 1144001176434622480) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 7822347323339725979692) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827033) (lf 7010501415318493364236) (lf 1827033) (lf 1827033)) (lf 3457297)) (node (node (lf 10330428896601853558792) (lf 7379454317788934766616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638307680295) (lf 139654621364296) (lf 34638307680295) (lf 34638307680295)) (node (lf 2089183) (lf 6936714443421567451156) (lf 2089183) (lf 2089183)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 109964249595932) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 139650056749084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 122606955397162) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 6936777502612443775012) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 954863187500105782) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964965) (lf 6641602578033813061672) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062962225558880396) (lf 6936723444023752441864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117027413064843444) (lf 1044939574134423600) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88520417992845) (lf 1116988374763552784) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289650596080848748562) (lf 1117004869451481134) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5973286937) (lf 76971183046668) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 2080612379) (lf 1116991673835356184) (lf 2080612379) (lf 2080612379)) (node (lf 3825639465) (lf 139654621462612) (lf 3825639465) (lf 3825639465)) (node (lf 1925351) (lf 81369229623316) (lf 1925351) (lf 1925351)) (lf 3211601))) (node (node (node (lf 13355786375) (lf 900809546275553310) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 954876376337989660) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 129757338239024) (lf 15503794375) (lf 15503794375)) (node (lf 15906726093) (lf 8707908128071660404772) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 123159530725460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 7822338313941447966760) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 8707709954294892953608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1121531563521933528) (lf 8560172059089269456956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801187861) (lf 1008919575892967440) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834789) (lf 7822320306140008218676) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608356753915930) (lf 6936642382528994508814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 1117009266021662744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372394033306) (lf 1071979315988381704) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7315693605) (lf 846768000148668454) (lf 7315693605) (lf 7315693605)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301992559493136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 954855485616750620) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 1062972117136277518) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 134151156957232) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 878297596391964716) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 7822203200455068467230) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258696) (lf 1062972120760156228) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960233) (lf 93463857463338) (lf 16040960233) (lf 16040960233))) (node (node (lf 113811198697611) (lf 810727101253779472) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049810471) (lf 1008905284120641580) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117540287063797563540) (lf 801728703997820940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3350935)) (node (node (lf 10268893331) (lf 6641539518842936737816) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573477) (lf 1008922876978036790) (lf 134702322573477) (lf 134702322573477)) (node (lf 761933) (lf 8781496933888400261134) (lf 761933) (lf 761933)) (lf 3408183))) (node (node (node (lf 1089541) (lf 139651064201240) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 927837185984806940) (lf 125906229469349) (lf 125906229469349)) (node (lf 499761) (lf 122606552809508) (lf 499761) (lf 499761)) (node (lf 15638257833) (lf 765702101975515172) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 878301994572759086) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 1117004868377739294) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 87970057420808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13724904574675183108148) (lf 104457765847088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 7527028265980833103888) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 1008922876306948140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728711) (lf 6936723446222775697420) (lf 1728711) (lf 1728711)) (lf 3195157)) (node (node (lf 10330573028832560971784) (lf 6715389545532692463640) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642742935) (lf 1144030867275546700) (lf 105015642742935) (lf 105015642742935)) (node (lf 1013431976714764448) (lf 765693304271880212) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 113262784528412) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 123157516566556) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 1004410480452206634) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846266603) (lf 90165322645540) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000833945388945089052676) (lf 139651064447030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350181) (lf 1008900885805629480) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 74770549178376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130791) (lf 846774590507515954) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970662170764) (lf 1144013271062708240) (lf 87970662170764) (lf 87970662170764)) (node (lf 12282405043) (lf 1144027566727348270) (lf 12282405043) (lf 12282405043)) (node (lf 14564368537) (lf 76971183112204) (lf 14564368537) (lf 14564368537)) (lf 3440927)) (node (node (lf 10671579275) (lf 1144014371111223320) (lf 10671579275) (lf 10671579275)) (node (lf 12819341491) (lf 1004380791356112904) (lf 12819341491) (lf 12819341491)) (node (lf 1925315) (lf 9002857866071852417044) (lf 1925315) (lf 1925315)) (lf 3473749))) (node (node (node (lf 11208417415) (lf 927848736225869854) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 123159530078236) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 1004406082942500914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 846767993437683750) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 139652205142100) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 1008922876038512680) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 8560145008904202862600) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114816747) (lf 882809985938522174) (lf 17114816747) (lf 17114816747))) (node (node (lf 99516071190675) (lf 136354475409424) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 1144026467618357300) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 855771899660582926) (lf 2056413) (lf 2056413)) (lf 3457325)) (node (node (lf 105014166282395) (lf 139654620971032) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094009373) (lf 1004393985764278284) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 846770199171924010) (lf 15906709733) (lf 15906709733)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 136352529252368) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 783720896249823260) (lf 1351843) (lf 1351843)) (node (lf 140200551833775) (lf 1004410478975811604) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577781927) (lf 103364831084604) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 900827139401121836) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 6715425577628246376478) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 1071984269629177960) (lf 13893214411) (lf 13893214411)) (node (lf 1949932) (lf 846770192461004842) (lf 1949932) (lf 1949932))) (node (node (lf 113811198828687) (lf 927820693310242832) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 1144014372453400620) (lf 96218744414351) (lf 96218744414351)) (node (lf 729159) (lf 87970326118412) (lf 729159) (lf 729159)) (lf 3211529)) (node (node (lf 10671546515) (lf 7600770210677578252312) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 139653010604086) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305037) (lf 765699907515662356) (lf 15101305037) (lf 15101305037)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 94568939094044) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 139649654046748) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1062972118612672548) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 90163711967268) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 123158389964846) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 1144027565653606430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 6272631650169745866760) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641205973) (lf 129749620293680) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44533509398541) (lf 6420241635954756255760) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189333009) (lf 139653010522156) (lf 26941189333009) (lf 26941189333009)) (node (lf 1826967) (lf 7231889365801174908940) (lf 1826967) (lf 1826967)) (lf 3408153)) (node (node (lf 119307817394313) (lf 7822203197156533583896) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 1008922878588649550) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876645) (lf 846758097833033748) (lf 876645) (lf 876645)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 15033983004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 954873077803057180) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 14965735472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943819) (lf 7010609514903689986084) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 954875282128011340) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477755949) (lf 1116988376374165544) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 1062924286098276360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783975) (lf 882808885621522488) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 1144014370574352400) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 136354475655214) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 8707709956493916209164) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 10478020865789331144716) (lf 1144024266716020760) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819259563) (lf 1004393985495842824) (lf 12819259563) (lf 12819259563)) (node (lf 8929278100447367282850) (lf 765702107344224292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 123158389833758) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 17047486492) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 14965932088) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 846767993437749286) (lf 17114718443) (lf 17114718443))) (node (node (lf 43433863667727) (lf 17047486499) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062944631225090188) (lf 139653010489384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 639588116658765836) (lf 1728707) (lf 1728707)) (lf 958573)) (node (node (lf 117108257235077) (lf 756688302966538264) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524332597) (lf 1008922876843819060) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826971) (lf 747675608838094862) (lf 1826971) (lf 1826971)) (lf 3522863)) (node (node (lf 8191210140627843104910) (lf 918821190502694940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094074909) (lf 1004406080392364044) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 1062942981286101034) (lf 16443613413) (lf 16443613413)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 900809545872900120) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 927836086473162780) (lf 1351717) (lf 1351717)) (node (lf 4228358201) (lf 122606956314666) (lf 4228358201) (lf 4228358201)) (node (lf 1621353597059760200) (lf 747687701318516772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7379382255801213173892) (lf 927848737165393964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 7379517371482252951582) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893197963) (lf 720652915320127496) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 8560136020396645777450) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842271574581174410) (lf 6198817656675055681552) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971407) (lf 1144024268058198060) (lf 131403384971407) (lf 131403384971407)) (node (lf 581655) (lf 6272631652368769122316) (lf 581655) (lf 581655)) (lf 3293453)) (node (node (lf 12282159239) (lf 1144001176971493400) (lf 12282159239) (lf 12282159239)) (node (lf 1098977826827436180) (lf 1117009269242888264) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778319) (lf 87970862989332) (lf 778319) (lf 778319)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 98966985670684) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 927840484519739420) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1004406082137194534) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016041) (lf 1044925280483147812) (lf 16712016041) (lf 16712016041))) (node (node (lf 1155085) (lf 139651064430644) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 136354475524126) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8560027915313891016712) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117027414004498644) (lf 1062952873400696880) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389090457605750796) (lf 6641611572038928285712) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 1008906383766503470) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002143725928598) (lf 76969572433932) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375389)) (node (node (lf 972861642219094152) (lf 7379508360984463310872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813353) (lf 139653010800718) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 6936777493816350752788) (lf 1892581) (lf 1892581)) (lf 3440975))) (node (node (node (lf 2617368583) (lf 17047248924) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 927853678659469340) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 116011630624816) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8707709969688055742500) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 954876381639639118) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 1144013272673321000) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998051014) (lf 1044909887320424456) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641238745) (lf 1098981670956531768) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 7822338300747308433424) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 7600878312461798129716) (lf 33538930286643) (lf 33538930286643)) (node (lf 1007709) (lf 8707718963693170966540) (lf 1007709) (lf 1007709)) (lf 3326245)) (node (node (lf 10478164998020038557708) (lf 7822347312344609701912) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1126004373065187498) (lf 1004406080123928584) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258181) (lf 1062939682751217700) (lf 7047258181) (lf 7047258181)) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 139651064250398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 1004407183125233724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911055) (lf 7010609516003201613862) (lf 16040911055) (lf 16040911055))) (node (node (lf 87420906365063) (lf 17047683235) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189349415) (lf 7379481350381815316524) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 6272559594774731063308) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678942)) (node (node (lf 954846693886673028) (lf 900803493189877784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661720085) (lf 139653010587700) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056395) (lf 78069084061710) (lf 2056395) (lf 2056395)) (lf 3162419)) (node (node (lf 123705863954585) (lf 136350045290524) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 1004396184921784334) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 10737877040) (lf 16443547813) (lf 16443547813)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 878288798419763216) (lf 155653) (lf 155653)) (node (lf 123156108132496) (lf 900812289282998300) (lf 123156108132496) (lf 123156108132496)) (node (lf 12819292335) (lf 1004407180038225934) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 127554087092272) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 136352529449000) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 6420241643651337650206) (lf 92919941079177) (lf 92919941079177)) (node (lf 972888033719779464) (lf 1071979319478042684) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773485231) (lf 93462246850602) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198713999) (lf 711647907975233552) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060967) (lf 1144009974406823980) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206549) (lf 738678309214519308) (lf 134705007206549) (lf 134705007206549)) (lf 3252619)) (node (node (lf 2080579607) (lf 136349642620952) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593222676) (lf 7822347328837284118582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820749) (lf 7231970431693979353102) (lf 6241820749) (lf 6241820749)) (lf 3506485))) (node (node (node (lf 1335443) (lf 123158389784600) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 819750793317302300) (lf 95119098552453) (lf 95119098552453)) (node (lf 516145) (lf 130856850292846) (lf 516145) (lf 516145)) (node (lf 1621353596925313064) (lf 765702099828031524) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1006739467) (lf 136352529481772) (lf 1006739467) (lf 1006739467)) (node (lf 96218878664843) (lf 1144014371513876510) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 6936615357632695353352) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 97860293378096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 6346436645261274316816) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780147877691534) (lf 1008919577772015660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777863) (lf 738667310071709708) (lf 1777863) (lf 1777863)) (lf 3490065)) (node (node (lf 10330573011789929414664) (lf 1116985076765491224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93694038668630720082395158) (lf 7822347340931912024140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826975) (lf 9002749779680795328532) (lf 1826975) (lf 1826975)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 112161125400604) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 918834384642424860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 122606955462698) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742763) (lf 8707664933691781955620) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217707533) (lf 123157517459510) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898317) (lf 6715389554328785485864) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097464460) (lf 8560036922513145774088) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 107757508788272) (lf 2023543) (lf 2023543))) (node (node (lf 88520417992841) (lf 1144009972527775760) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920813158069854242) (lf 7822347324439237607470) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 15101272277) (lf 1062926485121531916) (lf 15101272277) (lf 15101272277)) (lf 3522845)) (node (node (lf 1946378259) (lf 1144013271599579160) (lf 1946378259) (lf 1946378259)) (node (lf 3825639449) (lf 17047683296) (lf 3825639449) (lf 3825639449)) (node (lf 1990887) (lf 1062930883168108564) (lf 1990887) (lf 1990887)) (lf 3375445))) (node (node (node (lf 10134610055) (lf 900827138461597726) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 123159127375900) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 130856849883184) (lf 13490512007) (lf 13490512007)) (node (lf 15906726061) (lf 765703199339659302) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891648401546) (lf 123159530987604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460059277) (lf 1008918477991936040) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523156041) (lf 9002857859474782650376) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905708339416) (lf 1044938474622943292) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83417800140907063963435012) (lf 1008922874427899920) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834773) (lf 1144024268595068980) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827037) (lf 765699907113009166) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 10551960982613777367054) (lf 1144030863785885720) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 1099000913752653832) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 93469226172458) (lf 7852564549) (lf 7852564549)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 123156576927772) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1071979316391034894) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 103364830920760) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 810742501865848876) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 1008901984646184990) (lf 92919873962120) (lf 92919873962120)) (node (lf 1044953874296242312) (lf 1099000917779185732) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15973843176) (lf 1044928579018031146) (lf 15973843176) (lf 15973843176))) (node (node (lf 96217938911367) (lf 819734300642738192) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810447) (lf 1144013272941756460) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406036) (lf 87970325921804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795)) (node (node (lf 10671562903) (lf 6715326495137909162008) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573461) (lf 1117009268034928694) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 7231979438893234110478) (lf 6241755165) (lf 6241755165)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 89620801110044) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 954858784151683100) (lf 99517413499013) (lf 99517413499013)) (node (lf 466993) (lf 950362886474530852) (lf 466993) (lf 466993)) (node (lf 136904835915977) (lf 8560054952304818077732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 918841538044854318) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 1144026466141962270) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 87970057486344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641320661) (lf 107756703383600) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398543) (lf 1008898685171728400) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176664227982) (lf 1117009267363840044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2023635) (lf 765688905688498188) (lf 2023635) (lf 2023635)) (lf 3277077)) (node (node (lf 88520954929301) (lf 1008900884731887640) (lf 88520954929301) (lf 88520954929301)) (node (lf 855784546461073558) (lf 136354475901004) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709958095008) (lf 6936741465019331723284) (lf 123709958095008) (lf 123709958095008)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 116559171977244) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 136351656099868) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 1044957720505810986) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726091) (lf 1044925280483213348) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 136352865214536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1116987276862521384) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 846751500763267080) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130743) (lf 1062947375842525234) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170760) (lf 7822239221555506102288) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945179827) (lf 1008922876441165870) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101272265) (lf 7010609501709550452748) (lf 15101272265) (lf 15101272265)) (lf 3473695)) (node (node (lf 1302683) (lf 7822320290746845429784) (lf 1302683) (lf 1302683)) (node (lf 12819341483) (lf 1004384089891045384) (lf 12819341483) (lf 12819341483)) (node (lf 1925283) (lf 855765298430066708) (lf 1925283) (lf 1925283)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 954852741804097566) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 136353669611548) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1004410480989077554) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 855775192826642470) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 139652205404244) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884109) (lf 1117009267095404584) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513254010118275088) (lf 882780299124572168) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2089211) (lf 8560172060188781084734) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235091) (lf 139653010292752) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 7822347327737772490804) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 6936714440123032567822) (lf 1810587) (lf 1810587)) (lf 3440943)) (node (node (lf 105014166282383) (lf 783713199668314140) (lf 105014166282383) (lf 105014166282383)) (node (lf 499757) (lf 122604942131212) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 882798996190953514) (lf 16443580645) (lf 16443580645)) (lf 3342709)))) (node (node (node (node (lf 1597573) (lf 139651064135696) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 819749693805658140) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 1044957719029415956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 1044938478381236284) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 918828892922937388) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691580040) (lf 7822230222052832739358) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772262603) (lf 1099005867393450088) (lf 15772262603) (lf 15772262603)) (node (lf 1949928) (lf 93463857528874) (lf 1949928) (lf 1949928))) (node (node (lf 6420178585566483398790) (lf 123154966216720) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 7600959372857044434988) (lf 131403384971431) (lf 131403384971431)) (node (lf 974937) (lf 1044923083876270092) (lf 974937) (lf 974937)) (lf 3293449)) (node (node (lf 12282159251) (lf 7822131139562495524888) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 139654621216822) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 87970862727188) (lf 14832804045) (lf 14832804045)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 107213926793244) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 819754091852234780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1004396186532397094) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 846766893926055972) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 136352529498158) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 1008922875367424030) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 738665108900970504) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641205941) (lf 882808885621522480) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44533509398537) (lf 6715389541134645952528) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719377) (lf 139654621134892) (lf 3288719377) (lf 3288719377)) (node (lf 2023623) (lf 765688907835981836) (lf 2023623) (lf 2023623)) (lf 3424537)) (node (node (lf 720660063086346376) (lf 1116988375300423704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 1117009269645541454) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942181) (lf 81369229557780) (lf 942181) (lf 942181)) (lf 3457357))) (node (node (node (lf 1105927) (lf 16644333596) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 123158724673564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 116011093688368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 7231970443788607258660) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 954875284275494988) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416781) (lf 7379508369780556333096) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 1098953083654111240) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783927) (lf 103359462211640) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 7822320286348798918672) (lf 10403094675) (lf 10403094675)) (node (lf 16308953267) (lf 139653010538542) (lf 16308953267) (lf 16308953267)) (node (lf 14564270233) (lf 8781496932788888633356) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 10478164980977407000588) (lf 7822338305145354944536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819194011) (lf 1004396184519131144) (lf 12819194011) (lf 12819194011)) (node (lf 1876069) (lf 90170691289124) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 136350381883422) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 17047683100) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 127558314950712) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 855775192826708006) (lf 16040943823) (lf 16040943823))) (node (node (lf 87420906365067) (lf 17047486627) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674252) (lf 139654621102120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1990867) (lf 6936615359831718608908) (lf 1990867) (lf 1990867)) (lf 958525)) (node (node (lf 117110136316053) (lf 783709901133414424) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 1117009267900710964) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 765690005736996878) (lf 1728715) (lf 1728715)) (lf 3178801)) (node (node (lf 8191210140627843072142) (lf 927828389891653660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094009373) (lf 1044957718492545036) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 1071950180540858410) (lf 15906676933) (lf 15906676933)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 918823944382414872) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 123156845395996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228358193) (lf 14161281072) (lf 4228358193) (lf 4228358193)) (node (lf 1621353597059760168) (lf 747687701855387684) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7379454313395251101828) (lf 954857689941966892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783114616866) (lf 7527091324072197799966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8634004080183119200394) (lf 630578717843881992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 8707709972986590625834) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842271574581174406) (lf 6420178585559972954128) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 1008918478260371500) (lf 105015105872015) (lf 105015105872015)) (node (lf 974871) (lf 738667307924226060) (lf 974871) (lf 974871)) (lf 3375377)) (node (node (lf 6715326495144419672198) (lf 6346436649659320827928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319459988) (lf 1144030867007111240) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778271) (lf 738671705970737172) (lf 778271) (lf 778271)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 100066497314844) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 954862082686615580) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1044957720237375526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638012073) (lf 1062939679261065252) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944059559947) (lf 900827140072210486) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 139653010407454) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629901) (lf 8707601867903835865096) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117027414004498612) (lf 1071960072789655600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389090457605750792) (lf 7527055287578597376016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 1116992774823395374) (lf 3288670225) (lf 3288670225)) (node (lf 1777753) (lf 846753699786522636) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 972865490711134344) (lf 7527082313574408159256) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772813337) (lf 139654621413454) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 9002812830075578630164) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 756694358199435294) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 954875276826345500) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 122608700391472) (lf 5302198343) (lf 5302198343)) (node (lf 7315693645) (lf 9002857874867945439268) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 123159128334414) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723149) (lf 1008906383363850280) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 7231970428395444469768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1121531563521933528) (lf 7231979464182001549372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 29139004497941) (lf 1117004867438215184) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 1008906384169156660) (lf 31339638579237) (lf 31339638579237)) (node (lf 761883) (lf 882782498147827724) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 1302559) (lf 1117005967486730264) (lf 1302559) (lf 1302559)) (node (lf 1126004373065187482) (lf 1004407179635572744) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7047258149) (lf 765703206855852070) (lf 7047258149) (lf 7047258149)) (lf 3309929))) (node (node (node (lf 79791760605869319544422404) (lf 774711505823563816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 7822176178857304195102) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485861384) (lf 1004410481660166204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911023) (lf 7231970444888118886438) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 17047683267) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349391) (lf 7527055302971760164908) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 666609713886167052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443547838)) (node (node (lf 954862087250813074) (lf 918817891967795224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299813) (lf 139654621200436) (lf 64325524299813) (lf 64325524299813)) (node (lf 1663131) (lf 846754799298150414) (lf 1663131) (lf 1663131)) (lf 3195187)) (node (node (lf 123705863954577) (lf 139648580173852) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228309039) (lf 122605076348942) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 103364830920752) (lf 15369543845) (lf 15369543845)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 878294295977984016) (lf 90119) (lf 90119)) (node (lf 1008894837821472912) (lf 918826688060915740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819292319) (lf 122605076611086) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 129753110380592) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 139651064332328) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 1008900885134540830) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 122608297836606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 846770192460939306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911371) (lf 756683904920027152) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 7379508371979579588652) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 765699906978791436) (lf 134704470204565) (lf 134704470204565)) (lf 3285391)) (node (node (lf 3691192343) (lf 139648177504280) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995749) (lf 1008919578443104310) (lf 103915996995749) (lf 103915996995749)) (node (lf 761941) (lf 846754800640425998) (lf 761941) (lf 761941)) (lf 3522869))) (node (node (node (lf 1597587) (lf 136352529317912) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 900815587817930780) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094107697) (lf 1004393987374891044) (lf 4094107697) (lf 4094107697)) (node (lf 16712016103) (lf 6936741473815424745508) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 139649520787500) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 1144024267118673950) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162573) (lf 666607515399782408) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 846774590507466800) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 1117005968828907564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2023641) (lf 8707601870102859120652) (lf 2023641) (lf 2023641)) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 1144006674529714200) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855654) (lf 1008922878454431820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709958095064) (lf 747678905225494548) (lf 123709958095064) (lf 123709958095064)) (lf 3375433))) (node (node (node (lf 10000375941) (lf 112163272884252) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 927841584031383580) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 1004406082405629994) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960491) (lf 9002812838871671652388) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217805837) (lf 123158390030390) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723179) (lf 7600833269868454576168) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472097415308) (lf 765686706665242632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130803) (lf 129749620490288) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 6715425569931664982032) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 1008919577906233390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368585) (lf 1098955282677366796) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 1946378251) (lf 7822239225953552613400) (lf 1946378251) (lf 1946378251)) (node (lf 31339638497305) (lf 122608163643452) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 1098959680723943444) (lf 1892547) (lf 1892547)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 918823944785068062) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 136353266909212) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 134155384815664) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 6936741474914936373286) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 136353670258772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125901) (lf 1144026466813050920) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 7231979435594699227144) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905574121688) (lf 1062952873400860732) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 83418980840614172431630340) (lf 1117009265484791824) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299827) (lf 7822338320538517733428) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810643) (lf 87970460073998) (lf 1810643) (lf 1810643)) (lf 3195179)) (node (node (lf 86441664369572064459407374) (lf 136354475474968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 1004380791624548364) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 801734202898137130) (lf 7852564517) (lf 7852564517)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 136350716461084) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 1004396185324437524) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 104464342564920) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 878300894926897196) (lf 110511187370117) (lf 110511187370117)) (node (lf 127554691580068) (lf 1116988375703076894) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663051) (lf 130856849883216) (lf 1663051) (lf 1663051)) (node (lf 15973843176) (lf 1062942977795948586) (lf 15973843176) (lf 15973843176))) (node (node (lf 113810124955783) (lf 900799095143366672) (lf 113810124955783) (lf 113810124955783)) (node (lf 91277957943850287122137102) (lf 7527091331768779194412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 846764700271607820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 10268893319) (lf 7379409281792660979736) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 1144030865799151670) (lf 103915996881045) (lf 103915996881045)) (node (lf 761885) (lf 855761999895183374) (lf 761885) (lf 761885)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 107212987154460) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 123156979630108) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969646010416) (lf 1004406082002976804) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 136904835915945) (lf 8707628904894762926116) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 954858789453594670) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7822347315643144585246) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 87970057682952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641320629) (lf 5369167920) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 26939175837705) (lf 1116985076228620304) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719405) (lf 1144030865128063020) (lf 3288719405) (lf 3288719405)) (node (lf 1827015) (lf 6936741460621285212172) (lf 1827015) (lf 1827015)) (lf 3326229)) (node (node (lf 88520954929289) (lf 1116987275788779544) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220161190) (lf 139653010784332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709958062240) (lf 801722100888240148) (lf 123709958062240) (lf 123709958062240)) (lf 3539273))) (node (node (node (lf 13221666949) (lf 116561319460892) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 139650190983196) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 1071979318270083114) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726059) (lf 1062939679261130788) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136398098442) (lf 139651400097864) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 1144008874626744360) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 855758700152225800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783987) (lf 9002857882564526833714) (lf 17114783987) (lf 17114783987))) (node (node (lf 87970662154376) (lf 1008906381753237520) (lf 87970662154376) (lf 87970662154376)) (node (lf 12148170899) (lf 1117009267498057774) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 7231970430594467725324) (lf 16711950553) (lf 16711950553)) (lf 3490079)) (node (node (lf 1269907) (lf 1008916277894905880) (lf 1269907) (lf 1269907)) (node (lf 12819341467) (lf 122606285029384) (lf 12819341467) (lf 12819341467)) (node (lf 1990851) (lf 882786896194338836) (lf 1990851) (lf 1990851)) (lf 3539285))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 139652204494876) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 122608163455032) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 91264834207782) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 16644833443) (lf 43432789811215) (lf 43432789811215)) (node (lf 846771849111306380) (lf 1144030864859627560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 696403) (lf 9003074032256896827400) (lf 696403) (lf 696403)) (node (lf 2056435) (lf 1044939574134571070) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283283) (lf 139654620905488) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286629) (lf 1008919578308886580) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827019) (lf 747675607227482126) (lf 1827019) (lf 1827019)) (lf 3457327)) (node (node (lf 8191075032088930599054) (lf 810734797835190300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499741) (lf 116007872430092) (lf 499741) (lf 499741)) (node (lf 15638241477) (lf 93469226434602) (lf 15638241477) (lf 15638241477)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 89620398440472) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 900814488306286620) (lf 1400995) (lf 1400995)) (node (lf 140200551768223) (lf 1062972117538930708) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266164902) (lf 1062952876890751036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 918841537910636588) (lf 110512261243017) (lf 110512261243017)) (node (lf 127554691563656) (lf 1116991674238009374) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758980235) (lf 1099008066416705644) (lf 13758980235) (lf 13758980235)) (node (lf 1933544) (lf 7231970447087142141994) (lf 1933544) (lf 1933544))) (node (node (lf 7600770206283894702214) (lf 136349105750032) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 1008916279237083180) (lf 105015105904783) (lf 105015105904783)) (node (lf 729111) (lf 1062937482385784844) (lf 729111) (lf 729111)) (lf 3326217)) (node (node (lf 10671546503) (lf 1008893188150378520) (lf 10671546503) (lf 10671546503)) (node (lf 846776247694688404) (lf 1144026468960534600) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123160135106764) (lf 87970862792724) (lf 123160135106764) (lf 123160135106764)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 95668450738204) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 900818886352863260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 122606686961702) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 855774093315014692) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 139651064381486) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 1117009266424315934) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 738665109437841416) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641074869) (lf 103359462211632) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10035244958226898321416) (lf 1116987275251908624) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288703017) (lf 1008905284254859310) (lf 3288703017) (lf 3288703017)) (node (lf 1630359) (lf 8707628891700623392780) (lf 1630359) (lf 1630359)) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 1144009973064646680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 1144030867409764430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 1098959680723877908) (lf 876647) (lf 876647)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 16644595740) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 136352864206876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 122608163455024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 846766895268331556) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 136353133649996) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 7600869298665473605672) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 846751500763332616) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 1044938474622779448) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008916277358034960) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 139654621151278) (lf 16308920467) (lf 16308920467)) (node (lf 16711884953) (lf 9002857861673805905932) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 1117004867975086104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16845889707) (lf 122604673695752) (lf 16845889707) (lf 16845889707)) (node (lf 7315726437) (lf 846766900637040676) (lf 7315726437) (lf 7315726437)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 136352529367070) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 6346436652957855711262) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 129757338239032) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943791) (lf 91264834273318) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387275) (lf 17047486531) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 6641611587432091074604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 639588118269378572) (lf 1728659) (lf 1728659)) (lf 892989)) (node (node (lf 117110136283269) (lf 810731499300290584) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 1144030865664933940) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056403) (lf 6936741461720796839950) (lf 2056403) (lf 2056403)) (lf 3211569)) (node (node (lf 8191210140077751713934) (lf 954849988058529820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1071979316256817164) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1098971778305130538) (lf 15906676901) (lf 15906676901)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 927831143637172248) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 136350984929308) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516157) (lf 14966587440) (lf 516157) (lf 516157)) (node (lf 13282128667113555558440) (lf 6936723459416915230756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 954870334929666092) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 7822239229252087496734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 6936606350433440595976) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 8781496949281563050026) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842271574514024582) (lf 7822131135164449013776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746023) (lf 1117004869317263404) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038938879508502) (lf 738667308461096972) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3408145)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 136354475868232) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 6567779561946705330196) (lf 1843423) (lf 1843423)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 107214597963804) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 123157382332444) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 1062972118746890278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 1098968476816900132) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944059559941) (lf 918841538581725238) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898341) (lf 139654621020190) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097464516) (lf 747672308155727880) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117027414004367540) (lf 1098981670956531760) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10035389090457605734408) (lf 7822203192758487072784) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11215841098488869093392) (lf 1008916279371300910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 855760899175481356) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 972865490711117960) (lf 7600869289869380583448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3825655849) (lf 136354475966548) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 846758097833099284) (lf 1990885) (lf 1990885)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 878294296917508126) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 136353132675100) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 14965932080) (lf 5302181895) (lf 5302181895)) (node (lf 7315497005) (lf 8707718976887310499876) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 136353267867726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 1144014372184965160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770998050958) (lf 846751502105542664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905708437736) (lf 855787288662622268) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46731190542357) (lf 1144026465202438160) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 1116992775226048564) (lf 31339638579221) (lf 31339638579221)) (node (lf 614427) (lf 1062926485121794060) (lf 614427) (lf 614427)) (lf 3211559)) (node (node (lf 10551960965571011592206) (lf 1144027565250953240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004373065121946) (lf 1044957718224109576) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7852630117) (lf 91270202916902) (lf 7852630117) (lf 7852630117)) (lf 3342697))) (node (node (node (lf 79791760605869320014209030) (lf 878296496611885096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 1008898686111252510) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 122608163618876) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718415) (lf 846767994779959334) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431687) (lf 684626310076760080) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 7822203208151649861676) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762089264516544363790356) (lf 666609714423037964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1148555359906676926)) (node (node (lf 954862087049461892) (lf 927825091356753944) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299797) (lf 1144024268729286710) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056347) (lf 78070694674446) (lf 2056347) (lf 2056347)) (lf 3227955)) (node (node (lf 123705863905425) (lf 774711497837576220) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228309023) (lf 1004400582968360974) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 104464342564912) (lf 1892455) (lf 1892455)) (lf 878285499884830736))))))
set_option maxRecDepth 524288 in
private def p24310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c36e4f7386963dca7e1c5a30d921bf27e0c3311d513efe08082089f5b15047d64fbd831a16940fc81ef037a06e407a816b1f651dce3cd87729f7708f41d4476f8fce1dba286c4f10a193ee6025814882df05dc0b780289f6f16940cc81cd03ed0ebe2498580875b0eb429c83ae9f3f15ac2b683dc9f1b16947c645658ada15947cf4fb58b3e16b27d9c089010600a23e8c4ef087613f23c4c7fd0f1116ae2a885aa8d0b1a147d8451f8ffa1f4428f4fb18d9e1b4c2e945a78b3e15342d347bd8fce1ef27d7c07303513eb60af81a6959b167c2d7487d90fa2b327d5c5a5081e3be2286c1750a193df678e8f7c9f4b13d42c04f7d880a0f741ef83551f1d3dee36686e09ee305741f981d69edb17c41194f5589e23d523a8c79b0ea12b3e2c985a890fb21f4567478d8fe21e3239ac7f10e692b2e36586c70ba52b2637586e90ba52b1e27a86e90d490c361868ebc958b13c42ca850c958313c428645098886142253bc7991eee078a4ffc4f10a1121f643e86c90dc2153c565499d83ae249639e873289db070c0c28f6d03c1028e27681a68143028400680a290ff18c47bd487d959e1bb443e899d1f4a2b3c36485a31ee21bec4ff83ef10fe2b2c56381fb03fe1a0453b89251582046c0778ac3866a35f243fc67f159d1a1e34286870ba521f6567887d10fe2b2c5618ac90d5a1acc2a78f7c95872b0c0af89fe95872b3c565854f0d92168c56186fb0ad6169a561c5870d4e150427785010f9a1f5c3c28acf0d9221f443f86790ce63ea456183e9078a3e0c1c18183030a061c1a08a77158a10541d84fa98d5e1ad42e94fa782be3dfe2778f7e9f4b2b3c56585a30a9e16ba7d1c6730cf2174a7d0c55703713e7e0cc81f09ef3155c7bc47438fae1d0c0eb41cb839603d40f74747878a1d1a7c1c54109de3e0a3e3c7d70f311d1e2778541030a05840d387310e661ff43fd87470f8e07842ae85009f3b1b347cdc5531f3318e43724f978c9e0aca7cac6390d2d3e4e36681991f230d2c1d84f8f855e174a7c6c40703323be27b8cf7115922b2c7c5c5490b223e262cf85a69ebf10247af4f7d8d923df27c3c46109151fe63fd87f89f0b1f1c3d4c7fb0f511f263f887c89ee33dc45674f838a02069c7c0c7c70ff61cca7b8c9ff0b120f942d186c90dda2b2c2a786fd081e10342048a77158a3dbc0b18ac30d5e1ad47b886e49eff14043e487f10e7e075a7bec6e51ef71b242d186270ba61bac33986fa9ef306440dc4f778fae1d3a39ec7fb0e793dd63a387fd0f213dce0c886d507613dc643e887f08321bec30386730ba53dbe0e18efb1edb075c7b5c7470ffa1cea7b4c18d1df13cc62cf8f309ecf1b247b2c6b71ec715243704221807a08827b0c5950886142a3f0c0af062a1f8230ac6150c2614ea7afc6ed1ebb1b5437e470b842a18543854f5b808e039a7acc2a70ba53d4e05780de8fe70a8c1fc475f8aa61b82074c60d0ebd0396072800f01d11d9e2ab81ba898f184432a84c704b11d7e03382588ebb191c18680a9053d16c602d830904161d7412185b10b6e087c7a98f568ebb082c3ae875f0fe61fd43a98767043e16cc7ab4f238a4a149c7914f5781520c2414f4f558b2214327a9c7650ea53d4600681148f471f543d14f4f896a12f42c046098c12174a7a6c46500513d2e21884fb087d0a6e17e80a905353d2610585e706fa087a14dc20b056e0a6a7a3c5470a751fb633285d28e1701b412b4653809e194a373c70b0fd91b7e36f85270dcd3d160e881cf00511c163b487051e5d3d0e10683a10689116621984bb08b13d0621885e509f6110279fc213009a0e3c11c44b3896e12cc2c0477b8fe61dea39cc1a90e1f1c3c39c4f3d8866116279dc06d0a751fae34d87078f421c1c3f586aa9e73084c02482e904611986033825485431fcc3ae40a7814e12a433082a08ec3084c02885fd046d1c1638287608c1f10d403484d90c1e11aa66cc75d0fe61dd2668ccd9085a334279bc7f50ecd3cd621980510bfa11523cfc43300a217f422b47658fe61d923bec7f50ef91236108826d074212340048346898f005c15944c3898e15a4261471b8faa1c6a38cc7190fde1e7a799c21300a217f411a47578fde1d5a3f0c6550565198633087650fe61f82798c5910a8a16a2797c20f00b60c241214f2d8e3a04763fe87468237046c00b811c9e57252435489669e53016430182429e4f1a8c2f686ba9e4b184432486889e47167c37d857b09b51eb63f387ac9e43167c2a785aa9e1b167c7864c5d81c2164c1024c5b98ba316c29d4f1f87c23c7637886ef0ba53c6e0e580289e33118c2328258891b180c1224487891a149424346538866141c2fc84588ca3194c32885809e2f12642c0865109c53c562aa81ba9e2715540de46258ff61f1a311c6250b62188a788c58909fe0754787c7c90fe21cfa3dfc49109591c3638687be9e1b124c26e4f0b85460caa784c46109c13c1e230859f09b93c1637686fe9e07167c2c985a69e03124c25f47c3835213b63a387fd0e6106fe2ab81bc836b06fc29481b487b711c421e84ed0f3a1fd43e143d987b615fc1ec4eff832607240fb4efd8642096277dc59d03863bd277cc1cd03e13bd61ff8ef49def3bdc4e483b913853bde1e283c116bd3bd60c481e08163166c5dc40ad815a02c42c04ef384160882778c04701c1) (q (ReplayFast.packedGroup 6 0x42be31f86e4a15b1cb43ad50ab8bea1152854c43b02c61f8a853c5511e05428637d86fd0cde0fec85084d083c3070c0f050a588d614ea3e5c0ef208112c627e87cb0961428e2c287bf0f9613f2850c7c10ea2078a84fc73b023a1edc839d07303bd427608e81e2a13717e422850998c7a122a84bc18f0139425605580dea127118426d50918a7206e2847c04b0bf2115a265c45d099542362ab908b8c761b92844c0ff0051421e22b85f5098942160fb9083820e0434014434780ce0d1a840c46f08e6334283fc6c90df541f61aa86a4a0f7149429b81baa0f318dc2e950778bfa3cf278ac0971e2941d61cb8f27073941ce28d84cca0e3157c0ef506f80c20a3a836c41503e141ae0258454a0d318ec36f50678b0e05843548500a0cb10e40ad850aa0c7146c0d45061849a1b5c30b505f80ba026a82ec40f20b71bb437e50598dfa1bec1fd866f03ca133c82bc7bd0e9941560b08f828faf1f5c7d45053808a00fc2615051897e012c22b504f8abe12b2811cf81034510462089022a09b1b441a686a4a097174c824c4990cea136a823c1cd03ed3e16020809a88fb11f4328cf8509f9135e32884d70939411623084dca087125c260504188ba133281fc04508a540f62f986e2892b12542c0419b8156039a0cac19b032940ee2a78f88a07314947c45037830a070c0ef47cb8f6a1f2a3d4c4770f5212aa81ac193005140ce0e681eea0631534566502f8bf211526e7c43b1b9d1b0e24984da8d7f1b0c2df86bea05b153c566502b89221332814c55f0999409e7c284789ee316340af8fad08763dc2812c63d090d408e12383b4a04316442a28f88a03f01442fe82388997124426543ad86960eb2804c9ff158205dc22a4fa78a6a1b927bfc04f08a93dc67c084fe9eaf14d43714f298a9e3c0a78bc63f090d3c4632d868e9dfb17bc22847fd88c2120a3fdc041008a142a3fac0630a751fc622689fe832b065401447eb8956132c3f4c7b70f61029e2f080a687b710c41ed47e78aae3ffa2cec5891efd13b62ce84ec8fcb16247d3436186c21faa3f1c4ef1e211d1e2ce87468fbf163c7b847d78b423c5a3eac37f201108862f48220841b08347ab44c7842e131a3cdc26f1e51078e2ce81e2868f085477e421184220d1a1a2c21106890d261088348868708441a14243841a090a120c20d04810a7e107829e853b083c14e443d886210f221fc431087d11062188440843f082c10f44cd8b361332280c4ef0a0113f627784fc8a0713bc28141e78b3a079a0efc59d03bd07962ce81e489a7166c26944d18b361342265c59b0995133e2cd84ce843b082c10e47878f361e1a392c7d70e491f4e3fa87e88f3b1fd43ce472b8fea1caa3aac7f50ea91ed63f387b48ed71f9c3b547238fce1c8a3c1c7f10f051ece3fd87b28f031fec3c045638ffa158a3c7c78f0fc91e963c787de8e5b1e3c3d247158faa1c52384c7e30e59158e3e9856280171c240054245841a091280ec18903c316740f045098a8e16542844ef58b3a3bd27f8c5571fe13d0601d8f4081d30854074475d841e1d72330c2150cc11f8610b87e09e33085478c4f058b463c1211cc213047108de109823688a310cc22844578866115a352c4f50d49056627b81588467084c1194235842608d2118c2130461095e10a825684b3085412c45a98b3e16a212ac21504a9094e10a825284a30854128451189e21442285c4f10a15143e278850e893b10dc24e44538866114a22ac43308a913762d084dc88d710d423542b3842e0aca26fc5a109bd136e2d084da89c3168427044e38b42138a381c5a30e051bee2d186fa8dff168c37f41f58b4a07d20f7c5a503dd3be62d28ef883e316940f841f38b4a07ca37ec5a30df91c062d18700a03715345674fb7880e3eda563c6cf158d40662a68f029dff169477f50179f521b7a0fbc5a503ed405621d8478a027124c26250118c721b72807c03f0131159620a8564a01b16442d3500b8b42118429d500986f20e0472450078d921b8437286ad10fd072e2d281ca88ff11fc29d5005880e06641d84acf8b3e2b3a2d7c59f0aa616ba801c6c90dc9400622e87bf08f21ea63d487b29fff1b2437086e50d5e21fa7fec0f501f600a27fdc18d1f553fe64ce81a29fef0abc3364ff58926164c25f4f698b3e07ec7b44ff38b3a06140f04f6d84263db23d5c7f10f551f1e0618d3c8e9f1d3c3e3842e94ef0cc42cd8a768e8b1e6c3a24f098d063c2253bc0f314ed3f362728b1c9f97105c7e547ef877e3f323bfc7ef0efd3fc636686e49fdf030c68945ad8b3e07f42d64f5d8b4a10547ae47a78f6e1e9a784c5a51e113fb606c80289e13044c78444ff89de13fa7f5c0c303b13fa62c48fe782be3e0a7f2c73d0f2529de53b842e88f7117423d4fe38f6e1c727f0c5570dc13dfe0b18f7e9fbf1b243704fdd82c6075a7b9c4091ee53f6e2f585d2961f06140d34935926a030c5874fd982b6075a7afc5a31ebd3f5e39e871e9f9316347e447cd8fae1f32393c79b0e4d3e5e39a87208f6f1ff43db41ab842e3e5a0d1c1ab0a2e068a2d5c59f03f616aa7eac6dd158e21fa7e5c5a31f953f4e3c487908ab715842ad81d69fa31cd43ca45158a2e14541d4450989e214227e7c0c309ce04ea7b0c4f11ec13f3619883fd085d3f2e34086fe9f93030c0ed4fc78a5214e43704fc58d96) (ReplayFast.packedGroup 6 0x16d66018427180116ce2d085a50236050c63a8c18871b0d6415a80af0eae12041ac802f043a1d4c15085a10b4a0cfc094842b1806046c08b831300aa45c2002c2e5000e14bc8b482b505e200143a98765056a0e32283c14122c10e361c685070c8e0a72283cc47084e3112002c359043a001410f448182420cfa1c6c5a10b4a0be417f8305060e30d45fd80670156047a002c5e70bba17a42da85b30baa0d640158003000a00bc01c850705fe0a7c3b4877f0902304c646838d069231b2240c4bb08aa12043298c95198a2f92240cbcd090230523abc20b056a1de43ba87570eca088410e821f000600bc01c85d50b6617742f385e30eb60b9c28382ff053d141e6258c0f18a212ec28390fa8eb7305c648452f800e10ac5f942ed8b4616948b28418800f316c1729169056a0d642d085a517da315c62c8c1105e2310c29787530eb60a843b287a5000e317c632875d17fa02ac08f806700aa30dc18582ec98bf16842d185a50d161924792868918c230dc2ff85dd0c3e317c2d8847517fa2f5c0a0811a800f001c632831f064630dc2d88bfc800f0be4323875d053e2ff4003831d05da30da62dc5730ae20fec1ef8c1197da0b9c63186f718ad14be105852f0a6214cc2918221043a3d2462d803918ce12ec3298c10982f2f8460b8c971916141c8a4517185da30ea619c3f705e10bb6302824285cb45a4172917122d22fa46198c2905da30bc2138c2aa2e3196c8b883f7185d45c61f282f085cb45a45f482e718660b9437b8c2ea2df16842d186550c221a228b6c5a10b4619543038688a2cb15cc2b89164a2d71b9437086271f5145a611191678b46167c579516586960f828a7c4a3229d458e30f87a50ec5458602e8116a2bf167c496515d9846307c2138c20a2b718443305159806a087263ac5a10b4a02cc033811e874f0e9c63a8c5304ea30aa618c5570dc914761b883751cb90e9e1d38c6104f230a21d3c27104fe30c21d2c3a70a3a0e928abc5530aae027a8aac0b306260aca065c037087a1c64065515380da019c26e4ef3806a3bca66cc05b19b1454618d82b299b3180c181833f19b2090a8a7c02d08e23d0403d8e418e5a1c5a6dcd14f1b720dec720514f86ca0d8c6d0512f8aa207fc56743ab8a721bec37e8611063e0eac12c4ecd807e05048974e4f86ea0d7c7184e459c9e0dd41af8e449c9f393c1b48ecca29b19ec23384daa29716542498667089a12fa8a4c4810bde011422b44b18a7e12c281ec5eb2079451e0339128836f152c0448173036d3d4669e8e3505b63aea66dc6370dc5331602285ef0902115265fc2e10092039a65dc2e30ab932c66588e4d1c4609ac65d4cb19962097c13b8cc49963336c1308e788f0b1e1413a8269050232c23c2c78504f6098c65f47858f0a32d2746cf5101c138b67168e9b1cb20adc75c4e2d9d1a0ae41658e2c9d1b38ec15f8e8ca1a319548685145801a00640bd514384c609a471a514180460054073513f8362026250ac5f7046924d649a8a14a27b0c54129513b818604fa89cc5fb046544de72b8d51059a3ada0c0c1810e911e1e3e7878707091e161378e1a8e870e0c3a18784a26b007c0bf455d8bee08ca1a3c04702fd076e308834683a7074c2ae81daa26718f47c3410f821e04260848028a263012c897c0ab01c144b605780e08017002c21f512b809a0144285512984b21b4c3088702a24f110c81243f587ea0762892c6a30be61af2891c56b0ada0f7a7fec49b00513d862be81f69e37151c7b041f585661954327869283e7011c025850a8327064c7fe819303ea07cc0cb8f1aa2433ec438040fd81ee03f4014511f8116021401450f9809243e288ec0ab023142d633f84930d2a136c31586350a6a42d2342c6fd0d0a1bfa88dc7a50eb544660e681f2a22f14a429b8488a22b11a407f84dca04b025481241938392064c0f840bfa15a10f205ec0bf0179444e38a87dca22300fc070510f8922133a7c1c1611f05443615183d8a133153484c50f3830e43ca81ac1972069028e0af85410386028a885c5931f693f9e2c481871fcd44260e18ff2a1b7058486d510781e6437686e81e68963161421d84b09f07161c7c140a38312028c80e47cd8a021f341c15101a20244248838e8705ae34b2884c2b7059a0b2c6975107857e0b0469e5101a20238d468e82c51c4944068808d1b05a2389a882c2b7059e0b2c74e5103857e0b0c75d510185760ae46904e919d7e351c1628e90a1ff013487ec5fb047143ee0278f3c939f150429f89cea1f317dc1758238a1ef061c0d350f5887613fa879c1851545436e2c390daa1e30b9c0d550ef8556174a3e6c7cd0f093cde79b8776a1db432c24150eb8d021c02869c15d21a5060639e81d882fb0604008817ca1d3154c31c8482a1b7061c35490daa1cf21fc36f50e58c1a0962871c35506961b02870c54f1ef502f606180bd087a002e396800a8ac7012406f44a18942158a86fc6830d29437682b84d0a1b70ef47c150d98ad23e2286bc63d0d2d435639a81a4a1a70ef40d350d1815e0aca867c68309bd43367d186faa197011479e50c981e6077a863c6811e09431603a813ca1871b247cd50c18cfe136a85fc43b1dc142f63038ac8a17714e40fb50b98c0e17b42e950b7880603b40f250b595921bea859c049047142c62f986490ba541c60779071099d))) (q (ReplayFast.packedGroup 6 0x12c2fa84588a6719f433b85d28a630034007811e8a5f02bc87845078432085c1f044a18d4a174a213c34b0831107603080988837004c073438d809228521a4cfa90dc50d162f88049046909063068252843f1a6c1a4403980722fb45f982cb17d100e601c8c2905a230ba01cc2cd05ae315a002c41b007200148b385310b3e14cc2d285230406128420e81ba800b00e42cf85a5071a080c213800504820d1410f84050685001600285330a460e3c24081ba871b14c429186e5071912862cf85a5040a024410144818be20a2c214c04304690d0e1448342884f109c62c842d18e1109e212842318a510761c9841c88431cac389441d8dc20e3220dcc1f085a30821d3cbdb04e630ba18dc61104ad087e10f831b185209dc5eb431b84fa09c45e8421f98a630ac1398bd880730c6c01c402f8c1a095a002c3f70b3e1694002820322b90026030805d065100162b883f70ae6002415183e1069e08648b2800504b614c42cf85330b4a148c1d3838b071206e40dd8205043e051401781470b8e0bd412b83290d161b8c1c643a78ae20fdc2b9800905460f841a8821922ca001412d83a705e20d142f5860d04ae00743f6438d8b46167c5e2402f8ae615bc0a3802e868b0d146298c2904be30da1a2c345184e09c461c434584ca097461543438c1a0c060308256853f191414f400987ee0022176c61104a50a76033825080130a7400485730ae20f7a172cc2f18ae097461d429d85da0026004824100090876306821c84830e9c14e82e50482314a14ec3a704b630a4615826504fa309c14e8bd085cb096c12e827104e630e414e8bd88483097c13b825b074e30dc14e8bd682a7018412a40cd80c20942004c00505c6090406682e50012054c12d827d04fe0c0403082550c1a1bdc64843018dee2f82172c25b18ae31bc13e827f17b6320414ec0610537183412a42418482315c1328c6e8483002413281538dee31da066c3011875032602b807a806b0a2434a40098dee318a002c00907ee001405d916905de0f4c01a842118ae106c629400987ee15cc2b8800904820f7201ac3f7053a3162004c03522d20fdc00280bb0a6214cc1d883b300120c44177403587ee31ac2148c6880130fdc176839f053645a400282b506b216642988533072e0e641d9815b00120b94090831b185e2f1c601803522b202943a987590ef61c6c1a28343019a032434e8153093e16340eb86530e76128463e431b885210ac62942e58b3e1694102429b87ee4572120c5730ae2168c2d2841905460f8210fc59f0a6616942918203040a020c0dd421d84aa00742e9403998de10b462b402f828a3ecc15280b880130c4c63a40078c220952002c3f7056a001c002800906b20b94017821d0ea60a843aa877722d21d9401c821f05f201bc2d085a30b4a090432a916f0d1245b42ff829105360a7420c839f0bce091602c8244853b10ac63d429b8b4616942008a828483001c00284271909087e19f85a10b4a048409485b502360c6c18b829a8073082c15a82f105de00e410f8241053a1a2c1c6833f025230243cd8bf8871b0ad419f85a10b4a048409a811b0646321c20e8c7e853b310402c82430b6e0a72120c5a10b4a09040558067023e0c8418e829b990a10746444241867e04a409a8c06843f16842d18c47189e1a2c626879b186a3c9418f841d189100e62d085a505f2087c055811f0236019c0a18c1905f6306a004c005000e0b948b483590b42169400482f105de00e417c821f0156015408f8bd500ce0bec5e9421f85f216842d1821f1e4a09045fd82fb17f1090617e83031869087e62782fd181900e615a8039189e2f8c1c682b500aa30342d88c410482324c2ee821f05361d4a120c289191e04b48af40558b42169412040398b4216943458039189a2f7c02a82411811015634585b1187a01543ba829b8eca0a6a01cc5dd043e1d4c3aa87650eee00e45ea8bdb09020a6c5e544818b42169419f841d02422f74191811a807316842d28039048302ac28340398bba087c3aa8777007101562d085a31e4a0c8401cc75d067d0026002800705ca0ad41ac800905ce2fdc5e4868b17ea177410f8753054200e402a8beb062a45ba02ac5a10b4a180c121805500b62f9c059831b023d00e62d085a30b4a0be47928beb06062f9c05984808013001400382e522d20ad41ac82f7015e00e43a982a10ef609042978009084f109c63c400985f202bc2d085a522de00245e983031796046c0a18bce80130be432a85a10b461a242ff916f0b660024180c6f7187d00261ac8303060230141e98bff0baa091400483428bab0e8460045b38b421694240452f85f216842d28c8517b645bc61d83031806120602e811e8073087c01c85e319050e360a38c2484830ad41ac85a10b46169421082a3071a320c6428c7b0bc619548b786890832087c61d85ff073e1d4c1508240871b169429885a30a66109c638841907a631e48b783b2800b0ad417280070a5e0d643ab800505ce0e342d984810ba900e61058221043a087c7a480390bba178c3ad475d8eba300c0968c7e8ebb109c639812d1801179e61d842718711756003859f0b4a17542138205184117562cf85a5040a308a210c41d084231ba2d9c2f9060a0c1c2ea85a10b4a046c63a814117a50e361c682f9060a0c1c2d945d598161bdc60145b38b66) (q (ReplayFast.packedGroup 6 0x83c05343db80620f6a8bcc38b22ef1a8c3604fa78a4a3e9a5a4c0ef01da2d228bac3ff08022cf28b9c3ff171d0c5e1ee83e1062e10628b8c6ed20fd45be22d84d2a2db18c437151698c5a118c24151678c721b7a8b2c68120fd458616a8d20a2bf17cc360444da1fa113411c515d85460bd28acc63b052d454667b812f1afd445e0799116855b0ab405c514b8a922b1289fc639090d40a63db811d01de07940f1851b205144f60c281e4a18f17bc3484f7d880a431c7be510d8c664432612c0491849445e20081e4a21b18a42e951038cd61312604c219181143fe08290e8a1f71c243d050f586760cf443e50f180de06ea876c63d090543a624984de990f13c42d08493229a321a1d7c5a1075d3c062d08493229a3c0433386631f49434e24990cea18f093c19650c18f3a1f6a85fcc6305ed41c607790710a36134285bc4932125427e2d0914d1f49321e8a58c86888b124c8a685a108c241247d28667088a3c027d2c5d31e3a3e92839c49101de41ca84ec46709c1424620181c3203942260af8500a10f02ec0a75079802600940bc4511958214442a38f348ff31fe437e506f8bea3cf20abc157009a05fa836c31702820bba3c7c52509b91d8e2fe8456839f1e3c3b1416b82d6073a833c3ff149d415e075814ca01706241ff81e483e715540b981f2876f086410a83b688970d2c2254ffd948605845374feb8432085c1ec4ef987d63be27ddc66b05ed3e0e88a8f449eab117427284789e9b019c12b4f498df62b1c7d14f478312100c7dd4f2d808e05ea619c223054630ca62dc5350a4e1f0e31e8c5a83bf06143e181de9e47110c2604f0d80ba00a21a7c4691e19073e0e7834e9e27421c2604f11811a05c40da4ef98b1a031c0ec4c6f98de078a09ec3350279324e1fb8c92889b1134288444b880a112a529ca5309ca298a765c40107fe2892728c0670229112e1fb910c83e7112c3fd81f32256014a6dccc6d0cfe15a42b584db1a8f14d437d44cb89ca132a681c2f30ec2130a043c4430a8e31ec043848499fb110c2434be58b262f943614cd98ec20bca381c6810e051e0e84e879087070e0c3c1873e997f03bc248909f03b132c615182f29403280419e8908992f183c29d4c958e1a1e62649c2a32245323622e8c8c990b12446424b478cfe1a045a34c8d81de12446464c2585c23092648c5f508a1323e2308bec991b079482b8c849917195c24e4c8989ce1efa643cf1d0b01321627384cc8f9713ac24887ca990714b437d4c81881a431a63fc5451ea931f62a68461090931ee21a8f4c98f313ac09f4c778e3a04ea123c247075931d60ad85c698e711842a690ed18051c0e36a84130e0531c636a841321d531be796813a98db19fc7918f8898d71b5437d4c698c7a1a42633c3ff1725319619e8af298c70e742f9879a98c32b44197887c98bf10045aa442787c2109c1ef4c5b812a122a62cc67f09bd314e0248c1e98a33b6c1bd8e50989f36e47248ecb06d236fa626c25908ce18442714c4b8c2a095a074c28d01d20a5a624c00d01c5311e0558c4580ba0452621c05120ed31067cb813c987f013411b425184a2094c0358614987b084c10b82ee9877088c1774c398bee08da61bc5270a520ec235ec5bd0b921af261ac05d013130be4f2843b13a530ae2fc804b1e7930a636a87008a47148c2c04c278bee08e2612c0af01c503e607c908898471d842434c2189ce416260fc5fb046d306e2f986ba98331a0c08284de8fd7168423087ea982f18647884c0f981e0a5a60ac6bf1b8d302e36885d11815304e27e843920493046299832c845b08b417b4c0fa0de026a606c65f018a12ba605c461201617540ca4c0984260e5a603c0ed03c53016006800f0229300e2a68f86875b10141d6462b8c5618d45644c019c7a2f547474bff84460a325fec43509e614ea1a7c34f17f12fee6a384fb19f92fe60c5815897ef149c8484bf5843208541d94bf39d6a3afc27d8db297db122c24285ef1e792fae02e884f807e0272328c84d109e00a2040c83f107a00a203fc65108ed000603f800101012fa6205911897cf102c77c4be58a4a16a25f1c5a90a4a14a426e857d03dd2f862c290f4843b085410e4bdf84d233625eec6a91f052f6e2c68fea97b3061c86944d78ad2135a5ebc041227d14761bc851c97ab0adc8814bd3831242da3c2c5a30f092f46308913c875701ac1d54bcf815e32fa5e6c54f1fbd2f2e0cc906c84431504833420b84160882263c315098d2f263e2811d1fe5171e2a285c6978f0e5487f4ac786a22b1a50ac4e109be11a47fe47f98da61b3c5648fa30dfd1fae2788f468fcb160426bc0b509ad1e9624887ea8f370e741cb86a30d7506f60fc818d037a072c7d9478589e610d42ab86c90a751dfe76c8d4909523b4a3bcc5450b2227fa3bbc7851961122621984350aaa12223bad1171e251da61ea8580896313ac258476582c2371a3aec0c31a051a7636a869c8eb73ad46c282fd1d2d1d5e27290be8eab10dc21a90c08e5710cc21a90e88e27155c27984350d9a1a760c8853a8bff0f9c2ff462f833a14ea2ffc1630b123dba2f3c8d9119e10ec47645d581f2126c26e455b8e7a1fe42ad86f88b8f164428545b7848e10141da45b587ee0a8c11782ee8b67103482d45998c5e41e22b9c5410fc915c6059865522a10e9e1d38c5688b3) (ReplayFast.packedGroup 6 0xd641c3816902a237e22a3ce0b1c0217941608dd5058a37f415a85f71e7e365427d80330a1e151c2a491e3184e0e1c6fc8dfb06c23d0406291e5818e245a8f1c5e50bee3cfc6ca84fb008632ac1fc8387045237e46fd864106c238142398f4aa3c317241c8913921fa1af4360825b00a2010c31d84f91c0232ac70291df8bb611cc21f90c1a182188a8eec5c90cd9476e15a80e4a3b30ad48ea80e50fd543f61c890fca3af41dc6f651d5a3aa0b541648de4a3ab37cc15d8e068fd7342468b82bd1a0d06fe04881be889311843fe87eb2092112456551d383fa3e322dbc1910b6d47462a690d9212542be2a986cd215d42b6856820aa39f377c6ea8261195547168e28be097972f2c2bf8f5ca39b0824102818d208d028e1ff83c10145472e2bb907ea39314542804c0d892230327eac6c91fa93da62058f68a38f0fac197842e89ff057c27f51c58f8a1edc26551c38d92416a804c5910a8a1adc3bc80d9201147060ad914aa37f1624844514b8d6e452a8dec40b208d46e601f809b230f005c07041d58b12057c0ea51078c7e36827f1c1831f7b04740f041f1839a06340fc81f09f2706340fc90329e4707fc6de4f17811a06ea286c6b70a193b16198842e9c4f01bc3b34cbf8386030c2738cbe87eb03041fa4c07812206ea3ccc401180d1c9621d8ec482df04045f441558e4a1e6206cc5ef0db9021e06c857d0ada3c6c79181f302aa461c06a808702dd111e29a848481b315f42b6844701b213026d0c553091530fe2fd8c3e9607176c7de4b01839a1bb420783de95ff12447f184cc95fb1b342ab8ff10dc217b48bb4afb8792057c03b902295f31b347b14af787f6416a542c01b00420462509c219042e0f8a4d4c9a9152d02d605a811893531aa455b49338b16303203cc72d0e2e01e234ec5a30d39063e0c787f491170b2471247c7842a085c19441a5960206943e389a8911319fc83f47c7960a368450981ff12661544445888907de2c0c3f38f0322fe0fe457e80e521ea1f1a0d2cb0114262c0c2a78da1034a07f454281c31cb62bec57b8aff15f21b3437083ef0d4e1adc7134aff9b4206940fe8a8507820ffc051902115fd2bee0ae83e71ede2bec57c4e5b8b063e2257dcf5f16090696581819f1b4208040d2818715f62be2713c57315fd2bee2a78f890ad63d7458241a7880e3e4a0d2c9331606153c8108f8915fe160c2c983ef0a82057c57e80c303a61cfc39a87c9034e06945f084ff079201bc57d84391e2e21f2708c6cd1ec936868168b0298a310947084bd598a244145ea8e8698a338d472d82bd1c4d1f566d087d518a111f6275843b08f93f7633a90929cf7117427480ef21b91e1e1f483c502c21e1c1104c238c72308c3bb49698b123f724b3c1f91ff525960fd8dbc92c300b42ec847309f610fc860862092b71b341d849558c761a524a6c23d1cf524fe22e9106923f247c4b245198a32134a48fc96912ce1bb48dc891f0a9e1b248c085b31ebe24fc4a681891e0619fc4ad896101e6124482c84e51f3625528ddc4950ba546e68dc89668acb07ec2a885650b513e463668f90a37346d44b451b780da09528dac6c920b93dd61fe842f1eea07928d9c54f200546c643f86e920fd46be2a786c90db940761dc874f20393efe33385d29d9f17ac36f4e5d83321c160f88fbf03ed0836382820c8e031b2438046618626183433044578bde115a723c4a308e210f26dec55115991c1e27d87071e950e0633584c286db005c007809c86d737f412e8de286cf0d9c1c0836b06fa0d8c6de436786ce391c72e836d1c85391e1b2837f1c8d0d9e6cf8da306ce36921b5c3811b760dac6e5438187020dec1b48ecea35b3ad472a825d1cf909161d08244a26344c47668484a35715fc0fb50f7878243da0f2c0f3031207927d7c5431f5d46a63418692a12f017488e4c7781de41c463b5023a0462f82839c16120460882821c7b7023a070c83941ef831e07e407d81ee83e7024c2aa859508863c6c0f9848502da31ec06a9042837306e484b81b485d30ba41a250fb82ce43ec220416582a205928d3c49909c5469614b828f00c20962630cc6106620cdc58051a3881e073482d8f050a7215c40fb424585421dec12285b9042139062ed84730002390421e51a18086467e2f88236987f0e5461f51618e8a074a7a8cf5122c142ee3f290baa33b13ac668519b83fa40c2894d129228e065c0fb450d8a9614328ccc1011f6d45f62c383ef22f9465e1e28bdca32b193c32583dea327136c26f84690229016e02d8303048546460308285013d39367198e4d04d238727a8d1911ea20b2c1668d529ea346446a282d71ea1464616c82db059e34f28b0d19122c2347416e8f50a2c30b4c8b051919c7a349c1688e5aa31f1854852518d8a661a3a8c5c15d09d9462624884e701e2133c7f1cfe31f9d30be61789d8a30f05540bc518589e213d4360518383f606348194be382062f8c0fe85690ada137429b81eea3031bb437d4fbd88e610f26d0cdbf1b8e0df46d041c99f7a07240de517f8d92423232bc657056545f60af84eca2f706443668bf4a18b0ee421750718f6e047483850a9867a43123f8c6b30a921fc25f1c1fd17c5135e2be84d6a0fb1b4483e4be18a7e2f825f5c14117d5156e2c7855a88fb14fc23e4f718a823dc2800c53f2151083e2729000814f)))) (q (q (ReplayFast.packedGroup 6 0x32fa150c07318823eba122c6b304631ab47d1421f992a10ba108cc6d0cfe05a62b5907e82cf3f3458b4151838624fa064c46d19221d5a03dc05708e601ec88986228067464c08d40018c9a000415e80331ba901f62f7906a806700cc00082bd1c0208c400082bd056a17f40288f331e7e08e487e825b06b20e1c6fd8e0b1b2a37e40a88e030192381414582871956377c0d0802d048a0164388872900fa059c23684f90ec503260a8869b0bbe096c0648cab050a377c30183a10c3a08443be87da819311d431187d90ef6087a03cc1a1005a01f2019c001057a19340198dd480b7015c01885e108e2391c0958078806700cc00082bd1c0a016c118800105920af432d87eb056a17c479f80310bc2012485990fd06b20e1c6fd8d951c1637e40d084fb02a2197c87d405b8066000415e805b19560ad42408e0480b7193400082bd1ba900ce019846f00020af470140338462000416482bd0c9a0ad40198dd51a12012479c90fd06b20e3c70581691b2900ce000864d006600c412d85e105920af46ea8cab050a0ba46ef860322c63cba019c001057a193401986031baa377c1428dfb00b632aa019c25b0462178400082c9057a193415a80331baa34241748049195643f470589610c4236543ed838f06c100ce12d83790bc2000479782a10fb61f743ce8715087a127c12d8001057a19346ea8ddf00660a1409080c919550a8612d82a086f317848b142e9856a37546848d6700861c22150c5e10c3d08c600082bd058e37f20b4c03b0bc20ba438387a30b721f7430d405b8bc200c414190c10cbe10f2000cde9000237b42f0805b08da19346e9865b056a10fc0b48df7089a0a841188233009a010c2f88d9319521dd46f88379050606844cf4169856a17942fd82a1046a01240b4443f889a19346e980011bda178402d846d0542096c32d82b523aa1fac02490fd1bee42cc2f88df10c461f6c3ce82e91b2610fc6548095012e4764284817c85d300ec7a542a185d20e3c01d8d928003016c236864d1ba60ad42fe80511e6608e412d83591bd200046548481050a37c46f28ddd0bae180c169861f1bd61f6487e838705421dec6fb8de70d361232000cde90c9a374c02882b50bfa3ccc12d805b08da196c25c8ddd050e47546f28df10fd60b4c6f586231e7e1f746c98715005a068400044b98c9a374c02882b50bfa08e41ac8f3304b6016c23680590972364c01681a100fa1c441228de7070e1132122c151048912e63268dd3056a17f479f844d9bd60b4c6f243618f3a10fa174c38f0722364c6fb8f4b072237dc27d83871bce0d846f4405b80b632a43268dd30cb60ad48ea8de50fd60b4c0248deb089a0ba479982311be237b41c784730502364c6f481b50342268a226c2b50c9a374c32d91d50fd601246f282d31bd643f46fb85df00b632a412d844d1e7e0e3c2f885fd1be237b423990c1087f00c4239843f160613e424f817f003e3d6a226c2b50c9a374c32d91d50fd601246f282d31bd643f46fb85df00b632a46c9802d0d7a37b479a8763097213e42268359070e379c6f481510d3606840b3872f0dce1aaa35ec02d04b60ad43268dd30cb647543f580491bca0b4c6f590fd1bee177c27d86bd0e5a1c5c6f481a106c200046f38473070e37c42f890b28d7b0ad43268dd30cb647543f580491bca0b4c6f590fd1bee197c7a0405b8c9a374c32d82b5008612046f885d723aa37943f582d31bd61af412d82851bba180c30e87d90542016c6b287098282425235ec2b5008643f46fb84811be23ccc1188ded06b20e1c1c78de71b261a6c01d870708de37ba326c2cf05863792056c0ad01bd087e0a8821e800301f40008057024242546b245e5856a17ec85991d50fd505a60b48d0f1a0e0b1c68b45d9808a42aa2e4c5c90d81151e35e80c1018a297a0b4c1691be60b1470b416985ba0b246f5402b856a47648ed80330a8e17642fb81691e7e00ac02880430bca0aec6c98ded195204bc3268df709f6247c28785490d7b47944ae464d8bee0e4489c866d04b6172435e86c10c7613e48ef8df08bcb476c01985d90a8e05a40218051005647642fb82b51a22326c2f28d19072244e4336825b0b921af4360863b09f2477c68a45e5a3b600cc2ec854702d2014415a91d90d4e17941fc45d98bb2341c15b8d048bb30b3415d8dd28a8f151c16882bb1bd5151e68782b91a0d05a615a91d90bee08d412d8c2706b2476c87e838702d23464685869b0bca3cd483b846d09f218f468a85d90a8e188a2f2cd19070e342c2fb82b51e7e33e46868d11007613ec2f283611e823d2c3368d191a2233e427d86490c9a1c242e3850f0a4a136c68984eb09ca258a384c91f09d6344a0b4d1d9056a309c2fb8f3f21fa08d401982bb1bee364c30086491bea05a427c84fb23ad180615a85f70cd905a601982bb1bd20e1c6f391d90bee0ad479f8d931bee0d6434d81691e6a37b42f283611e8212946f7416984b611b431e8df10bb218042a3861e8067476c8ec82b51bca342416282c11bfa37542fb8f3f1b2a00cc33686491c12478470581691e6a3ccc028907708da18f412d8c2709f238141ac83870bb218046fc861f0d36151e3ed87d30d5505a615a82c51bfa0b046ea85f71e7e3654019866d23c2382c2e18e0109f6151c48f80c1018a3d043d0870902d22d9c1bc8dfa82d3) (q (ReplayFast.packedGroup 6 0x16541dd89fe901f3ca440748a38d4e2f3210dc433002a009c2e3821b0ef122864ce8b0e90d715243668bfc9023152435b850e8d3b1a7446e88e111be167c364854f0f0b3d7c82e81e68d3b238434e818d0f0a237a34ec43509e623742a8869d118221ac1ff88df0f0a23742a885e51e0620423d4c6b70a961ea244fc59f0a9e2ff244ec28b2341212e36685a503322ff2408c8d11022212c0c181e10e921cf40e183ef17b5226e3279154913303bc5a54897a256467a44ac0c70182257a3f6c6690fd9224e2fd91789123289c514843b1459223e0558c4922391e9e22e843b09223d543d384cc911b32e41338e1e90fb39146e24835851a439414b41bf831a06fa3f5c63b0d2d1f763de84ca8fb7044c86947d980e6177a12fc25f1d611f4e36687868f5305d428747a382ea452a3d0c18d03f22f9a3c3c54f21151e0e35b8c7e8efb06345f347758b12150c81384fe889b07f4816441183321b342084167889a059a2efc3c50bbd1bfe1e28161161d166e2a785a70c723e6c2c884d18dbe14d42cd41a58d9a422a0b3cb3502ce113437f8681034a13443ba8f2320421df450f8b2d0f062a24200917c8f07059c22684d10eea287c791877d20422cb40af86ff0cde36e459385ad2336164c58c91c50f0513462268a1f0dfe19bc22681671b722c9c3c385a71632117434081a501e213a426887c10e4e0cd47e7813d163e01cc7818551135d1e1e0b3844d0dfe1a040d283351b722c9c078866f0b261e0c273910f0f821c9c7e78a1e8dff059c37f87871f111e7620a8c288f0f149c8c0477d889a26ba37fc56b0df61bfc293816707f6164456687870eea11343be840f15111e1e22681671e4607f45448a1f165a45f44d74783889a2c7a3bec1670b2611346dc8b27163e161c50f4775889a24da2c3c58b0922139c82180c3197e1ec42c3407f8b1601fa392c18921b91c5e10a8213051d06062c680c30386060477a444d889a1c9438b477187723dd2396c0f11af51c960b38bcd0a9e1b2437285ed0b3e20d44198f030c72084431d887f1ffe286450b8a1b10fa44e427a84e50ee11c5e2268a208e2b35f4246c1ed0235113622681670a9e3c0c5908895112e400c7ff91b10c760fe4584868110fa0fbc38b444d82ce153c24f858d0e2a113459487250d4e1cb437285350d8a1b343ba8b2f091a2c6c2cdc4831b4217e4865448d89de2c4c2cd858d09ca117429f843b214613f406187c51272147c2f2902d03fa061c2464775a042059a396c58d0e2a113459487250d4e059c30c8639163601fc8108b2e8e4b12440b386df0c3218e48108b1b165e139422e853f087601fc37987a8889b059c2a787150e1a229c454844d0dbe1b843188762889b1c540b39021165e127c3928b1b0876153c38683ef114e22a4353909b0e5a1d8c37286190c7621f457d89b10bca113449c47638a6a1b1c825472d82ce153c31886b50dca0fe458686cd1da60ee45894725a042153c31c86df0ffa17e4639471582ce08440b3854f0d921b945e687150e5a1d8c39284e50eea3d9c357889f113a21fa3bac1670a9e1b24372863b10fa2f342f6849f0b3e0fe48c291390efa1dc401080130b9a2234073902f0ee91df624f85cb0866223c8a087758cda0fbc1e1877e8ee31c343648ac90e120eae1d5876d9e76463a3b1c1670e5f153c3648f988e5b1c540b38bcd0a9e1b2437286190d4e163403f86390e491ca611e83bf1cd11c960b3854f0d921b94449889107de3ffc8d8863b0d020fe4583887d0e2f06941e18fc080ff14fc21d84e508ba01fa38ac1670a9e1b243728bcd093e226444d83ef1ffe46c431d8f9b0d020fe4810887d162a069484d8b2308760cc475a471187823f9a2c3c6f7095d15ce0e185728973161c25c470d8d96189c37247098e123abc73b825d1c951c263848e3904ca3882384c25f04e239ba383c6cb0d8e1b9e34b90b10d291af66658cc104ba32da0b3c16716651aae7c7832a8d370abc1f1464d81563bc2311c031160514060618c6e82cf059c59843bb8a16086e35b817883cf0074013819d17f9059e0f386df0c7621f40f38fdf0aa61b7c3648f63077632040d288a3114246c433f868b164a0cc44d68b1710fa01dc595821b090245242808b1d02ce1c92280c87d165626b4829809f00c2451450e815f1b3a36c412f8da6843733543798cd283cf079c31386790d29079e45188a10a02086c0f346219cf209d473441e790fa0eec4d68b0b078e32040d283310d921bb483f86fd1ebe103c337867f07f6079a10dc3bb135a228c450863b20061524595821b052e01bc2808b0b0c3f0f1483945018d6a1abc5648fa320fd086e35388a31142086c2fd878715922c2c83f86731f5112e629f850087772cc42ab8c81114622848bf87e7161621f40d28f5f162212e411e83bb066239a20f2c40303c9186e3648701217a1bf228cc4030b710c267358d7d06123a1a107c43b041d12e62d182ed239609420f3cb11150e2c9411e818909720c3c3b8876d1eee1c343c681e70752157c28c45fd863e0bb2027c04f08a517960ff902c8bbf058481145d78c723e1a2e2c595190d16e62c783f3231512e607580f3164a19fc62c84e10af6351a246c9ab0312262223ec5ed0d761714320444d80ea0e3a21fc3ef018606021c7c58508f90de60388ff886c31e0c21742e98b1a) (ReplayFast.packedGroup 6 0x279a343c6e90dd61a1c89048cd99ca1bcc67148cba12a003488e48c98f9208821e3c73b0a2e3ef21bcc15d078e0de22f6c5490bda1acc36e48bf8a5222fc7e345ed8bde17b44ff48c78d92153c5e688bf8bda1b9245ec5fb159122ee810817c916f2efc0fd8ab6916b0bbc459d10102cd22b61788bd502cd22ae1fe894c84df33341378eb8914b124c82890129147155c7bd489f880a3e42441c40b21092206171816689e7085c27a84f30c9e3f6a43bc4f509e642e2434c3f702cd21960f6820290c315dc641485f8446059a425c04520dd210e23680a090730bcc0b34825807e13cc27b80ab1e19148e290852290330ae46a94815902a206469682c71a79206616e82c91d0d20566a28e8f058a3aea407c80f059a0b5415d8e2e901f203c69382b71a6d203e15e82cf1a351f5679a8c3f13fd1f4629f87d08a3b1b4c36787ec89ab15a426d43778b4214ac26a858086e71f541b9851d1b460ddc6e543738faa14741b783731b4920362a88f888ed311b485543d787ae1da2304c6d10c11202e5fd8d4081b3114484d80d8901306c48c38f84817f00c4720403d807a02fa280c58b0a0113fe2a084fe8bd310ac62840a78592029a220c5e9088102a615e80a8900f050462348058a8246fa3ffc4991fb91fc6021919089af15d426b438d85d60e3205bc0b71915195e05b86568f8f16543f847558eaa00723c2c7c71ef91df63768f48886313d460540bd886202f2053c645014d1d7606d8fba888300f4220472b9ed62f6a381c6cb0c1a30c234ec1c307e9194601f90948c4327140af8a428b931bbc83e45bd9ea216a617b8166817f17a405f820a853f0c848ad40a985fa02a414f426da39e16a41368dd08b53099c13286bc84db09c46f0425f8b52097c726826504da38ea2d4c5a90c4209c413c8e708b53387470d827f1c45097e12e826304bd142e2de85c88a03139c6064489940608f451a443381221d9a0f1c0f30802078a206c33509ce1402199c22320e9086e2a8820083ab14e482e408193fe0e542854027a39a446200ec027003a0754040869d10f63ca4434872b10ca139422e854f0b3e1b242d9878510c21794846882f100a217c43b833315fd05462a085890e9218944519088803b075404081510d3a167c3898433002a00747af882b1e521cac3e988d9119e221c04f84e500ee40842f38cec82a30754040869d04363ca439588bf117a139446586c915ee4604640889f0cde22ac0c18151107d10260e181e28437086c0ea88110102075434e885b0b1e0fbc7b7870310563ca42f288d9197e205210dc21b116e0754040854f0b3e1a74364878510721794794858f07de202465f88ac84371a741ff818903aa02042a7859f0436216c36487850bca3ca43958803108e3234421421b8d3a03cc0118027003a047c1ff81890102075421981c31df61d2408e873d0f22163c1f781d70fde056c2e3821b08321c0c4438d8d1056122479485e684370754040854f0b3e1a7436491810f0a19bc84685e50e56201c73d88808103009c0ea88f90102103420488b310a6231c36485a310e60fbc77d811d0f221fbc441917f104a079c051854911c902060ea91c311f1009e01381d5236a23e2013c8a503aa0054013854f109616a40fd821b02f619443be854f10961a7400a80231e521cac0708081236a10cc46c85e70e061d723bed1b51055194610d880b123e1ffc401880f0782061c3958f71101916a645281d50a9e16a4425869d0efa46d432885930b22206439580809153164c0fe8f20914b22948da81d4914b075422688f8910b0cd48c4477d831a008c00e877c90ef03bc46f477d8efa0464819482782b643c2409c5392119204636485b28fc7057c87b470382ba204445d41d59026075443b870303fa23c2381c885221623c20eac8570e0623444138185110a10cc00a8437004e070c4788acf0b263cc480d853d098223a40bd88cd0176057c3f181d51b361cfc23890d48e07234441381dd110a204c34e885711fa1bb410181c3086610dc2c984c10176036c45283eb11ae1cec08e88a91df622d438188c891af10cc0ea88e918ea074a468c885102644bc478488591e222147918812915306140e190c8910b1a7440988f110ae235c2c68827086610d481088e90a82057c46884e5119a15344548485110a01bc1e483ef03461ccc39e862503a6129427f48d1904e4084474815f002a009c0bd858d086610d44688d9b119a07f42a688a9090a21dc442806f03860f241f78ff891a3209c2198015004e23a40bd815f1b9d204e4b0869d11e2204c4138857002a008c00e80df11a2235c07088cd0136030c273893e92c323c4409896110ee1a7442b80df0b0e235a4b0c023003a23c40fd91830efa046249fc0731941238674c8e8b059638aa46fc0f110c123462198015086a00742a688a911a123761e08fae8703036c1c048d181321212460c5c7178e1de2454c433086a153487640df8866005421b80230b263c0c80c85451e2612fc33580de914f10547ae819923552046219815b02be2044476463f8c720272244c0970c7e12223d6c7b10f8a12ac37984fc8ca310cc00a8023089a3ca43958f31102a236407085e7018634420dfc1f9037d020600a80270046007404086511006211c4218187078215047d7807308761cdc3d68f54877710cc00a80270a92))) (q (q (ReplayFast.packedGroup 6 0x544376907f0cde3ca4108859b236a262c4c78993176a26420a8d1c307f605440af85411e521b242cd8787179a1a9c40287cf0e1e43dc364905d1ebe29ec54d8afb153910562a786c9082a3e242b586fd07f6206c0a8c1512211105620a881b84220074794854f0b362f348018fff0d4e186440f881d00fe206a2cecdcb0de637220b4c68b02d240ea20ac6c920ba084400e8f290a9e1b242cd87871ffe218c42e8afb10cd09b62168dfc82f705ec1368f5f09f205f48e183fb03ba080c8be89c102c617fc6cb89b907ce26843648f9b139e470c1fd917d038641a4353859d138109b60bd91c304da1054101899709f205f40af8d97085a3652136c17b236a13e40be820304da26344c581630772365a136c15f1b2e0f141e08a9282f705ec1364c518d9218ec37287170a4a3e8c8308b2c82f705ec35384f922e219cc33c87551f52285c1f28573104505ee27c8ac70eaa05ea623c3311ee905ee0bd90e698671b7c313863110fe2b24826417b8432004c012821302f60e6a2fed0f71fa21fba136d1710cfe0074364905d040619e4339826d0dbe21c47d4426d8d923e6c8b8867f003a19e4339905b1ebe4174318863b0bfa09b47d4877c84db006c009821310ba027c1364bb582c647121e3c1c312d20f1c2ce4b9b877e10ba596cac920fd2c7e1df83b915b12b8e3c887ee87430e8418749e392d23f9486247e58b2e1f92474cfa90b92336c2e9451b892203cc850851b20b1239e1f38b1e855b2efc62389e318662d3c55b840103c204743c88bc31ebe2e340e88b2d07821bb43a687bd0e921cf40c281c311d2239c6dc8bb515c603cc1f7858f07ee0d840ec8335055a02ec48f822305de1d7462482ab11a63ec4248918120b219bc27284d31736116c04a9098989319a431a8696988f30cc5a78bbf1786103c6dc81d520ba3c145da852703fa19bc781891f110a234a620c63d012a426478c8290986732045e14c1f831a46f2606c40f004d05be0fe816e981707342038e5c9803097472b4bff8e721eba5fec4990cb12fee31d822323492f9e89682f08d373c7434d85d2968b2a2c1748b44979301cc5e448d98a9e23625eac4630d112f267f791b9195d1c9622e84e501e61c925e3cab9171e42445a84aed8af615f41ee49898dbe1b1c360449781de117427490a0827f074c7eb813e872b025c4c442ad95da0cc45a74293825e37ea04dc03f013507461e091c681ef0e5414940d581aa125c0e880f7055908b6089801d08160fdc1168feb21052eae3318fbe845b0fdc33580dd04592e9e32d8c32974b0fdc1118bff051e06c41994b678cd62d9c1c080db079a33625bacafd07612d9e1c087610eb92d2e198901c89c7138c00e41e1830a10040f04b2b8202052406a8fec96532a7c5ec8a9495ef3c747d486a50ba52b8e5ba8b8d14da2adc28c8b4e9553468c5804a5d95963e6a4eac0c1067234f2469c8d3174d07560ea8faa91ab1bb446a48d39756234c55491b51751236631d88d891fb13a415048d5839a1694207905d11fa3c12469c8d51752234c5d586c915c627542a78a5d07de163c57b918b1ffe2d9a571cbab175229740e185e5123e23544698db922fe1f9c5d28ae316ce470c07783ef067a0f0c1fd83608fab153c7ff451187820f145c781a716ed020604085108b0302dc1eb40819e6a0202288d12b0faa307c28843778b260eba05ac0690a5616041bb80b4888342b42204b278cf64272592c049233d2c8e1e28c4e963f0fbc4bb4b17878a0ee44d049b9877e0f0c1e489b8962b0bec17e8d6e944300441a348e1944209741308a1a86ff36741bf8e3e857f238458b82bf16292c5e58b8e569437333415f8cc6860f3a7c1838d7680f70f842be8a1b1e8900c6018807a963b10dc50d4b198ad215b405c4b1791c20ae471c4b159d320adc75b4b11856e37f2586c435086e136c00e4b0b82ce0b1e5ea8b0b058e0ae41698e2e858f38f41638e2496172f5488282d91801205640a8166961314947ab4b078ae21a0c32b84dc9377270c31c89ba96072e4c5aa8abd178227a453981c308062f2440247d18b0a1f42543c6930c0e1a5a510ca211cce0adc7354a2185960afc7324a1b886a137400e4a198d0600742994a17802600940bd8c088837008420d48199d2220646ab82bb1d41206616882b91a71205640a8a1714320aec40c4a19942e3a741688d36942f0b4c16a82bd1a5d004600f801101cd27fe1818e66911717c42fb8696901f0064006817e80030004445880f1c0d222e0008df2901f0adc6ed42c1901e0b0216dc16302ba2792161c6cd1f8e0ed2160c2c105860b6c44542c39a3a0b0c696436993fe285c6d883691d49285e1ba835d1b5d27fe7198e4f1b3926c6007913492b706444ad49ad826a04a48a849ab8546059a4d1c5d10d811a961a886a4933f16542a489fe933b1d9c0a38fa08ff31bb43fc49898ece06d40c682048583203c71e8e8f058235124b1d04f17b5258619d8337125d2536159865703a2160249fc93f129a38a41648d22929b0b6c1618d30927f356c72f82c11d4523f629690ba91bf154c364901091b341a438386e491af1de47bf8c7e91a30f9c0b1896909433c3c5f044798a861eac39a906308f110f62f08037087904660598118867f085c1e984a081530af409482fd01523cdc19f48cf8d722b02375cbbf0a82) (ReplayFast.packedGroup 6 0x3dcc0534391800225aa1b6c1c31df63dac1fa40a787de02c405383870aa200041c8836d15450e4605883870aa200041c88c81074200040588387072216242a88c8109f2070c77d8f6f0e9204740ad873d0f22076405d8f030a8e059c1fb83b70186250c3f7892f044642fa1dbc95d168636e419a80ed023635f21d0ca8f12420cd46dc8f0302362ac455580f10922139c7e7871f0f6624cc4348d8687233c8c058438783f63fea1b6cdb91e463c0c074cb8912a20ba45c040a781d20fdc0008b91014e2aec77d811d0f22162427c83ef1ede32040ad8b530fde2bc411183470f350da619b8b9a8457149c29c8c0681d3059c1f58001014e02c42c484f917222aec0e18efb1ede0ffc3a4874d023a056c39e876f0f223be40ec83f5175a02ec4b58c8116a61fbc8e38af1012232045a9832f172223c4477814901d60da4074822b07222b1c1b6436986d208ac1b686cf06a24604753866f07410db635d8fa30efa1a4c3698baa86d3318c7a843478b7618d48d2419391de23c45a98331066a2bc44b581f91e22064a053c3ef0162000427c86ed1ff6103c0e68c812252029c1fb8ba516a62e444558af0814f320420786ed039a284c058818d208e259c00085a309f223c45a9816720b6062c8d18b910a5a1b3c369867f1602029c1fe87e511960e1c5d5893e861b0c3419a833d15a50c364a18331125d08a60b88f168423258487a893681931bfc492896881633d7c00084f9016205f477b80c91386058c08cc4f90d523052064c00101623bdc06484f9016205f40008ef702be1bb47e5800109f21afc6e386a916be103c59c83fd1b8103268798fe921e6057c2c484f907de465c4d48f6f16bd02c600080b102322724108899907de08a477d811d0f221d343de87490e7a070c6dc89dd190226d407987ef01922692114c9991b722774100890122160ba44eb40c9990216240ec80bb1b72277427c822913ae3be44d783f704460bdc0648c4113a108a63768db913ba168c2c990191e062744290852708ba460482d866f09a6123c29183d71e26440c1e78229220226ba108c001016232044da8db913ba075482e818b03fa149c33789011e060cd48c489d6823302c4000811919020c341088aa2861b36e400e8c810dda057c2a0800101460f047f390f710ea2a3c35387330e6a0ff4563873d0f2a471c54483ef07ee17f40e98a810176088c17782ab18923ec48664211a2ea45f208cc0b11b72000464081d520ba062c0fe85270cde3c0c08c8b3d171225444428b80823300040588db9190207540fe840f003a1bb40e68a1320ba149c78183ef0da61b3c0a8815f0a8213e41e08fe721ee1a9c399873d03a6151c0b3821107ee1fb408c91450b3907de2c99012816300044f38f5f016200041a38b90816300044f3840f0002168c27c80b10daa06643ce8f5d17960edc47886790aee15fc564820903ee0c340a286330d2e17d424340b1800213e4375905d031607540a885270a6a1b1433f8209028a02c40af84ef17222ee40c383c121ee0bcc39884390a3e121422e8b9e868f028c55d430d8ab2325a179c5891f5a3e0427f42c18566003c11a42a980ba0462108c3f7160106e66be830d1d0d062e2078f0482a341742078539208d029e20781cd07c5000627c815100023c8c0dc80a70b8217440c586c1235d062e794818a814f054400086c9014e30c206ec03f06da0382053c211003a40b42d186c90aae13e44b281b90dda41fc33c863910fe13d400c903b1e5203640b486311e461a0408d91c307f645fc7af82ed05822f3435386a305520f941e682f318a630fc05386bd078e0f0c1dc8a7a814f046c053834702c60f1c67f8d6101ba049448d43478dda16c424b40a79a763ab474280a71d650bce15a819f0b4613e4179834706d212740c7884e86d31af421683688d7b1bb424b83bf15262d645ad82e9128d127608d849d02c60f1c43e83691ac236ac65380dd0151127608d86ed093a125c35e85b11d5a3acc02d8d7a8b630cc419e893a892f29e44948ad715aa070c24b449d9b06392c73b8e950e1216c2154c19f01a60aa440d889d0939206e0cf82f718ba00fc24ec3ef093a10b46be8ccd1d763adc02d8eb4893b335c76c8ed31daa016c6c041b9842200747948f230d921f9c618818b8042004c109821702d22072000c00102a10376198833d1239034e1788b2505e9000600086ed20fe19e433986810cfe470c8bf86c90b4613e47f08c310c6203744d181dd09f2034a06ec6ed20fe1b2433f86790ce61a048e1917f0b46417443880d387de30c434586311f363f8400e855710ee0b04069820504da0f341e7801901ba165c7d2849d001e26c40dc40dd9a0603741a381b8803300640c590a484db09b470640d3803a2d9c2cb858108360f3c7d2849d001e034c11b82f288370bc462982f485830fe4119883902ce43447a84001903607743648f9b18623f842c484f922e2416c345875507f61f9c0098213042e115c41c83f702ce0004160820508360f9440f483985e22c2a40fc1c30702130c0b380bb058e07641c9873b1fc6267240dc5570d921c347f086b50d5e206a40ec0e1058220e240dc6c922e24174339875510e2174a20ac7bd02f745bc3e1415182f6206c20a815111ce470c1fd8f290422153c5e690030d4e18641e389bb137e01fc4de481b882a)) (q (ReplayFast.packedGroup 6 0x1144769425f957a2a94794859b0afd08b64e58adf17062bec5bf40c98002023c31d84f9045a03242a787d320d21e1c386825f0d8e1fac36085f72349032606489e884bf18ec38b85470a9e41a43c390df0e1a1b1c00e86e6845b097c14e87d3157a317c116429d89f241a43538b0320d21abc35a863b0a9e3ca4386871717f61fac33685cb0dcd097e31d871720d21ad4357825394321a5211fcc67045b2af48be89e88393030c20641bd963e2b741e18b5c811f0bcc4b2808e82e307ec8164109867a128205ec33d1fae1282047c2f309f2023c0d38407016102360468108811f07241798001011e0fbc5bd896d11e62e4c05e8b55183e102c086817116f62e4c1dc855715e60cf475583ef16f62e4c579833d0d5213e43868257037a14fc5d086391f361b7c36386c10bf6097a0dec3b902c616243e683a31cd102f635483b902c616241fe8335218a278c3c983eb038a1cf4312855b047e074c28184b90bc202f20b8c63b09f2307c84690690d8e1b042fd85f3051e076c347408f85e60004047410f867a0cd4568408f89f208b40b884970b2e05ac0c6855703ba2ebc0de8b9301860fbc0878af3077e0cf45aa83fd047a1fbc3c887930f2e1e2439e8723074a074c250834102b62e843b386390ffa023c6218f3d0d6a0e6a087c8f511f205ac0c685570452043c2ab88f90c7623d40e6908d0e1a41a47d3852d0fad05c600e816b031a155c2d281dd0b1206f45c983ef01ee307c23d810d020e2bcc0b883bf067a0fdc75440f7831a077407b86bc845b08b4249914d0fb605ac2ab81dd037a23e447a8b9316aa0cd414e8af304a61ca214ec18d0aae18ec114810f0926453487484dd0cea14d41a4422d8b1208b438880f781d605ac0c685570b4a07740de8b9316aa2eec1f783fd066a03dc14e8af3077e08f473a81ed1bc103de2ab863b01ee0fd459983f704462fec1478c550c291c46116818d03ba162435e47058e0a0cd419d8b048e0b24e419789448d7b05ac2ab81bd17262d545dd83ef066a03c435e8af3077e35ea35ecb5501e203dc1fa8b3307ee35f207bc63b09d22e8404b8f15220e14d478c80f70ebd0fd6060813b0e3a1c7c3db873d07ea074c2af815b20823c545d0422d82d606342d281dd183e0434083822d02e111ee0b581cd031a155c31d82290e2e220a0b8c0eb003a155c0de88f517262eec599802901820cec114817115e61d9c1df806f011e010c5f58bef026e2e8468f8c4b0e4214fc2748d290f56098c23d41c985e600043d086bd03e20fec0df81c916f62e4c1dc83e702c616243548af316aa08f41f587ee839300742ab88f5039113465c98af3047a2d521c0c38102cd128627580752275103625081d285e70bcc382844d1e5200044ec890307de030c268840d03a61cfc3e48be10b36274a268c44d1e52134435386b50b363ca44ec8903018620ac414854f09f2274c61787110a7e13ac31d90a30dca1c343b189de89a31134794854f09f241a4388863909a21b72388c9a713b2240c4e980a10c4313ac03a8cd085e71c1400082f30fa6069c2268f2921c21a9c40287cf0e8a166c0af86210e221e041f38fc88f03256457d89308c432b9c1e486208e232d9457d8ada8c432b9c5cb895f16d601d483942f382be1c142268f2900020bcc3538711100a1f3c3a28b8312a60fbc7e442f38e0a113479480010ede0bca1dbc0c712690bce1f7862105e62e0c4a98b7f0fb22d82179c1870782436c17983b708762d92310d0690142057c31083f70f021e6c06181d30e7e1cd43e483a117c22dfa3cdc953070a25623c0cae7172e257c03b833d19991dbe794859a8c43057c2c4876f112a074c39f87350f920e8431084fe8edf2c4c58d838516411cc63e780bb22c11c267e380a68e0b00043828709081a16241f789e90a822e4c3668b7b0d520f143e6834120091c26382800113d2061c1e08bdd16f51c160d380011726000438289e902be150438886a720d217f61f78b550bfa2bca382c0a71f8e1a9c0d389e90e222e4a19bcb33066e2bca37fc3c1077e269a375cfb7016a14ea35ec1031f2503265bd80c9157918ce24e83b28c432e0c21d8b7e8b6306045b5441fa2fa107c2d845b7938a276446889d28b63070c2c481d70e7e1cd42a084ed08462c3a2cec57f014617fc4e2457f93362ab41c28aa68aef252c4a985ff1245151e5bd8abd0bfe2e4a0dec96d11ea23e40de8abc8a471b342db451f8b262292277c191113d0d3e088834e893b14ec30a91b6892f044c60f440d82c618821f5c7910f261e2431291c88193070c2a083e701910ede4ec919716d50e862a087e2870b061c1e08f7081d30d2c366855703220ecc3b38c070e06054a058c6cd03222dd2053c1cd08161c12000c0a707ce0e840588385070e15440008db919023c0c7af83b70bfe03a21dbc3e712422a8c5588a8f15560ee41fe833501e210bc0aa8fce814f0e840588385070e15440538001152e25240e18db919023c0c7af8b7116922ce48ba840d16d10e860588f2307090e4622e84e50f6e40aa1c2cf5f014e00041db83a10722000405386ed1f962d4c19a8b7907ce058c27c86bf0b122e441dc83fd0d5210bc3c9873d0f021894606840f03a60e1425c8503228e3a0c06080c3047a00f21d0cf5f014e00041d083b795762de42ff8b908743259c05840a78162) (ReplayFast.packedGroup 6 0x304047818d037e07e43d081f103de134412880de818323d42d286cd233206647c684071f6e03d4081814501820322047c08f16f627a40ae83c507de23d447c8b9301f62d541fe810115e613442fe87ef1fa61452080cb7b11ea23e42a4863b02021a9c356810d17421f0c23186e6821b05742a18bd90e66156c32d87ea820318ec1fe8b7b11ea23e48b38fc50dba2e84363854317b21cd43ca81d102ce1fb43f540fb8a92040420580a70a72065c07d8fc70dca22fc356802f182103ee2a4863b0dba1ab435985331e160cac7fb868e811f15240d38b930d6e023c4f4818720d21bfc0d38af307de1c245aa84d107fa1fbc3c887950f121cd428a83a903521b1403b86dd0c722e8206fc1cb036e378c01483cb02da2fe2060c1990b4a1b3429d84070c7640141da829706a61db463d8051090d023e0c681f902ea3e82043c001115246d45e088a90a92023c07481cd09e2169447c88f507de17140608087037e07e40f8825109a22d9c1fc8de28183152427885a50d9a06647c68fb70a76051407d80c10c1e11ac3138694810f2dec4f4815d07de23d447c87c70a922e4c08686a70d5a04fc06f870d010d04fe89387eb1742196c2a1855b0e6643da086c8f511f21f1c2a484f1133e14247e280df1e3a12cc3f540e9834e452c35b87a320d22e4c0ad850913d2037e5d085430bf903566f58dd71622059a060c63919f9021e78e8086811f165408080d508162c748238eff032e023c01487fb1655023e10a82170649021e2ca87c7077615242788f1b088645a483c85d3010e1252000c0e901be15447818001011e3c8c060810d0b122afc4b78b571762070c21f879881bf03040478001157e08fc4f540c181d2023c00080c112ca27aa060c15f02de023c000896f01822ec4061810d16ae0cd40e680e907de074c206873f0e822e8c39a87c90ed6169c1d08805044215ac5ca86f316fa101c1a58f9f07c60fdc14c82df02cd03060b781cd01d2164c2d580e901be0434047800113d625bc5ab833507de057c80c8ba311f63c0c29285210b2616240608bbd0d863c041bb84930cf610e43778bab09fe1cc426240c180e6057c22e84e90eea04fc21c80bb0182130c108c66b02cd05be07481fd2216466c8e98f23011e00044f58bb117460e145ca410d81d2023c000810d0aa23da455f81c31e062ec4791896f018605bc5be83e720020ba45d18bbd0d0647420b7c08f000203a40868f2312de15447818bb11ed22afc0e183ef0b0e06045ed8bbd172a1d0434191d10896091c3918ba30422128457a410d81d2023c00089eb02be08fc55f816f12de04345d880c307de074c126873f11922df2086c16f12de102c4f587db1e0640645de85291746411c03984e9021a33447c28dcd084a36d2126c16f12de102c061840d03a62e8c3a08f090b4e1ed45de8c930a022cd2125c53f09ca1e9a114c593220505ae2168ed081d300040478bc4817b024c6d040a3867a37ea047c0a3011e00042ab84f9017a1b340c880e902d6167c3e98ff1114602c457e8631080a07261d99185093905ae07480bd039205ac1f78b7b0d522dec62f83c682d7064436681c30a4610141d8834107de2dec57981630d5225a41e1838281d302f40c886cd0aae0014277834b076603a43e9849d0ace40ea074c0bd03221b341a583b3000a1c4c27781c90aae05ac24e85750a5613bc2c48b5515e60cc40748205183903a61f781911f220fec27781c316aa08a420487490e7a3f64074422981d603cc26e8bba82d70644366834b076605ac8bd85570c7608a4125824d04be1b8c7a2802911d20e4c35a82b11e3d02f60e481c3017a0fbc2a38f290bca166c2bb825317062dfc4688b6084a717fc2d840bd83920bcc794859b0bca16241f78253017a0ffc1d1841906d20fdc76883bf15ce060449840bd83862b7c5c1895316fe02f45ed43a38aae1c34794859b0bca070c2c484f91df63dbc3a4815b0e7a076405d889502ce0fdc1518c0905de0bd42da8c430cca0e8c1df8887076f2b2c8b543a382b6302427c8ed309f6179c7d48eda84a70fbc2ab870d1e52166c2f2858920d21a9c1298bfb06d22e0c4a98b7f16260edc32f84b086d3070c77d874902ce1cf444a81d884a71e1c83486b50d8e18ec38b825285e707242ab858907de0bcc1a4c1c311f223d46338b9315e63bec3a4811d0e7a1e440ec87ef06d202ec5aa8b3307ee0a8c17a8665045a45aa179cb9307de16247b7815b053b204c12fc557180e08147d041c98392097c54c41c987de058c55e8f290bca166c556892303922a9a12fc3ef0b122af479485e50b362ab44918aa7018613ac21d825f15060cf4250871f0e7a1ecc4b1425f9e522ab42cd8aa7087614fc2f2892309d6155c386887b10f218ec8348fa70d4e3ea48519049156508b636586c70fd9032624e83b48147000404780c9014608b211fc15f083d028e05186cd09f2167c2a78f290b363e2437286e10ace15a41f786190c621a9c871823f038615cc414882b13b216dc4e9807f22d6277c33a902d2092137c1008537020a18ca11fc99b15062ab457d8aa6845b16245798abd13d20f240e183ef02be150445040a384be08fc794859b045a16742c484f904be070c11f8f290b3608b437f80a31df60fbc4d389d9185e1d2408e873d0f22076477c87ef0176059c4db85b507ee))))) (q (q (q (ReplayFast.packedGroup 6 0x45c47ef81e7012503a641187df117102f60468549157a21c4439900681270434118408d87de02f455a403b8016021c1028001011a00ec5e088e511c61f9a046c3ef012602f47b389e91726319c4b6858f0302023427640bd923e2e2c4f0858f03123bec1e0818106da1d2c46981670e6a19ac7d78f951731024e55a86b7157a21c443986c9021a1df201dc5570d6e05d43d187a9036a2fdc01d40878016021c05e80fb026e040407e809307de064436681c30a9213c45bd8c5f16aa03a457983c306620d8407580f31776168424e83b507660f4c1e5830881fb024c08085230d9a04340c8811322f615245bd8af3078603f420281031c1d03f60c883fb0762040c1a981b701fa041a09bc0fb0016021c05e8101012604dc09d81c307de04fc29c8139086504ee09b80fb038602f4005808701260fbc09d813f98ce2e4c5bd8af316962d5209dc00b010e02f4846810082732e4c0ad858f1edd04de0058087017a040407d809307de070c2a48c67172623e45bd88f5203a3bec2c787491ede1cf40ad81d9053a02ec19b81370d8e08b465887610a1e1acc36c918c826f23d447c82a30a920434618870d1fc23c743568a190ba61fb465886590ad2225a083c3b50762093c1aa81068207064420283b50762093c0814113803a1684435410383220d4c1aa8103020d04362a486b322d9041e50c86aa8207051407e8173037503ee00580fb010d0406049820301f60fbc0e18b7b13d205741e2858f0fbe3fe439d806f023a415c81b40fb81262af207bc4e5208103a62a481a481932dec2dc89e8817b021c708800b010e0fbc0498abd0d6e41a42a4858f0691024e7af8f67019203a40e191710d0245fc17691c307f619fc1f781bd01ea024c56e8b3b14ee2e1a049c1c322fe470c1fd91710cfe1a043378efb203a1d3408e8c610f7a1e445b380930fde2ba457280f3099612442698ae108b618e405e4093a2fe1a043378b4715a22d042658b3f0126308a07ac1bd16ba2b6459b8c4716dd03a6064917f1ece470c1fd91710eaa0fbc06fc6810a922a8453f8871151a06f43f7823d0f221e241d28341048a3f52064d1710cf219fc3aa86c90b4615242788fdf0d5a1acc7d1801b004a067429d8f9b08d5021e0058001010e0fbc55a8b7303862f048b891c30d0219fc1fd8b4d176616e40f189e1023a45fc3c88aeb07863b12043c00b0002021c061cf5f1781021e0438ab511ca238c5c58b4d1df60fbc08e8bc10f2245c43f786730cf22bac053cfa920d1021e4088bc08017000404380a7001502d608990d9219d029e0b89021236a153c48f89e507de163c28880a716ee0b6c79488d30186074c39f87410e6a1ed40d1806f00e201cc5778b9d0c7644cc2438bb708723222053d1b513ca14442c783ef123e069c5c781871e52234c053859b1739029e06180731f5e13ac39987370e7a1ecc3918bdb2276157c19e833b066a12bc5778b2f174e2d42013c1cd0b4a009a047c071079206a2046d1c1175d00ee66286e2804f1b34375400b87de00040438027011e46d42a484f1039a169447c88f517261b340cc8f8d080e3edc29d820900d240141da835306aa185401d8baf0016127457c86b31e3a02d42828395037602343b6403b89e21f1c2ca8f1d2375009e0008087019246d4047854912da030c053802701d6002c5aa83350076037c3cb8723027603d409b40df87fa1fbc8628af316f61adc834403ba36a2d541fe896d066a16341cf8bbb01ee0402005c0eb031a25b406188f511ee23cc47c858d011e152424b80df1776139c24880e917420e54579833d1f9e2bfc38f845f0e7a1ecc5ed81d3095e12b40e381c50cba00ec0054027a36a029c0c6896d11ea23e42a481dd004e307c1fd8b5501f62e8431c844912da2d5419a858d073e2eec35e80f102033f3c5bd87230f2e431207dc33511ea23e42a480fb1776040457984a102aa1fba080c549211a41a438685350d8e1acc2e98675234d03ee07880e8814f46d44b680c30a9208244f483c1030e03ec07580a716aa0cd41fe842f0f2a1e5c39a87231f5e3f3c09b8ba1177601bc2eb40a7841246d405381130a723e6c4b68bbb09ce27a424f8bc9174103ee8da896d0a92009c8198be907f614e45aa8335085e1e4c3ca873d0e6a074c7d7815d17422dec31c86b70db903d6275806f0bae2e82074c49109ce030c82087b90f821cf439381d3104e04e206fc16d02e6420a064d1b5011e152427881cd0b4a23e447a8baf0f8e165406f80e9031a423429d80c900d246d42d281cd09e223e447a87c70b2a037c2a4818d0a7617147cd870d08d503268da896d073e152427885a5039a23e447a87c70b2a037c0c6853b0e1617145dd9033183e03245aa84d101e235ca074c08f236a2ebc0e688f911ea17145dd896d041227a41e0818701ea03ac07d80e916aa2dec19a83fd02ba43143c887930f2a1edc39e87350fbe074c5ec81a30abe144c09884cc81f703ac8da89e9039a23e447a8baf0b8a2eec2ca85490816029c0838537206a113c89587fb01f6040447e8ba0820318e424540fb884a0cec19e8e190882376207ad1b5039a23e447a85c517762fa45aa83350e59037e3658acb1e3a1252064c4e9174218e478d84430362121a060c66b18d1023e8da8bc0810f11348da808700022f040e6854909e2169447c88f507de) (q (ReplayFast.packedGroup 6 0x40e20ccc197122603cc484419781da03bc515419394c210ec52c418d807e303a013c54f033210448e98026830316fc8ee417581da2262089cf1d022505ce23a8eb682e3054c0a4416f84460a420b6cccd1d6e11c475a415f844e059a0aecc811789056e66681231af9055632380590c0a0c2c09fc243039e19c209dc4a307b504e60fe81d4817702ec3a64137865e3dd2089d0ef07bd043e01f8808821b173c2184109961a2852083c4a90879040e37786a48203050432840fd8ade135a07dc6790ce619fc00e85d281eb1b2c3b140e98dae14d4368904a81771ef407b400ba03e2302000c3ef020203a4000800b017603ec07e88d3171a0ab407a891f03022adc7fd8bc2820303a4000800b017603ec07e88d3171a0ab445b81ff0302247a07ed0a7055903ee000800b01d203ec6388bc281f702ec005800101d20ab42a880fb1e062ea207dc0fb001603a400080bb055a2adc2b28bc281f7000400580e907de2d3c0e180f5123e1cac3cc40f58002002c07482ad1e4602ea074d0210175032619a90c48177002c05d80c79ebe2f12060c67505562ff205dc00b178a0fbc00580c7018202ec5bc8b9112d62aec1ff81c3203a320419a8b52818f0304064800b01762de45c8896b077232045a983fd066a103c75540c1818203d42a580bb001623c44778bc516f22e444b383ef07722aec0e18efb07fe40743a6811d19021ef43c88b53238e0cc45988af101f62ee40638bad01b603a207dc67f2302147434940c781e6124407b8b9f0c7a1f0c34a845b018d03de24880f681d3024447788f10b2a07cc33590b502922e7c2628693177203ac22e848f018f19bc26940bb818203d40ba800b01d223c44778bc515763dcc1f781c30b1e2e4477d8749023a1cf43c881d9017632045a987ef15e2031c59883f704460e5c1a382ef07a61fe2063c58f11de23c40ba854b0d3a031c4b58bad045616545629181119e1ac47d140f5801600045df40e98182002c0008bbf11e223bc5e2854b02ea103c4b3896b1902062c3fc8b53032619bc33f86b917722b148c48bac81830304064c00b178903067af800b07de279c0648abb030a2e441e083ff1df61d2c08e87350f2210bc074896b066a0cec0c08faf067a2d4c5988bad173e2bc434080c081d3002c4f38b910782032455d8efb023a1e441ff83ef085e03d41988af10016032455d89e707de080c1e08efb0e961cd43a4873d030a070c005858f01d2421c0ec40f5801632045a940c99ebe0322074c06f012a06a42a18b9e8193002c5c880c916a60ff44f383c111de23c420787f91d560cc41978af101bf31240b340c98dda3f2a051c435086e138a043c6870d0900ee364810d0d5a028a005c001001600ec8108086817b0ffc80e40a38d921bb486640879e52021c051859b0a9e06942f2891f11a60fbc05e81c317b61cec3a0811d0e461e640648db918e22d12064caef02122e7205ecf5f1571028e04385e5123e3ca446983ef01462ae405e8db90dda41fc5458aaf0cde221205ec8111571028e0c082e9171e36e45c24087817a153c81080c907de021c0d280a313ca2d44577840103c20cc41e4874e81470fbc7af80878192070c05e8f292042234c2a7808713ca2f1c5a88b8f01be14643a48b770e7a3be43868bfb165d021e07480c9017a153c7c4856b2042396c79488d31b72021c3aa907f0cde19cc33c80f50b36070c05189c7139a26cc39289da81eb3ea400d82150042085c461882111b622bc08f83c101e63dd458a8d7481d3153c1f78f7b017a153c81090691fbe037e5e38b51171e2bbc08e8ae2819302f42a78f890ad63ca481088d310de21b44ca8ab915160fbc3648db920fe1bf4557866f0ce619e41fd84911fbe3ea40be8a95078a057406f8793019210bc0d2833114f9037e3538f2911a61cf42ad81d3094e370a064ca9f152a0f143c987330f721e2c2178b290a2a144c18184d2817b153c06481a51f1215ac8b2856d2042396c55c89e515de070c1f783c91ef61a9c05e8b770b720b6c1fd874306823e7c3f983e2817b153c47686b50d5e1c3405e40c98a9e3e242b591650ada408472d8f2911a62ae447688eb13ca2e3c0e1917307de3bec8c5874916ee1cf477c8b2f01921ad435785330d2a1a4c31387ec81930fbc0e18b8f1df61d2439e81d901763ca44698ef9165e45cc4f2918b16ee23ac476854f1f8a16d41fb82a322ba3c7c1a887ec81870d3c7a283768147070c7f9918b0e9a2d8c3ee8b6c811b0fdc17b82f5045e0aac19f408787f6470a01dc00b0002021c01d808d040a030c0648f5f12da070c1f7858f01be3de40ad81d70e7604743cc80e916f62bcc1e180a281d3148c5aa40df8a9206942c781c307de2dec4f4837915e503267af8abc817b0d2c1d68405042a1a6a046c6cd011a070c7088f9b123e23944718bc117321f9c7ff8c3318e2278429e86af0d6a2d340398c5101da077c1e48aea811b384455a403b810e002c000803b0119024e36491710126237a046c0bd038602341f780c918ce2e4c4b681c30b1e3dbc5bd815b203a0a7463240c9a2fe45c48e181bd0d0219fc1fd80f50192043c80e836101da2cea064c94f12822d2c49640bd811a0fbc55a8873157a45fc8b891c307f6037a046c08d017a03245c988c501f503260e183ff1df61d2439e80e9019203ee2a485a30d92) (ReplayFast.packedGroup 6 0x3d7c15a82411cd61bcc75f847d08da40646158a311d6a128c01e823d148906ce349800d020e077c3aa867f0d02408475b8ebb00fe18d431e87f903661e7c1458eb5199a1784251847107b62944090812b0e2a442a0d9c07f0c6a03ec34c87550ff218f4315825b0d023adc75d88ad0b7a38d40d9827321a23a9c35f908f056a0d6475a820b007a1d4c238877b199a0a247548f431cd5077e0839021001a3adc75d8a751e5218c431c84511d6a128c53041078d26041c3408a72820f29cc517869714e21a4c03f867f003a1b240068c551d76315c31886390c3621fc119810703e204ec3cf81de820f19e433f801d0c7619cc14c8106846701fc33c867f003a18c4564863b0d9219cc4568e3503660cfc7af8ea71f520bb47548e6b06ba1222115c27d215e08fa106c2611999056e0ad8d3c83f304ac6be41b387a622b2065c98700e62962046c1b3035e14ea03fc213042e22b200acb2504190036349808d0d06007433b868100fe032c0068a731422153c81686970c6200540f98b2522ba3db20f9c213076d005645685bd062a005205bc017001e027a046c07f0196003434980b70a9e11347c48697150e15ac0f9821303f219cc36487550dfa3f7c14c8fa92272106c046820d913a05220fcca33066228420f9c00d016e3ca406590210d2e18c431c84510a9e3e242b48a87205a01fc34988ad0b7a085c32a814703e619fc12f81cf140a28245038757141507ce5088689039e445412a40b780fe00343498a73016e1a5c10987550cfe1b242d186310c7221fc3fc84f503f204ec3cf81f283f3084c3aa867910fe19cc0f88299158e2c920f9c28103bf130c2cb858082771ab47b140b7819629cc3aa8693001a22b42de90d10eba1a5c33f80b723860f5437682170cf219cc2d1863110fe09cc7d286ad0b2d032e03f800d0d2604ec79480a90d0228440ef8683003a19dc2a78f290ede3cd40f986df0dca1b1c06541f3842618c4565916b0dc208cc592889d083600dc0fc41df915a16f418a80af2222073a054c0a9140104ee5398681145e02a619a8331120d01fe3f5800c806f09140f9400d801a1a4c538807f0152283c216833d122e1a5c810824308da40c480c8c43006e051c0ef831f02d502a603f8a71001a1a4c1868a3102421a5c5439021048611b4818854d2032310c054842d006d02a6140814702861214126846504a901fe538800d0d2601fc05482db03e102a621680490152048486b86972042115c1458ed31db23b5466b85e1027502a634989170676059c170842d04b605ac76c8e93063e0c8c3228e731b0202a4106828b0c063b5a03fc25b14e200342168a31065e0cd40b38917044a088c86b8f230d2e408422b828b050e1afc0be8cd71b7e3b6c76c8ed51ce63b4c02c914e801b1a4c45685bd001a283c1988a31067a0c6418a89170bd200560a381ce801b1a5c456869305b6003431a8a710d26408435d869f0d4e18f430c85bd115a02bc86880150cfe4174115875d14be295c536807f14cd08ae538811b0456038401f81c7122d08ae885821b1e05005634985bd115a434432a800d0c6a29c481086bb0d421a7c2e7863d211e3c9c35f8607015e085c344851f002a048406b8be305be10641158289085a3b647248ed31daa335c2f1813a85bf0f745768f82802b29c481080e1008e0cca006c6350d26181c456800d05b61a4c456801510ae29c432a82170d122f8c2e985c9083205aa006c693115a18d400a863d0c0e003416dc31902d5005610b86ed04e5003634988ad0caa16f4057821714e21a24810851f01c2003400a803f0ba6172441a42b1856209741348e588563387c13a8e808197084c065408d8d02195431882c10cfe007436482130a6202348cf42a3830a465a14ecee31b0a2f7c73e429984263ea4629428185c2434213fc1611b3109f60c68ff1047d09ce33f801d0cf219cc7d8833f0ff109967af84c684bf19fc00e86790ce6168c07d8fb1159213d41d54253a0ba046a128ce1504d2378a126c24d1aee0bec6b8424d85fa27fa123cca505fa3322122c135025e3542121c6070be219020e3c1c719be04b4652423f851e18448d2418d831a0a5a118c043083908ae0ca83b2827f27b40cb890881a3181409f40cf8d8614947814003819e000c0684221959231aa104c4131851072e05981ca83f307e42168cd683f310b40b5877f03f20c444958331127908168108c42806f352476c80371da507e6739877f04ce24aa0f9cc9f026633420f7c1ef193e049465241f185ea20520f7c129025e33d20b5c42502d5063e04e80a10aae063a0f3c54f0dc9078e14082671d01077e0ef8cc303c3099466b41df84ce076613e8e7283af075c670827d1dad075e140827f19ad02a666b8d811db202a474941d3860e0bfc17e8d8a83a30b3c77441cf911a09cc12e8cc2839b11b422a41cb862639420e3c1350252361a0e2c2171e3905960d08164820f1bcc75f4101897a12d41eb852f020e040419641078bd6085c29780610686041c01f8f450f09041e1448660819717ec50c403d894600f2052c0a5024e032a01bc03705aa12a4083871901a1032e23784a50bb6032a0e1c5f520d506fe483897300e62812046d1710cf219cc3768fa9158e1fb404641bd8c4a1f420ddca291456139451341b7807e30d20dacc19020a1a0c270819d8ad2))) (q (q (ReplayFast.packedGroup 6 0x84c2fb8043046a08dc171824d202e0c32106c07b0032003434581e104cd03561268ad080f702dc00c867f0d020034345807b0a5e02140a08095028e083406a852f049a048415a866b060600040dd420d801a006405b868100f614bc0428141049a1d5433c86490426083487c411f8166075408f407b80f6022c14ac14504d9022e0068019010b1a2c14a407b801a0064345828f016e006433f8679001a052404a808508d6022c04887550d02168c32482130bee174c7d88ac909ea01ec613866d014e0c8c7af81d3129a007c554859505c901ee00c80b70cf2084c00687550bee2b243248fb10ba61a2c171824d061a41a402c889300f50c0e75b8d871dca2f7c73f42ff8002214217dc30304c10b9e75c8e8106063622172c5590c5d0b360a090968563378c6fe82fb1bd5038e1038e1301c637f20aac2030295020e7728cdf08e63b82022c0a1186a154c02284828047008c04181548113022469e425184a237f2146c00d00321a2c147425d80c6120a119c2bb1aa10836053830c831f08cc69e41019dbe35342528edc81a3337477184751dc102de0008a7280b3152435686dc8047040467a401980b2003401185f7016e0062011c01900b2003401180b3016e19a40e940238046003402c8019042e193c051828f0bd60342011c00d004619a400c8059016f02dc8b888f0816f193c10b82fe8047003402c80190c9e085c0e98023015e02cc0c780b715e246c434a40b7804621842d181cf022e17ac7d8814b0df61ba4564910d0c16023405b41d3990206aa0c7c167001a016400c8c8122e214bc578896b067209740aacd7d024e3ada080cd3d025a3542071c12d1ad102260e78e6b1c6a041c75c40198d2a016400c800d161a2f142f5864f042e18ec3138acb15ee32ea041c133024a361a00ccbc501c6003402c864f042e189c279815505ca074c0c7801905ce19ac6628baf235a129412e4019801a0b9432782170bd62c34565862709e618e431d866d0202083404480830aae006400f80b30212052c235808c8033085c7d981ab21fe0062106c20d028a080c05b828d0355063e31c8ba10bd62c34565863b031e00fc158866b175e13ac4b642b1961a059c53989d503dd097669e8d2b04ba3482146c40b065906ce6168c55059a2fc2071c11701c6055631d8af281c70a3408b8af480b3038c02c821302aa2c348d881b282ab038c0aa804300b2084c00688f90562017434a863b0c72189c240889d013e1fb411686af1fc10c1602185f7042608d48ab822d0dc90ba631d863e82ab05540f0829504cd0ac6126832916a9099e0008a0c82ab016400680e30bee084c31d8627161a2cb40aa8af283c3099c0f08e6a84673ad42528eb683c3099c0f041e380920bac84a41e183c6330a0eccd011a9e13ec6ab415583c2076201bc0370561016600680e3178a0ba458683090d2a096c2fb82130516034418286430cca059c11981550576399c74f8059199105566aa8d2b1a5e055464f430981c6084c5e2800d0bee2c3418482e900920bac055869501a2198c0734305861639aa174c00d01c62f142fb88f104260ba433282ff9f624602174c0e3001a2bc41c685f702ce08d402182e88563333469e81311d6d08ce158823305760c12174c1e105d20bfc15d8e6a81c7038c195c95506490c9e45a80db01a90c1673383051d3d0c960008a7086173a1c75e8155199903467d880d085df17cc767420d86d6375a071c0e315e645c457840e3839e2c34071820d06620ac67358e8706163af2106cb5516a622c48d840e381c6320457940e3864e0ca408b80e320da050445941d39d6e300473f41cf856239ac8a18eb881c7038c1778117065200343358ecc822f08340e78e6a81c70ca419381672202074c055805d17d600fc07190b70d2a045c31c84171789074e10688e11c3d06e60e981b88507184c7a641d783ae3ae47548283199900c66668d7d1d6a00c475c41f9848e33320e3c1c703f2333213ecff104f909a613488a284b33fc4381825883df25ac8d8896c810f021c5e2415b83de056a170c0af05c2158a068c62b0df5016602c80d0861309341844323849a0c365e2868116a50c261948b5283f307e475b430788e64304311426f8002242202fc05f0fe90936126830884d31b6436d847f031d099e137826904ce33820ecce6b03b2330a006c001001909ae3aa88f883c309ac13381e084d733341358ea8841b073c1068e3485ff34ac6a4826b193d0bce2a485530f3d0ba67338e9304d6332216fc5a30086430c0c742db8aa636847c38bd48533000451742819ebe2f4213ec6e50aa6028213dcaf30e022bc213ccfa7220d09de5cf84e9177106ce10981b284e709cc771847519b909ce237847119c1098667a8d711b12041c6b6425f848a390c1af8da2848b0d741ba8dba847b08f472c8cb90506392211ec23d04ee09e4670423d9dae09ec66b42339aaa34ac1858d2e83bf149c22341b38d9241fc36f8fa70c2e22f2083c6030bba187488d8ef280ff1c3412c403d88762f02006c697020e003475d807f0d263adc81081df0ce61a0433f8755007a153c79486310c72186c22881bb04663ad40f984a3113a29442388ccc807b1a4c006810720423adc75d81b3007a090c80c8c431d6a128c52f403d83661a4c006810703be1a048108eb71d7622b42de8e3521a2) (ReplayFast.packedGroup 6 0x17400b800d047e01ac4b58b53178a008c33f88a70a5e038c04b82771d6e3a6417e8d8680d7006401c828900ba0a1411f80170456008c7af896c8073071c00b803912d500f62dd80a4807300e400c800d002e01740489171038e028c10a8931128a06e4327808b074e08f430685eb0536090410e84f30c1201ac24e86db0b9100e600b803900320174048861104aa01b41768017001a1a2c7f881c71b4200f44a089570502229c0fc808908ea081c709409180ba005c00680910a5e02b40dc80bf038e250a05fc00d015a028c00c8215017e41fc32586e90b321a5205fc05d001a024429780ad0372005c0e38944815b005c01c80190c220034324809100ba005c10a868b163a029c87c822a8123005c0ad896b12aa056c02e80170032085400686490c2225ac4a0868b163a029c01e80ad02ce099488085f7203e19b424f8090815b056c00b896b007a1b240068b1d0d1600643088649042a1fb402c8297001a005c3358b1d00ba25044b58019042a0b8c62180bf01121d6c8408956807b003458e868b00321844324805d002e0b6c5d0803d0e0a33340b98eb8807b2e8400c8215001a19ac11687ed175e016401e8c9101a102460fc808904b60c1c3ad408981123ae202ec05d02b901ee2fb82eb0cd9017602e80170032024403d806101aa403c05640d580c23fc42ab870d04ad02b6006801900f60184048801700ba02b40518305116a193c10a80a1017f0bbc52e40ad80c20c5418d8ff1201e08c445a409b975e310c0c784250201024602e8017003201ec34a86df050a092410a8315163a1c1c45a908d1f36026a042c03d174101ee02e8695002e1a040e3896c80bb005c00c800d0d1601744b581c7068608245e2405d801a1a2c051805d0bd600643068017042a18e403d806101420d0c17488a3008600fc45a864f0622174c351895a80f700340e38019042a1a2c05191b1002e25b202ec01700320a2431d8039838e25aa018c05d1999005e01c869500f600e458e803100320854006860d0bd60904110807b001a00e400b852f03722d5203dcc81016d00e60068031002e0e3400c86110d1600e40a9823d15e2003434580310032184401c8153029a0bb47f8807b114e080a03dc00d002e00c400c86110072054c345838d047a2bca01cc2f9061a006418f83150d02003434586110c922c740188017071a0854579823d00c200fc18d91570d9a40f436e85d30d460f6200bc07b0062006400b80910d29005e03d80a30062006410a800d007231c404280170ff20c4445a823500860522052c5c30cd9005e2dd85f704ae22d400b81d2810b01ec00c800d0cd2028c10a80390cca3ec437d8ac90c1a1a5201cc07b0d2a02140b3807b0146006410a800d0c1a17ac0a4814b00c212041a188b5036600e43278609178a19b431c90e908d602346058202810b01ec051803100320854006866b178a2bcc5d7822d1f362e840528c3103ae1b943f885d90a9200f40428eb4814b00345e2807b0146006410a822d1f362e843358baf00622bcc33286690c1a1fb40a4813b198a00f40c78ed304e239543f8889d0aae0eda048c60d02e1022e32782e30bee0b02042cee304ea395203dc031003200343088b1d0d16052403081530d020c5445a8305178900c6018832a80bb332415b8cb8806300343458031052e024402e8681047e229c04281548063003400c805d0b461a2c3088649163a096c09082150bee0a1403d80fb0ff22b240a4814d0446029c27a87e10cda0c3424f84bb1e9e1d6c01881eb048e080c0cf80bf0113362417e8e9a80bb003434580190c22192458e821501123c945e280a720d20bbc5658fa70dca30c403d86e70d461ab426e85d50a520a5c2be805d223d0226006868b003218443248b1d042a0be418a830d014e01ec14b88b5010b051c136407b850a43e40a4405d82fa056200cc00d003202dc340867f00ba01ec04580850cd2199c4474085816e006433f868100f6022c166800d0d1601740428a850112073c29787550ff212341588ad081170064006868b0112073c05b868100f614bc1268ad1051a022605b8019001a01ec02e87550cf2168c32482130bee012417580fb159219b427a84bd015901ee02e80b7003219fc340808900f622d4154800d003201ec34581cf00460a3c045407b801a006405b867f00ba1a0410987550bee01ec3248fb104a501ee05b8019042600342fb80fb09ea19243aa8fb10112010c02e8681004601ec11a82df05c609344a1407b801a006401180b7042617dc33c87550112010c02e86810c9201ec11c80a712d5022600680190d1600dc0f080890522022e02e892c8113003400c805d016e1d5433f86810c92084c2fb8fb104a600342fb80190d16078401b805d016e1a04324808b124e093417182c080f70b8c126894080bb02dc00c8681001a1a2c03d820d00ba0e342978141039e035202ec20d016e006433f8681011201740a280a5023e22d2052c00d00f6083405b80190eaa1a2c044805d060a05141288af08113083403d80b7001a00643458237116a073c04481d3002e003c5789157200502260068019046e22d410b868b039e083403d8121016e1d5433c86810c920ad4334866b0fda0c0c5688af11f620b9c02c800101120984425829d05f602946954237841a01ec05b800d00321d5433c868b0c92)) (q (ReplayFast.packedGroup 6 0x38e0138db900363204051808501121bb41f289fb13ea27b41dc907f09ce0cd41fe80f10cde087c88740c78dda29044f78a3b0d9206240cc80c589223082056ca3913e6296c51483b9066a3dd2051c085004e006c0448f5f0dda0f9452289f1149a470c40883cb144a0cd4076907f0cde1b242a7858b107a20fc6dc8fd5148e1a9c01d849109ce41c482c8c770a3629243e287f70a2e158407184fc81133d7c1c391b511aa3bdc4c28a41149a16440c38bdd015900ae21d8585018d006e00d902d00563c8c044402b804e36e400d80c503ba02147af83f719023b2c0cc811b1ad6059c1e6802a806329341df8a0e803703ec01380851b72007401881ff2042028c044854f0d9246cc7ff80d90c76006c0098841109a21244188817013e10ec272807719d9028e013872f011302240138db9018a077401383e51ebe0fdc05189848113320401340318202009c6dc801d018a077404286ed07ee320410080e50236154401891b320fe3ffc345821710022104424808910650406013872f0063009c6dc80c501f602147af83f719023b2c018891714ce1ec42739028818b031481680c513f6075401340c5818a07f4416882f004e1f5406281fd13f5031601380c50a9e46d4417882d1ffd03164fd808507ee03940138f5f01f607ec48b8a1f130a2934062833b078234ea07dc027010a211442387d5010a297a071c4a90df103561c887b081a3028467640cd8a021fa4887407581aa06fc03a897a804f000401340b19dfa324434b407181c625dc1dc8978804f020c2a78027010a29842c5885910b60f942f2844d2042261c4fe8a6f030a150446c8a11079201c4527876f14b2064c03b80fb035229a439a81b50f2a1fbc51940718a821b347ce86e114b2064c353807709fa1ce43e7404f879201dc07d402d805a0592017c53f005d009e48c8027019a261c041896513fa0344534876f010a408453781930a9e3e242b4856714b2013c52180b10d52293c3e887c5023a402c5e980eb219e28ca027c4eb2042020c2a7808500e2419c02740d189ce03bc3b7810080e3228c0c880710726389a058cafd01a202c2027c3f701ca059c0628d591aba0f2c027909b18860e6a068c54f0b3e1b340c887d301a1040652c87cb0f821d44393900b2152293c3e98a1081f7150c5ff8f54804f009c48c40bf99d240fc77540718d9a1b9437080358c321a9c1c74027833e020c07d8035148602fc2c88a6f21b6187c5278071004e284205fd03b010500d604180cd033e03ec1fb8167018a0cec0cf80cd0106069c3b78a4f14b2032c0c383c10a8600d405f40fb840240b2013c6cd0a9e401437286e107a218dc87191850b22009a071c3c1078a28d206ac19f00e206fa068c4050c6503360428a60818f11743d240bf80e631e2052c54300e613ac80a4085a14e3c0c2a7808500022612042c0851e06153c88581fd20420294056800114820a8c4fd40a5810a0fdc05240ad855a29b2052cf030a9e149c290910b03fa164c1f280971ebe1bb42d9905b079e0ebc051c001143e27ec5268a3114ce026e1e08136812f3c0c048c54f0105022e1568a74811313a40778d9119ee0b246bc40859e520212043c3c1030e0a82042c08322163c0c100852720b9020e0008a7480ff1644286406d800227da035c0011209019e000890e80c304bc09a8d5880bb32b41498d0c80ab29044c28161023100d67cb81a88063245c50f8a5f0a02299a017c585041d008e7608d3f0262333a00cc12d0266326200bc13119e1003600c801700ce008c14f8035005e006400b802300ce0854189831d001a22d402a8141104a06dc5f5855500622f1463890eb0a72312a018c141036e0854412803f00aa00c40c882691fe100c60a081b70e063d32006c019002e008c017831d001a00c4638828321d500c62fb84290cca010c61c8067042a2f1447c9157076d00be00c801700460a7c03380350032005c011829f042a0034189831d00ba0e340178209178a09ec47c823d0c722e84035806102ce00c403a81ee80c3003400b8019063a0174011838d005e0a7c104827b178a08f431c8ba10cd6070c030406b978a08f431c8ba102860c9c0e185e902d901760178019002e008c14f8209062622d45e286cd063a01747ce8f6517421e7c030c16b02d9017600b802f0032008c14f8209062622d41278bc50d9a23e418e8215001a157433587ed178a04ec04d402f802e006418e8023053e019c01781d704f500d614d869480470c940118019002e019c31d8035050a0964030855300ba05040c6405d801a006400b803500ce008c03085490aa6149c14288b5113619ac425806b0396417402e8eb5085a3b4a035c295002d01760428bae806b18ec34a80350c760a5c00b800d03c6017201ac63b052e41a400682ef0032085401a90f90d2a1abc30880fb11f21b9a030c1a500fd017601a863b052e005c00c81db006e09e40d2895705e600e61398082806b18ec34a863b052e006400b80670046096483481db029e06942a4889310ca30da011c01700320c8401a801700320c8418e8023042a003401c82970bd62c3404340398032085400685f7178a23c43fc4023a2b2005c00c8321050e1a5200bc03900ba006401180cd018e006401c805d0046054c30980610536033400b827c804700e400c82890d2a00e400c82850512) (ReplayFast.packedGroup 6 0x32c52c8193017d04b600089188247006481d8569229a408481681fb1e52153c5f180011b72085c26f8f0709ba195429a891901b200044c38a6114de032c52c81930bbe13ac5218ced014e028205fc4eb017d011681d856920423ca4849863908c231cc601822301be011200ccdb90105005e00b8cd10246006465140c38d06030c0954085825a3b1a00bc085002d033e0998153019e32d20a9c2cf05a632e2099ccd3197a0b2c671412d85b238e2067c2d91999030e08280c3135604b43278683019e17ac86f412d80363d440a991db00963fd2067c0cf03e61a4a088c64f0bd607ca001c42b1a9a3b7472980031dbd030e3418133020a04444d582af025a030c0f991a8826b357c1698d42826717dc0fa40c3842e1b0c2c981f7092614ac23385f70982071402880c2825b085c0248c250366164c0da81c10f3e070a095c4e1033a137a00cc9ad0031041e7618d3f1c6e041c736409f88da027a001c133094a082c3ac80010e36000a091c12d024e3272042c12b0245005e8a88135002d01b600d806d0109028e8da80a282e3000448a40ad83a21a52036c06d0036028c7af80ac80db01b4051c001014501b602a8001003601b453586ed02e20f9440890db0532260c444917f14ca2834198877080db01b43768fc3002615240e9423d8002261a0dec64f03e505c6036801b02e100ae265802b0f721bcc0de41d3879600ec0e94123935a45440918d4283eb17c43484181a35207d20b3c2b50301007600e816682a70ad40a941138226059a010c02102cd03060608166826f04dc0b3403d856a00f211cc2b50851002e15a800a82df05bc0b341198232059a0f1c1e302cd06ae15a81aa845308a40b340d381a6059a11bc41b02cd066e15a819a846b0ad45104011856a0042118c2b5160d076e0ed8166845f0ad47b6422d856a44e2115c2b50cad089e3ae8166844b0ad41a24223856a15c20fac2b503e9088615a87e0843f0ad4799421d85d6059a107c22502cd0836153816684130aac0b34207854a059a101c2b5046907e6332816683e70ad433640e7856a039a0f7c2b505650766334816681af035c0b340db81b6059a08fc11f02cd056e1b28e3082ab20640aa8bf303b20aec6d684fb1d2d05560aa815b101505867738e57059e3ada00ec01d02c1044e00e8112823f007408f40c1803a03020f5c01d03e5071600e81c483cb00741db40a7803a029a074c01d01d1024e00e80928077007401d40c3803a030a0f1c01d0459078600e8aca83b700743f641d7803a447a07ac01d01e9075600e86e681f3007407c41d3803a3f520e8c01d2361073e00e918c838f007488641c3803a3c020e0c01d088906e600e8fa4836f007484f41b5803a17120cac01d032906ce00e8f44834b00743f3419f803a3ffa0cbc01d1f51064600e887e831f0074564417f803a3c7a0bcc01d0ba500a600e802882e705cc72c81d11d7105ce0b982cb05b23b220b9ce6305a638ea0b2c2b9196503161bf8e34817b0f0c58b40258be645da009c2ff0026009405e81790036084c10c816500022c8c40b40bd800206340b2817f10021bb400d817303f620b4062883d031e05ac1f486c9017a16cc19a8836831f085c10c81c107c105fe0ff81739e62006c1098025002608640bf817306cd06360008858823b047412f417b842e084c61e88b282e717442e086c082e3000451f401d84d600746dc800110b505b62378cea818b1b54062416b800221520b2c0011075058610b90ee82bb0574092812d1a9505766c1813319e5056e15c8cfb09f634ca0aac2d1058a36a427d8e8882a73d447a982c6823b313c08e837106b6367a09fc13f032e03c44fa414f93121b92089cf1d1e8a00a41ee83570225008601080130426085c61e80e10cd60bc20a6c6f719dd052e25f852f098104ee16a8eb6823f0bdc17a822f1eb10106021804101c903063f680c1023d04de5f382f682630124070411f844e174a083c263020d01c6000807080571394015411d86de0912060c6f1018104660368c3a821f01b450b4101828e043a07dc00120cd0166363805881cb01b41ce40e380da0e62066c06d072d032625d81c2818f01b42134031800200c2062c19117e901b600d806d016d02b60008a4a8147006c5394089800227f2042c00113f101b602a8001010a006c1f2885110a61f9c8da8c8122e23d7c4c189f9145e19fc525832f00da2992042c01b07ee2872036c3c11ee90156000801b14e1009e27380cc80370004044801b004e02141f28f5f02721bb46dc8f231902408402a854f0d92470c83f903b1fbe0fec33785830d4e028c056806d0312031406383bd20aa28b45318f75092203cc0f2833120b21d34505841514a5031e0c486ed12fe25d4038849101e607947ba90590e9a0cc427287bd12e605ec4bd40c591a61d1c4be406d80da436c4b840ad8dda28e44f78a3d1476288c4bb80710312124407981e51eea150482c8749066213943128a03182628da051c9f1146a25e43a38a4880ab05f47af8ef700aa29b2044c01b004e02141f28f5f0112028c48b890b238620441e5826f120a24341ff83b90d92153c40088031b723f5448986a70076247c3a388ff211a02a47ba40a381460214013801b01121bb41f28db9190202b406380e303320624062840317a604743c880c8818b28c451586c90189)))) (q (q (ReplayFast.packedGroup 6 0x6c2e381290a161a5c5438631019600ea005c00b045e08b436f400b8016153c31d814f0bf641a20abc2230d2504be3278063025d054e35f854f029d04a600d80e4824700f40f9818f0ce61bea08ec11d19d23bac2398eee823b047467384751dd90476238816c81db3a2c1628d4281af0e240ab405d80ba1afc0a98f2b0eca247a066c00114d902f606b8122805f000419e8a07140a282c504858b005d02a60008a5e81430a14180408582c2021416982cb1cc102660948d4280ef1a5c121869280d30fc4015406780d2054c033800100ee06fa01dc03b019a00aa049c6cd03cd024602180a10132153412e406b80c60032030c55703c900ee08e8c4e802b00ec0ac881101da02440318db90d92153c00d91b5002a02a4035811b017a0574846809311be18e42d7865300c1024e48f80d900ce361421d8001122100ee0ac8013012600ea054c01b01da056440891b51b72005408d809100d605746b186c9017a42341378f5f0056247c0b18913121a02a43b8415d8002066205ec02b0036054c810820102fa09fc48f401582b2153c4088db90d92006c791902102fa05743c38f5f236a00ac05e9003189e0054298919e82bb153c7ef91710ce619e446380ca81db1b242a7801b0dda45c433c867307d200ac07a8f890ada141c0cb8191235d024609080ed07d200ac8da809081db000436490c30a9e018c01d80d9024236e400d91b5102203b408d8d8515862242048c063003640b410081a5042e02440104159a18600ec2a7801b02b206948018213042e05a441c415981aa067a01dc0630d9216442f6900911ae004c01d4153800223fa0a6c001122d052e2c587ac827f0a1c112413780022602099c64903e504be17781f282533adc16b8e38824f3a641198eb6824b01d41658165196903960728373005501362fb804d0405047e0ba8ab301e22a4208ac1671835043e3278600816702cc0d5410d80c6476a015c001147e000408a890b021e1bb408689ef1e4636e40318977204228ec51c8185147a161424885411482459483f854f144619bc079911700561d243a68a370c4a1ef431c88df09a61a9c22d84fd0872120a08ac10f000228fc08a810f000236e40318a3b14721244000810d13de03bc08786ed14821b247af9059031228d208acdb900c628ec2738a38821f0004521410d8002290c8da8a4081eb174409940ed824204fa016c35f005903a60a1864c81ab043c00940cb84321a8c0bc40bb8b7e07aa017c4e7087600bc097812901aa1efa04dc0bb227900be1258125005d025e0ed811e8123170410985cd03e60b1a03aca1b196901a6090800100e901960008a5680c7025c0318f030a4e164c03240638036164c2d3902100c616b478185511e5200044c289fb07da36e40008a6719023d7c518809b1499019682e80be80c70e043cf822680c3121c241806317ad014e46686f5029901460ae8d3b1af6049c7574045832e1b7a019c5690f1d008e2928acc80070244019800301860114059805300a20454034904903de01940e58c05188a032c6dc80b10036085c09b85f1040a31f4030802308320f4c07483b2812300cc34b4061800236e448c40238002008c19a8061144e467451440338186000c059804500a6014408a8069209207bc0e58c45110202440198569017f3e2410d8fb4812300046dc868b05221ddc50840538196000c05980c30b26124c11481ab20250146076809100a2408477e80cb0006085c79180bf028a006481d86310c4e03d42b4856d021a193c440868b03b6136c29b805302fa04ce0cb810280a7014c07c811386ae0562086d03b0ace18c410b80f50a9e032c0018db90036167c2d486930caa13640f5853b030600044c38a6f232e290a083c00114c103b60618003016606ac0c04091a042024206dc1b3036d024606180030166024411181ab0d19024604888810d2d024606d80cb008a000c059821704120244566801b0b5236e42cf814503fe020c81d81e30d2a159c2b5856d0dba19ec26c81970a7622ec0128053032a0c5a048cdb90121036e02880cb0006030c06d8f350166006c0d58f5081b7014479a80cb003616a48108c9080a3000c07f80cb0166011406182170ffe07bc0288145206101463ff854d1b72006c6018c7d0bde071c31480db00a216a434591d081b7044c08684188197000c02280c3100e032c2a6846118fa012c80c9131191e050c79840cb8186000c02288070196164c249814b0096036c17080ed101a0802076c003008a030c24981cb0b26052c6dc80b10002167c7988acf08ae148414883d7015237fa06dc14301b6088c5f240cb8006030c02280b31d1a050c05fcdb9205a020a001c0c3000608ac78384dd0a4a14d46dc8001003628cc19783ed14ea3ca481080d914de064c75a4003808a030c6dc80b10006020a058c001017e28ca001d03b0ad2032c23090211e5202c481684690a6a01140618db9003603b4099825b0fa618ec3f58419189a22042978003020d04ce0008a33130e284453783c90662064c75640ed9e5200040ff908d015202245198a611232296407684eb1afd048e10785a8819713742b4903b003102fe2008088808b2f8c0618db9003240b479481fb2042048c0f68045025a02fc00084231466261c5308a6f0196296481183fd1ffa069c52740bfa0423ca40008a6114de) (q (ReplayFast.packedGroup 6 0x7640868147159a039c29285d4803f016c00f81d900c64084639884b004e167c10988810d2a19ec0ed84f500a215446de8f89035e06c4047860f011a1b1c00c408f8ada15a40218213163213742348113005101460219021025a024482f885f00a2054c2e48070803f007c031808782661a5200fc6950be617dc041400f8c9e07bc059800f003e0422041c1bf04622c2400c40279e4636e400080270105020603181f31101016e00181be806740b400c4021804205040a38acd00663ed2010d02100c631cc08681f921be1a5433d805b1b7a03740108101047e021c0bc803b01260d34892405ba042018c63991b88037006c018c48700c9009e3b78015204229bc0318a610a9e3e244c38859000640b40328193004e2f8c48c807309d61f64015803103da0702018c54f1f1215a48a6902100c604ac26e86750a6a029c06c80d0804f0054810854f1f1215b42b58569205a000c100803d1832031c0154019864a009c00c80a2804f0004538800114ea016c018866f012a00045188027080203cc03180a9221e1f043a8913d130a3c8c48b8bd31ebe293202dd021019a00c43378095000228c4013840101e6077426480630152124427384e5122e0194791854d130a06142a0913d0e961d3439a87bd00b6134c22d848517da14c47dc4031812a0004518802701e6018c0549021092203342c2803100ca117427280f7087614fc3dc87bb0f661eac2558c1708ed00c603180a9012a0004518802701e6169c2b586fb18d61b1436786d3149a402c3a4874b0f661e340408c5b005e00c47a34081892202540008a31004e03cc0ee84c902d6245c08d84e71266069c0ed86f71b21009e00089fb004e19bc0c58a74804f0c9400089fb0102031403180a9012a00045188a75206202d480681fb03fa29340668985122e0ff40c390db0a820f0419a80f10056443c01387bb0f821cd43b9808f03520c3c017806f047618f40b740c580c602a400084e709ca245c8cd80648103020453a40b58102169c2b58f5c8147000453340958002320453a4087852e06c40714081a36a00045388001010236e4533408182720194000891709d20e1c4c28c811ebe05445188a4d01d60cd40434065812a0204032409580022962040c01503e101a631d885f052d016e037809503520f24017c02f04cd01660d28056805f00040174055830e2372017ca11002a283a012c18902da11c40d5401b83a2070c23a81250071004e0178013004a057400d89aa804b084400dc06900d5004e02a86270c6218e40178013004a028c0df864f09e607840bc80590b3e153c061902d20421b8400d817d101e06b48524059826a032a012c001004a016402b8a1080b3015402b805b00b2041a02dc63900ae296202cc0550c72009402b805901ba02dc310812c80b3015c015805b089a40842f2803c80ab0154009869703c6079c02b8a7300560fcc06586970026078c0f34025804a032c005854f0c76037c810814e804b01a431d8695005e18ec040801303c642340ec802b143201640be80b5085603146ce802502b502d61b1837b06fa10ac6db80251b5d0206017815d00d226aa017c05b005e015400980810c76057c0e786c70f0d020601780550102074c06986de810301544d5406783a6034c36e402f80aa076402d854f00ce00bc44e814e80cf016c2a780550026078c10885910b4e1e1c040402f826a016c02a821d005e179401b812c805f04d409b805b00aa0844621913f00ae00ac01e854f089a02d40968067005e05b209bc05500b6004c0f18786826b0fa4015405b80ae00ac06583f314e50156005805480af00ac00a83e9019500b60cc814d02da06840d585c7005a07ac09b402d833205340b681a10302050c09d818900ae016c238812921f20e341c5825b031e00040164079826a01e409441f18002295202ac02b07e2032a01cc0550071006e02a801a817b015405e403b80aa00ea03ac05500e9049602a8124824f0154093405380aa014a067c055019d025e02a809682ab01540aa408580aa0212010c055004105ce02a8172818b0154062417b80aa05ea01bc055006d07ae02a8bf281a7015406941d380aa08da0e8c055057d072e02a824c839301548ca41c780aa3faa0e2c0550a0d070e02a8e2c8383015489141bf80aa22d20bfc05502fd06d602a8d4e8367015474b41ab80aa3ad20d3c0551b0d067e02a8e54833b015465c419980aa36ca0cac05507bd063e02a8ea68313015475b418380aa327a0c0c0551bf905d602a8ed482db0154666416980aa0f820b2c0551d31058e02a8cc8829b0154754413b80aa35f209ac055026a04ec6a8413585ba04d203ccec705a2357a016c02d084201e2096c12d002a053208bc055022d058603591da82bb015441c400d80aa4084006404b8096039a094c0551d7610b476c40e580c6043a035c05500d5026602a913700aa026416582d11a49038e02a80e48197015400640a380aa16f2036c1f100ab01b40518054819318c48bb81c8808f065c1a680e2807b000453789870546022200dc6a30075002e00580630026006c0238167007a032c2fa81790c9e22d422c900d0191032e031804702ce002c00d80cb116a04a4810915e8253018c3bc8235025104be0318010819704bc023c00b003620e42de8159008e012c0654159815e018c07340cb8016) (ReplayFast.packedGroup 6 0x1a421d804f005d003e02b808880130074012802d1096009a002c04b003200140bd8013001e189c01a86310c76007c349800903f2193c03181be801300740098061032e05e40208047013e0114004401f8c4e05ec33b868b032e0144036400f80261a5436f86770cfa065a002c04b02f600640248013003e003c036811903c6001434580590dc9003e0088019009605ec009801f00b60834007401f803a012c0bd801900a6007c008805f0006041c2728006800b00fc0bd81e3037e0ca4004804318720284385802922ae0014016808d00b9014e34080ac803f007400f8099008a01e2028c31506320b0a016c025005900fe008805300ce014400c805f1e523e2c01f4051842e408402840538bea431a028c15d08b206fa01dc1cd007617e42c885451e62014c56081b100a1019e008801d040900060008a6e80cb0004519405b8b7616fc04b402989ee15d42bc805b0051018e2fb823880bf004c2a780350d2e1a54324867d032e1b74584805f03c1009e013803880bf17d401b40338066004202ec05f013d01662a78010805b00b402c405b840e02e202cc027006d015e00a801880a30484421404d8242046a005c1fd0015012e0a3800a8093051400540478ba2011a022c10f110100fe2368450807711b422940398916019201bc48300c900d631c8064805b18b4032402788c60192012c55300c9008e0008a4e8043024c01a90e0803f049c07682d1057234d200ec0630021006e0ff800a802f1cd423c90650345004619280b70022015c7b380d522e219e436480570ce603d40c88044802302dc17f8058801f153c0f2400d87da007400d800f001a1162007c0230036007406580630006004400b868b1e464084796800f009204fc0108bcf005a066c0e58329000210b40dd8174801f032c00d801700c617ac0138065037a009400781d1003e11c415b819e804f007406580230036408403180111e463cb489f811501c5008e0b0801c803700740b0806b0d260074011815d0036088408b8027204a00ba013c0af0095008e00d801d0042435c10f4021802e4094112401b82520074032801b00923cd401282bd0196056400f81628037019400e80cf010a006c23a807d02e5006e06781290036009200fc1b308e2059200ec01f00da00740ab8148803f01ac010801f037e17dc00e817b02ce032c8108f23040a008c03286390c7a077c35d804d024605540454023824e0094011847103060aec0b14023836a0aec0d94021803e06fc2fb8087002e007c0df84b701960084810879e803f007c00e814904461a52010c5a70195007e0358110803b00dc005401b810a0b3c238819e802f121c01c8064801704b40b84007800229a2001c0030016001c0ae400b8016001c001806c8017018c00b8591188615a400590451d9a31f2005c0170ad2018c024800b219e042c08280e08017018c5e780490426006c00e819b028603e481680170ad245342b680071116002c03b401d8036018c5e780170ad2137c33a8be3229a15b42b58213000e36e400e86968037018c5e7804923b60384055801a803b17c4010401b802e15a426e85350a4a137c33a914d0426001c34b85f102f2006431d80bb00cd005e00b80070d2d005e81d80630b4e007400f849b003604b4011828b0262005a011c5f10c82090c30584e08037007400f84990afa15ec03185a7003617c481d82131b722f8c5938641051605245e78021804605e200fd03909b900762d385f12076084c0038063003a19d412180fd1f6a007c07f814300da088c05e80da803f00747c485511f6a018c33d86750be2167c07e8213040207a40dc401d800e1a4a00dc0072351002e109817f06ae0302003c007004200ea003c0070d1604ac00581050186006c00e81ed00c6009c0df80e9007615a400f84da8077001c345812b0036002c082801d03da02fa013c0070d1604ac0058105003600740f680bf0016030c810856b0ada009c06b8168804f001c345856909b6006c095801d03da002c082801fa0f60802007c075024a067415b81628017006400e80070d16006c09581ed1b721064810903b0ad215ac2b684db038a14dc005800f018d002e366854f0c4e18ec2cf800b019217240ed400f800e1a2c26d8535229a17ac061864f032e003a00ec03f003d003e007810300390086003868b0ad2136c234801b23a204ac8108145004e00840d88f8480430a2c01080e2804f001c345812b00c63b3400d81450ad2136c23491d1013a010c02d40218c760a2c793803a803f001c3458f890a4a136c2be857b0006065200dcacd1f6a149426a4007a1be007c34a80510ad2006c0109153052e001a00dc0510ada15ac00f90df004e006c34a867b0c92018c2fb808100f605e48108db9004605fc4b28be3080e0d4406b812d0056005c03881ed205a0172028d03b0031009e10a82130041006e34a867b0c92018c00f8c032042324401380511f1214940e381db02f208c42fb801a80a315b42b580270d2a19ec86f81c50382076c0ea852f01ca020a013c027007f000c0e040278d2a19247da8f890a4a14a4013803f1ec2137201fc5d10b7e018c07e81e9036d009e031801f180640846488065023a437c6dc80b0804705a40ca8355083100863bb8291005d007e00f80270042084c10e838d021a04bc0eb814700461752013c03f00c6))) (q (q (ReplayFast.packedGroup 3 0x212c3464009803a00140088015020e000c00384e70a9e01cc00680010b2200240158013078a019400b80f10015002600e8011000a1adc3c1877920d205dc004803a801b007400280730022000c00a800708ba041c05287af00421c3c02a802280171c8409e4009803a1da2002c033003a004400d800b0006003c00c80150a9e041c11e8007000a019407980090162026c36680350dc9002600e80110036002c007800300320054003800500ca03cc81d856d204208f408380fb0832026c01a86970d2a00240e48688800b0074008800b0032005400d9021007a00ac000800f047a06140018007020e0634002805f001a) (ReplayFast.packedGroup 2 0x10ec29f814a801700740088015001208f408380050006001c273818d006a017c4b28ff1009a047c05884191b1d002600e8011002a041c0028003000e139c248818d0a9e002401a805f2042019400080f10a82002c3e087b70e4e052c09e843900de00c2005c01d000a139c2488c85099e116c3378039006e)) (q (ReplayFast.packedGroup 1 0x3ac07791830111000600e800b00220054004823d020e0014001800709ce124407b800d00023cc403f81fb0056004c1f48065009a0cd409d400d8f6e) (ReplayFast.packedGroup 0 0x3200440018005002a001c004823d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24310 : (runProg 6 (evenMask 217) (s24310,get4 s24310 0) p24310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h32 h62 h64 h78 h88 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s24310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5074 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u32 Z1580 32),(R Z6132 u92 92),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2576 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z167,Z4280,Z167,Z167⟩,⟨Z1008,(R Z5205 u60 60),Z1008,Z1008⟩,⟨Z1879,Z6584,Z1879,Z1879⟩,⟨(R u120 Z2822 120),Z7534,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z334,(R Z4748 u60 60),Z334,Z334⟩,⟨Z1153,(R Z5426 u48 48),Z1153,Z1153⟩,⟨Z2178,Z6908,Z2178,Z2178⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z511 u78 78),(R Z4915 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R Z5684 u60 60),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R Z7128 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R Z5101 u63 63) u78 78),Z906,Z906⟩,⟨(R u32 Z1630 32),(R (R Z6256 u16 16) u92 92),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2652 u60 60),(R Z7405 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z192,(R Z4350 u48 48),Z192,Z192⟩,⟨(R Z1067 u29 29),(R Z5253 u48 48),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1950,(R Z6725 u104 104),Z1950,Z1950⟩,⟨(R u113 Z2924 113),Z7603,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,(R Z4781 u60 60),Z353,Z353⟩,⟨Z1193,(R Z5487 u63 63),Z1193,Z1193⟩,⟨(R u107 Z2226 107),Z6937,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3394⟩,⟨⟨Z579,Z4940,Z579,Z579⟩,⟨Z1362,(R (R Z5810 u48 48) u63 63),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4154 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z5124 u60 60) u78 78),Z958,Z958⟩,⟨Z1756,Z6392,Z1756,Z1756⟩,⟨Z2678,(R Z7434 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z261,Z4488,Z261,Z261⟩,⟨Z1101,Z5313,Z1101,Z1101⟩,⟨(R Z1991 u104 104),(R Z6796 u92 92),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2997 u126 126),(R (R Z7661 u88 88) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z380,(R Z4821 u48 48),Z380,Z380⟩,⟨Z1254,(R Z5561 u48 48),Z1254,Z1254⟩,⟨(R u43 Z2246 43),(R Z6975 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3455⟩,⟨⟨Z618,(R Z4986 u48 48),Z618,Z618⟩,⟨(R u32 Z1419 32),(R (R Z5856 u48 48) u63 63),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2510 113),(R Z7249 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4200,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5171 u63 63) u78 78),Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z6476 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2757 u56 56),(R Z7475 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4672 u63 63),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,(R Z5385 u48 48),Z1127,Z1127⟩,⟨(R Z2047 u104 104),Z6851,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7776 u104 104),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z475,Z4883,Z475,Z475⟩,⟨Z1311,(R Z5597 u63 63),Z1311,Z1311⟩,⟨(R u45 Z2311 45),(R Z7043 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3501⟩,⟨⟨(R Z747 u16 16),(R Z5042 u48 48),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1517 93),Z6016,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2528 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3996,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5081 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u93 Z1611 93),Z6152,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2603 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z4314,Z178,Z178⟩,⟨Z1025,(R Z5219 u60 60),Z1025,Z1025⟩,⟨Z1887,Z6620,Z1887,Z1887⟩,⟨Z2839,(R Z7571 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z341,(R Z4754 u78 78),Z341,Z341⟩,⟨Z1160,Z5435,Z1160,Z1160⟩,⟨Z2202,(R (R Z6920 u16 16) u88 88),Z2202,Z2202⟩,Z3327⟩,⟨⟨(R u43 Z531 43),Z4922,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1341,(R Z5690 u60 60),Z1341,Z1341⟩,⟨(R u45 Z2336 45),Z7140,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4118 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z5107 u78 78),Z923,Z923⟩,⟨(R u64 (R u32 Z1638 32) 64),(R Z6304 u88 88),(R u64 (R u32 Z1638 32) 64),(R u64 (R u32 Z1638 32) 64)⟩,⟨(R u120 Z2660 120),Z7415,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4368 u63 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),Z5286,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z6766 u16 16),Z1962,Z1962⟩,⟨(R u62 Z2965 62),(R (R Z7643 u88 88) u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z359,Z4786,Z359,Z359⟩,⟨(R Z1197 u88 88),(R Z5493 u63 63),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u107 Z2230 107),(R Z6949 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3412⟩,⟨⟨(R Z590 u16 16),Z4952,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1385,(R Z5825 u60 60),Z1385,Z1385⟩,⟨(R Z2483 u104 104),(R Z7215 u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,(R Z5132 u78 78),Z968,Z968⟩,⟨Z1771,Z6420,Z1771,Z1771⟩,⟨(R u113 Z2708 113),(R Z7444 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z268,(R Z4504 u60 60),Z268,Z268⟩,⟨Z1105,Z5321,Z1105,Z1105⟩,⟨Z1996,Z6809,Z1996,Z1996⟩,⟨(R u107 Z3031 107),(R Z7678 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4835 u60 60),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1279 u29 29),(R Z5569 u60 60),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2271 107),(R Z6992 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3462⟩,⟨⟨(R u109 Z657 109),(R Z4999 u60 60),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1430 32),Z5956,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2515 113),Z7261,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R (R Z5177 u63 63) u78 78),Z996,Z996⟩,⟨(R u107 Z1828 107),(R Z6496 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2773 120),(R (R Z7502 u88 88) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4684 u60 60),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1138,(R Z5398 u48 48),Z1138,Z1138⟩,⟨Z2056,(R Z6857 u104 104),Z2056,Z2056⟩,⟨(R u109 Z3143 109),Z7787,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z484,(R Z4893 u63 63),Z484,Z484⟩,⟨Z1315,(R Z5629 u60 60),Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R Z7059 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3521⟩,⟨⟨Z752,(R (R Z5050 u48 48) u63 63),Z752,Z752⟩,⟨(R u62 (R u32 Z1532 32) 62),Z6044,(R u62 (R u32 Z1532 32) 62),(R u62 (R u32 Z1532 32) 62)⟩,⟨(R u49 Z2532 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5087 u63 63) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1615,(R Z6188 u88 88),Z1615,Z1615⟩,⟨(R u113 Z2614 113),(R Z7362 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z184,Z4334,Z184,Z184⟩,⟨(R Z1038 u88 88),(R Z5234 u63 63),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1892 45),Z6676,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7576 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z345,(R Z4760 u78 78),Z345,Z345⟩,⟨Z1185,(R Z5449 u48 48),Z1185,Z1185⟩,⟨Z2206,(R Z6925 u16 16),Z2206,Z2206⟩,Z3351⟩,⟨⟨(R u107 Z548 107),Z4929,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1351,(R (R Z5699 u48 48) u60 60),Z1351,Z1351⟩,⟨(R u109 Z2356 109),(R Z7159 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4126 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R (R Z5112 u60 60) u78 78),Z930,Z930⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6332,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2665 120),(R Z7423 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4402 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R Z5295 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1969,Z6779,Z1969,Z1969⟩,⟨Z2982,(R (R Z7647 u88 88) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z366,(R Z4798 u63 63),Z366,Z366⟩,⟨(R u32 Z1206 32),(R (R Z5500 u48 48) u60 60),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u107 Z2236 107),Z6963,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3432⟩,⟨⟨Z602,(R Z4965 u63 63),Z602,Z602⟩,⟨(R Z1409 u92 92),(R (R Z5836 u60 60) u63 63),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u48 48) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z5157 u78 78),Z983,Z983⟩,⟨Z1778,Z6444,Z1778,Z1778⟩,⟨(R u113 Z2718 113),(R Z7451 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z273,Z4624,Z273,Z273⟩,⟨Z1109,(R Z5335 u48 48),Z1109,Z1109⟩,⟨Z2021,(R (R Z6823 u88 88) u104 104),Z2021,Z2021⟩,⟨(R u107 Z3041 107),(R Z7733 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4846 u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),(R Z5576 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2275 107),(R Z7003 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5026 u60 60),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5972,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R Z7293 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩⟩,⟨⟨⟨Z158,(R Z4234 u48 48),Z158,Z158⟩,⟨Z1000,(R (R (R Z5184 u48 48) u60 60) u78 78),Z1000,Z1000⟩,⟨Z1850,(R Z6540 u92 92),Z1850,Z1850⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7507 u88 88),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z310,(R (R Z4700 u48 48) u60 60),Z310,Z310⟩,⟨(R Z1143 u88 88),(R (R Z5409 u48 48) u60 60),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6889 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z499,(R Z4904 u78 78),Z499,Z499⟩,⟨Z1319,(R Z5635 u60 60),Z1319,Z1319⟩,⟨(R u109 Z2320 109),Z7086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3542⟩,⟨⟨Z773,(R Z5061 u78 78),Z773,Z773⟩,⟨(R u62 Z1537 62),Z6066,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2552 113),(R Z7327 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5094 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u96 96),(R Z6240 u16 16),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨Z2628,(R Z7370 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z188,Z4342,Z188,Z188⟩,⟨Z1042,(R Z5246 u63 63),Z1042,Z1042⟩,⟨(R u109 Z1930 109),Z6713,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2893,(R Z7599 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z349,(R (R Z4767 u63 63) u78 78),Z349,Z349⟩,⟨Z1189,(R Z5478 u60 60),Z1189,Z1189⟩,⟨(R u43 Z2222 43),(R Z6930 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3375⟩,⟨⟨(R u107 Z557 107),(R Z4934 u60 60),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1355 u92 92),(R Z5802 u48 48),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2382,(R Z7179 u16 16),Z2382,Z2382⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z5119 u78 78),Z934,Z934⟩,⟨Z1731,(R Z6364 u92 92),Z1731,Z1731⟩,⟨(R u120 Z2671 120),(R (R Z7428 u88 88) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z244,(R Z4450 u48 48),Z244,Z244⟩,⟨Z1097,(R Z5302 u63 63),Z1097,Z1097⟩,⟨Z1987,Z6784,Z1987,Z1987⟩,⟨Z2992,(R Z7655 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z375 u16 16),(R Z4812 u63 63),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1213,(R Z5518 u60 60),Z1213,Z1213⟩,⟨(R u107 Z2240 107),Z6969,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3439⟩,⟨⟨(R Z614 u92 92),Z4979,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u32 Z1414 32),(R (R Z5844 u48 48) u60 60),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u49 Z2496 49),(R Z7238 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4186 u63 63) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R Z5164 u63 63) u78 78),Z988,Z988⟩,⟨Z1782,(R Z6464 u88 88),Z1782,Z1782⟩,⟨Z2731,Z7456,Z2731,Z2731⟩⟩,⟨⟨Z286,(R Z4648 u63 63),Z286,Z286⟩,⟨Z1113,(R Z5347 u48 48),Z1113,Z1113⟩,⟨Z2041,(R (R Z6842 u92 92) u104 104),Z2041,Z2041⟩,⟨Z3080,(R Z7737 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z455,(R Z4875 u63 63),Z455,Z455⟩,⟨Z1307,Z5590,Z1307,Z1307⟩,⟨Z2294,(R Z7010 u104 104),Z2294,Z2294⟩,Z3495⟩,⟨⟨(R Z695 u16 16),(R Z5035 u63 63),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1513 93),(R Z5992 u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2524 49),(R Z7299 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793⟩⟩,⟨⟨⟨Z163,(R Z4250 u63 63),Z163,Z163⟩,⟨Z1004,Z5195,Z1004,Z1004⟩,⟨Z1859,(R Z6560 u92 92),Z1859,Z1859⟩,⟨(R u120 Z2818 120),(R Z7526 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z330,(R (R Z4708 u48 48) u63 63),Z330,Z330⟩,⟨Z1148,Z5419,Z1148,Z1148⟩,⟨Z2155,(R Z6901 u16 16),Z2155,Z2155⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z506 u78 78),(R Z4909 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,(R (R Z5644 u48 48) u60 60),Z1323,Z1323⟩,⟨(R u109 Z2324 109),(R Z7101 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3547⟩,⟨⟨Z808,(R (R Z5068 u48 48) u78 78),Z808,Z808⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6116,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2556 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5075 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1589,Z6136,Z1589,Z1589⟩,⟨(R u49 Z2579 49),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,(R Z4296 u48 48),Z172,Z172⟩,⟨Z1009,(R Z5207 u63 63),Z1009,Z1009⟩,⟨(R Z1884 u104 104),Z6588,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2823 120),Z7544,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z335,(R Z4750 u63 63),Z335,Z335⟩,⟨Z1154,(R Z5428 u60 60),Z1154,Z1154⟩,⟨Z2180,Z6910,Z2180,Z2180⟩,Z3263⟩,⟨⟨Z512,(R (R Z4916 u48 48) u78 78),Z512,Z512⟩,⟨Z1330,(R Z5686 u63 63),Z1330,Z1330⟩,⟨Z2329,(R (R Z7131 u92 92) u104 104),Z2329,Z2329⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4102 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,(R Z5102 u78 78),Z920,Z920⟩,⟨(R u64 (R u32 Z1632 32) 64),(R Z6260 u16 16),(R u64 (R u32 Z1632 32) 64),(R u64 (R u32 Z1632 32) 64)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7406,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z193,(R Z4352 u48 48),Z193,Z193⟩,⟨(R u93 Z1070 93),(R Z5255 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1955,(R Z6736 u88 88),Z1955,Z1955⟩,⟨(R u113 Z2928 113),Z7608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,(R Z4783 u63 63),Z354,Z354⟩,⟨Z1194,Z5488,Z1194,Z1194⟩,⟨(R u107 Z2227 107),Z6938,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3395⟩,⟨⟨(R Z586 u16 16),Z4943,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1371,(R (R Z5815 u60 60) u63 63),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7193,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R (R Z5126 u63 63) u78 78),Z959,Z959⟩,⟨Z1768,(R Z6404 u88 88),Z1768,Z1768⟩,⟨Z2681,Z7435,Z2681,Z2681⟩⟩,⟨⟨Z262,Z4490,Z262,Z262⟩,⟨Z1102,Z5314,Z1102,Z1102⟩,⟨(R Z1992 u104 104),Z6797,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2998 u126 126),(R Z7662 u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z381,(R Z4823 u60 60),Z381,Z381⟩,⟨(R Z1275 u29 29),(R Z5563 u60 60),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2251 43),(R (R Z6976 u88 88) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3456⟩,⟨⟨(R u45 Z622 45),(R Z4988 u60 60),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u32 Z1424 32),(R (R Z5861 u60 60) u63 63),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2511 113),(R (R Z7251 u92 92) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4218,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R Z5172 u78 78),Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z6480 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2763 120),Z7479,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,(R Z4674 u48 48),Z296,Z296⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨Z2048,Z6852,Z2048,Z2048⟩,⟨(R Z3102 u92 92),Z7777,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z478,(R Z4884 u48 48),Z478,Z478⟩,⟨Z1312,Z5619,Z1312,Z1312⟩,⟨(R u45 Z2312 45),Z7044,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩,⟨⟨(R Z748 u16 16),(R Z5044 u60 60),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1518 93),Z6020,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2529 49),(R Z7311 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4004,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5082 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1612 93),Z6156,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2604 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z4316,Z179,Z179⟩,⟨Z1031,Z5229,Z1031,Z1031⟩,⟨(R Z1888 u104 104),Z6640,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2867 120),(R (R Z7572 u88 88) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z342,(R Z4755 u78 78),Z342,Z342⟩,⟨Z1161,(R Z5438 u48 48),Z1161,Z1161⟩,⟨Z2203,(R Z6921 u16 16),Z2203,Z2203⟩,Z3328⟩,⟨⟨(R u107 Z542 107),Z4924,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1342,(R Z5693 u48 48),Z1342,Z1342⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7142,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3574⟩⟩,⟨⟨⟨Z35,(R Z4120 u63 63),Z35,Z35⟩,⟨Z924,(R Z5108 u78 78),Z924,Z924⟩,⟨(R u64 (R u32 Z1640 32) 64),(R Z6312 u92 92),(R u64 (R u32 Z1640 32) 64),(R u64 (R u32 Z1640 32) 64)⟩,⟨(R u120 Z2661 120),(R Z7417 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4376,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z5289 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,(R (R Z6767 u16 16) u88 88),Z1964,Z1964⟩,⟨(R Z2970 u60 60),(R (R Z7644 u88 88) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z360,Z4791,Z360,Z360⟩,⟨(R Z1198 u88 88),(R Z5494 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2232 107),Z6950,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3413⟩,⟨⟨(R Z591 u16 16),Z4954,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1403,(R Z5827 u63 63),Z1403,Z1403⟩,⟨(R Z2484 u128 128),(R Z7217 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R Z5133 u48 48) u78 78),Z970,Z970⟩,⟨Z1772,Z6424,Z1772,Z1772⟩,⟨(R u113 Z2712 113),(R (R Z7447 u92 92) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z269,(R Z4512 u63 63),Z269,Z269⟩,⟨Z1106,(R Z5322 u48 48),Z1106,Z1106⟩,⟨Z2017,(R (R Z6819 u88 88) u92 92),Z2017,Z2017⟩,⟨(R u107 Z3033 107),(R Z7688 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4837 u63 63),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1281 93),(R Z5571 u63 63),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2272 107),(R (R Z6995 u92 92) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3463⟩,⟨⟨(R u109 Z659 109),(R Z5001 u63 63),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1493 93),Z5960,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z7263,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4228,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R (R Z5178 u48 48) u78 78),Z997,Z997⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,⟨(R u120 Z2776 120),(R Z7503 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,(R Z4690 u63 63),Z300,Z300⟩,⟨Z1140,(R Z5403 u48 48),Z1140,Z1140⟩,⟨Z2062,Z6858,Z2062,Z2062⟩,⟨(R u109 Z3145 109),(R Z7797 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z488,(R (R Z4895 u48 48) u60 60),Z488,Z488⟩,⟨Z1316,(R Z5631 u63 63),Z1316,Z1316⟩,⟨(R u109 Z2316 109),(R Z7060 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩,⟨⟨Z753,(R (R Z5055 u60 60) u63 63),Z753,Z753⟩,⟨(R u32 Z1533 32),Z6048,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2549 113),(R Z7323 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4040 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5088 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1616,Z6208,Z1616,Z1616⟩,⟨(R u113 Z2616 113),(R (R Z7364 u16 16) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z185,Z4336,Z185,Z185⟩,⟨(R Z1039 u92 92),Z5235,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1918 109),Z6680,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z7588 u92 92),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z346,(R Z4761 u78 78),Z346,Z346⟩,⟨Z1186,(R Z5453 u63 63),Z1186,Z1186⟩,⟨(R u43 Z2212 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3352⟩,⟨⟨(R u107 Z551 107),Z4930,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1352,(R (R Z5701 u48 48) u63 63),Z1352,Z1352⟩,⟨(R u109 Z2357 109),(R Z7175 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4130 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R (R Z5114 u63 63) u78 78),Z931,Z931⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6336,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2666 120),(R (R Z7424 u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4404 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R Z5297 u63 63),Z1091,Z1091⟩,⟨Z1975,Z6780,Z1975,Z1975⟩,⟨Z2986,(R (R Z7648 u88 88) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z369,Z4799,Z369,Z369⟩,⟨Z1207,(R (R Z5502 u48 48) u63 63),Z1207,Z1207⟩,⟨(R u107 Z2237 107),Z6964,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3433⟩,⟨⟨Z609,Z4973,Z609,Z609⟩,⟨(R Z1410 u92 92),(R Z5838 u48 48),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2491 49),(R Z7229 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R (R Z4172 u48 48) u78 78),Z87,Z87⟩,⟨Z984,(R Z5159 u78 78),Z984,Z984⟩,⟨Z1779,(R (R Z6456 u88 88) u92 92),Z1779,Z1779⟩,⟨(R u113 Z2719 113),Z7453,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z4626,Z276,Z276⟩,⟨Z1110,(R Z5337 u60 60),Z1110,Z1110⟩,⟨Z2022,(R Z6825 u88 88),Z2022,Z2022⟩,⟨(R u107 Z3042 107),(R Z7734 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4848 u63 63),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1292 93),(R (R Z5578 u48 48) u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2276 107),Z7005,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3488⟩,⟨⟨(R Z692 u16 16),(R Z5028 u63 63),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1503 93),Z5976,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2521 113),(R Z7294 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩⟩,⟨⟨⟨Z159,(R Z4236 u48 48),Z159,Z159⟩,⟨Z1001,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1001,Z1001⟩,⟨Z1853,(R (R Z6548 u92 92) u104 104),Z1853,Z1853⟩,⟨(R u120 Z2815 120),(R Z7522 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z320,(R (R Z4705 u48 48) u63 63),Z320,Z320⟩,⟨(R Z1144 u88 88),(R (R Z5411 u48 48) u63 63),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6891 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z500,(R Z4905 u78 78),Z500,Z500⟩,⟨Z1320,(R Z5638 u48 48),Z1320,Z1320⟩,⟨(R u109 Z2321 109),(R Z7089 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3543⟩,⟨⟨Z774,(R Z5065 u78 78),Z774,Z774⟩,⟨(R u62 Z1538 62),Z6068,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2553 113),(R Z7328 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5095 u78 78),Z883,Z883⟩,⟨(R u32 Z1626 32),(R Z6244 u16 16),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7399 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z189,Z4344,Z189,Z189⟩,⟨(R Z1063 u29 29),Z5249,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u109 Z1931 109),(R Z6715 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2902 49),Z7600,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z350,Z4768,Z350,Z350⟩,⟨Z1190,(R Z5480 u63 63),Z1190,Z1190⟩,⟨(R u43 Z2223 43),Z6933,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3378⟩,⟨⟨(R u107 Z558 107),(R Z4936 u63 63),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1357 u92 92),(R Z5804 u60 60),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7182 u16 16) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4138 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z5120 u78 78),Z936,Z936⟩,⟨Z1742,Z6368,Z1742,Z1742⟩,⟨(R u120 Z2672 120),(R Z7429 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z247,(R Z4468 u63 63),Z247,Z247⟩,⟨Z1098,(R (R Z5304 u48 48) u60 60),Z1098,Z1098⟩,⟨Z1988,Z6788,Z1988,Z1988⟩,⟨(R Z2993 u126 126),(R Z7656 u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4813,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1215 32),(R Z5527 u48 48),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u107 Z2241 107),(R (R Z6972 u88 88) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3451⟩,⟨⟨(R Z615 u92 92),Z4982,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1415,(R (R Z5846 u48 48) u63 63),Z1415,Z1415⟩,⟨(R u113 Z2506 113),Z7239,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4188 u63 63) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z5165 u78 78),Z989,Z989⟩,⟨Z1784,(R Z6466 u88 88),Z1784,Z1784⟩,⟨Z2734,Z7457,Z2734,Z2734⟩⟩,⟨⟨Z289,Z4650,Z289,Z289⟩,⟨Z1114,(R Z5351 u63 63),Z1114,Z1114⟩,⟨(R Z2043 u104 104),(R Z6843 u92 92),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z3092,(R Z7739 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z459,Z4877,Z459,Z459⟩,⟨Z1308,Z5591,Z1308,Z1308⟩,⟨(R u45 Z2300 45),Z7012,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3496⟩,⟨⟨(R Z697 u16 16),Z5036,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1514 93),Z5996,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2525 49),(R Z7303 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3794⟩⟩,⟨⟨⟨Z164,(R Z4252 u63 63),Z164,Z164⟩,⟨Z1005,Z5196,Z1005,Z1005⟩,⟨Z1862,Z6572,Z1862,Z1862⟩,⟨(R u120 Z2819 120),Z7531,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z331,(R (R Z4726 u60 60) u63 63),Z331,Z331⟩,⟨Z1149,Z5422,Z1149,Z1149⟩,⟨Z2175,Z6904,Z2175,Z2175⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z507 u78 78),(R Z4912 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1324,(R (R Z5646 u48 48) u63 63),Z1324,Z1324⟩,⟨(R u109 Z2325 109),(R (R Z7108 u88 88) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3553⟩,⟨⟨Z810,(R (R Z5070 u60 60) u78 78),Z810,Z810⟩,⟨Z1572,Z6120,Z1572,Z1572⟩,⟨(R u113 Z2557 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5079 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u93 Z1609 93),Z6140,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2588 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,(R Z4304 u60 60),Z173,Z173⟩,⟨Z1018,Z5208,Z1018,Z1018⟩,⟨(R Z1885 u104 104),Z6592,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2828,(R (R Z7568 u88 88) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z336,(R Z4751 u78 78),Z336,Z336⟩,⟨Z1155,(R Z5430 u63 63),Z1155,Z1155⟩,⟨Z2200,(R Z6917 u16 16),Z2200,Z2200⟩,Z3322⟩,⟨⟨(R u43 Z519 43),(R (R Z4918 u60 60) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1333,Z5687,Z1333,Z1333⟩,⟨(R u45 Z2334 45),Z7138,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4104 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z5103 u78 78),Z921,Z921⟩,⟨(R u64 (R u32 Z1634 32) 64),(R Z6284 u16 16),(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7411 u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4360 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1071,(R Z5257 u63 63),Z1071,Z1071⟩,⟨Z1956,Z6739,Z1956,Z1956⟩,⟨Z2942,(R (R Z7633 u88 88) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z356,Z4784,Z356,Z356⟩,⟨(R Z1195 u88 88),(R Z5489 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u107 Z2228 107),(R Z6940 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3397⟩,⟨⟨(R Z587 u16 16),(R Z4949 u60 60),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1381,Z5817,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7200,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4158 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z5130 u78 78),Z960,Z960⟩,⟨Z1769,(R Z6412 u92 92),Z1769,Z1769⟩,⟨(R u49 Z2688 49),Z7440,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z263,(R Z4494 u48 48),Z263,Z263⟩,⟨Z1103,Z5315,Z1103,Z1103⟩,⟨(R Z1993 u104 104),Z6801,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2999,(R (R Z7667 u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z384,(R Z4825 u63 63),Z384,Z384⟩,⟨(R Z1276 u29 29),Z5566,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2269 107),(R Z6978 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3458⟩,⟨⟨(R u45 Z625 45),(R Z4990 u63 63),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u32 Z1425 32),(R (R (R Z5867 u48 48) u60 60) u63 63),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2512 113),(R Z7253 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R (R Z5173 u48 48) u78 78),Z994,Z994⟩,⟨(R u107 Z1819 107),(R Z6484 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2764 120),(R Z7489 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4676 u48 48),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1129,(R Z5392 u48 48),Z1129,Z1129⟩,⟨Z2050,Z6854,Z2050,Z2050⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7782 u104 104),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z480,(R Z4889 u48 48),Z480,Z480⟩,⟨Z1313,(R Z5624 u63 63),Z1313,Z1313⟩,⟨(R u109 Z2313 109),(R Z7055 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3517⟩,⟨⟨(R Z749 u16 16),(R Z5046 u63 63),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1519,Z6024,Z1519,Z1519⟩,⟨(R u49 Z2530 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5083 u48 48) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1613 93),Z6160,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2605 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z4318,Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5230 u48 48),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1889 u104 104),Z6648,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7573 u88 88),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z343,(R Z4756 u78 78),Z343,Z343⟩,⟨Z1164,(R Z5442 u63 63),Z1164,Z1164⟩,⟨Z2204,(R (R Z6922 u16 16) u92 92),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R u107 Z545 107),Z4925,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1343,(R Z5695 u60 60),Z1343,Z1343⟩,⟨(R u45 Z2338 45),Z7145,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5109 u78 78),Z926,Z926⟩,⟨(R u64 (R u32 Z1643 32) 64),Z6314,(R u64 (R u32 Z1643 32) 64),(R u64 (R u32 Z1643 32) 64)⟩,⟨Z2662,Z7418,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z4392,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1082 93),(R Z5291 u63 63),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1965,(R (R Z6769 u16 16) u92 92),Z1965,Z1965⟩,⟨Z2975,(R (R Z7645 u88 88) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z363,(R Z4794 u48 48),Z363,Z363⟩,⟨(R Z1199 u88 88),(R Z5496 u60 60),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2233 107),(R Z6959 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3417⟩,⟨⟨Z592,(R Z4961 u48 48),Z592,Z592⟩,⟨(R Z1407 u92 92),(R (R Z5829 u48 48) u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7218,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5135 u60 60) u78 78),Z971,Z971⟩,⟨Z1774,Z6432,Z1774,Z1774⟩,⟨(R u113 Z2713 113),(R Z7448 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,(R Z4612 u60 60),Z270,Z270⟩,⟨Z1107,(R Z5324 u60 60),Z1107,Z1107⟩,⟨Z2018,(R Z6820 u88 88),Z2018,Z2018⟩,⟨(R u107 Z3035 107),(R Z7693 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4843,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1284,(R Z5572 u48 48),Z1284,Z1284⟩,⟨(R u107 Z2273 107),Z7001,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5023,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5964,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z7266 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4230,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R (R Z5180 u60 60) u78 78),Z998,Z998⟩,⟨Z1837,Z6508,Z1837,Z1837⟩,⟨(R Z2785 u126 126),(R Z7504 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z308,(R Z4692 u63 63),Z308,Z308⟩,⟨Z1141,(R Z5405 u60 60),Z1141,Z1141⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z6863 u104 104),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7798,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z489,(R (R Z4897 u48 48) u63 63),Z489,Z489⟩,⟨Z1317,Z5632,Z1317,Z1317⟩,⟨(R u109 Z2317 109),Z7073,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3539⟩,⟨⟨Z758,(R Z5059 u78 78),Z758,Z758⟩,⟨(R u62 (R u32 Z1534 32) 62),(R Z6056 u88 88),(R u62 (R u32 Z1534 32) 62),(R u62 (R u32 Z1534 32) 62)⟩,⟨(R u113 Z2550 113),(R Z7325 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5090 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,Z6216,Z1617,Z1617⟩,⟨(R u113 Z2617 113),(R Z7365 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,Z4338,Z186,Z186⟩,⟨(R (R Z1040 u88 88) u92 92),Z5241,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1924 109),Z6684,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R Z7591 u92 92) u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z347,(R (R Z4763 u48 48) u78 78),Z347,Z347⟩,⟨Z1187,Z5474,Z1187,Z1187⟩,⟨(R u43 Z2213 43),(R Z6927 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3357⟩,⟨⟨(R u107 Z554 107),Z4931,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1353,(R (R Z5706 u60 60) u63 63),Z1353,Z1353⟩,⟨(R u109 Z2360 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5115 u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6352,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2667 120),(R Z7425 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4412 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5298 u48 48),Z1095,Z1095⟩,⟨Z1979,(R Z6781 u88 88),Z1979,Z1979⟩,⟨Z2987,(R Z7653 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z372,Z4801,Z372,Z372⟩,⟨(R u32 Z1209 32),(R (R Z5507 u60 60) u63 63),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u107 Z2238 107),(R Z6965 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3434⟩,⟨⟨(R Z612 u92 92),(R Z4976 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R Z5840 u60 60),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2492 49),(R (R Z7232 u88 88) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R (R Z4178 u60 60) u78 78),Z88,Z88⟩,⟨Z985,(R (R Z5160 u48 48) u78 78),Z985,Z985⟩,⟨Z1780,(R Z6458 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2720 113),Z7454,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z4628,Z277,Z277⟩,⟨Z1111,Z5343,Z1111,Z1111⟩,⟨Z2035,(R Z6827 u88 88),Z2035,Z2035⟩,⟨(R u107 Z3044 107),(R (R Z7735 u92 92) u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4870,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1293 93),(R (R Z5580 u48 48) u63 63),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2277 107),Z7006,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3489⟩,⟨⟨(R Z693 u16 16),Z5030,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1506 93),Z5980,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2522,(R (R Z7295 u16 16) u88 88),Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨Z160,(R Z4242 u60 60),Z160,Z160⟩,⟨Z1002,(R (R (R Z5191 u60 60) u63 63) u78 78),Z1002,Z1002⟩,⟨Z1856,(R Z6552 u92 92),Z1856,Z1856⟩,⟨(R u120 Z2816 120),(R Z7523 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z328,(R (R Z4706 u48 48) u63 63),Z328,Z328⟩,⟨(R Z1145 u88 88),(R (R Z5416 u60 60) u63 63),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6892,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨Z501,(R Z4907 u78 78),Z501,Z501⟩,⟨Z1321,(R Z5640 u60 60),Z1321,Z1321⟩,⟨(R u109 Z2322 109),(R Z7097 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩,⟨⟨Z775,(R Z5066 u78 78),Z775,Z775⟩,⟨(R u62 Z1539 62),Z6084,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2554 113),(R Z7329 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R Z5097 u48 48) u78 78),Z904,Z904⟩,⟨(R u32 Z1627 32),(R (R Z6246 u16 16) u88 88),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7401 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z190,Z4346,Z190,Z190⟩,⟨(R Z1064 u29 29),Z5250,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1939,(R Z6719 u88 88),Z1939,Z1939⟩,⟨(R u49 Z2911 49),Z7601,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z351,Z4770,Z351,Z351⟩,⟨Z1191,(R Z5483 u48 48),Z1191,Z1191⟩,⟨(R u43 Z2224 43),(R Z6934 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3392⟩,⟨⟨Z559,Z4937,Z559,Z559⟩,⟨(R Z1359 u92 92),(R Z5806 u63 63),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7190 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R Z5121 u78 78),Z941,Z941⟩,⟨Z1754,Z6384,Z1754,Z1754⟩,⟨(R u120 Z2673 120),(R Z7430 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z249,Z4480,Z249,Z249⟩,⟨Z1099,(R (R Z5306 u48 48) u63 63),Z1099,Z1099⟩,⟨Z1989,Z6789,Z1989,Z1989⟩,⟨(R Z2994 u126 126),(R Z7657 u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4818,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1218 32),(R Z5529 u60 60),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2242,(R Z6973 u88 88),Z2242,Z2242⟩,Z3452⟩,⟨⟨(R Z616 u92 92),Z4983,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1416,(R (R Z5851 u60 60) u63 63),Z1416,Z1416⟩,⟨(R u113 Z2507 113),Z7246,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4190,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z5166 u78 78),Z990,Z990⟩,⟨(R u43 Z1789 43),(R Z6468 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 Z2751 62),Z7459,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z292,(R Z4656 u48 48),Z292,Z292⟩,⟨Z1115,(R Z5358 u48 48),Z1115,Z1115⟩,⟨(R Z2044 u104 104),Z6849,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z3099 u128 128),Z7769,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z471,(R Z4880 u60 60),Z471,Z471⟩,⟨Z1309,(R Z5593 u48 48),Z1309,Z1309⟩,⟨(R u45 Z2301 45),(R Z7016 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨Z724,(R Z5039 u60 60),Z724,Z724⟩,⟨(R u93 Z1515 93),Z6000,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2526 49),(R Z7307 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3799⟩⟩,⟨⟨⟨Z165,Z4254,Z165,Z165⟩,⟨Z1006,Z5202,Z1006,Z1006⟩,⟨Z1863,Z6576,Z1863,Z1863⟩,⟨(R u120 Z2820 120),Z7532,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z332,(R (R Z4728 u60 60) u63 63),Z332,Z332⟩,⟨Z1151,Z5423,Z1151,Z1151⟩,⟨Z2176,(R Z6905 u88 88),Z2176,Z2176⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z508 u78 78),(R Z4913 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1325,(R (R Z5651 u60 60) u63 63),Z1325,Z1325⟩,⟨(R u109 Z2326 109),(R Z7109 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3555⟩,⟨⟨Z812,(R (R Z5072 u63 63) u78 78),Z812,Z812⟩,⟨(R u32 Z1577 32),(R Z6124 u88 88),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2558 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3988,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z828 u96 96),(R Z5080 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u93 Z1610 93),(R Z6148 u104 104),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2602 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z174,(R Z4312 u63 63),Z174,Z174⟩,⟨Z1019,(R Z5217 u48 48),Z1019,Z1019⟩,⟨(R Z1886 u104 104),(R Z6608 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2831,(R Z7569 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z340,(R Z4752 u78 78),Z340,Z340⟩,⟨Z1158,Z5434,Z1158,Z1158⟩,⟨Z2201,(R Z6919 u16 16),Z2201,Z2201⟩,Z3324⟩,⟨⟨(R u43 Z522 43),(R (R Z4920 u63 63) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1338,(R Z5688 u48 48),Z1338,Z1338⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7139 u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5106 u78 78),Z922,Z922⟩,⟨(R u32 Z1636 32),Z6296,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u120 Z2659 120),Z7414,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4366 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1072,(R Z5284 u63 63),Z1072,Z1072⟩,⟨Z1959,(R Z6754 u92 92),Z1959,Z1959⟩,⟨Z2946,(R Z7634 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4785,Z357,Z357⟩,⟨(R Z1196 u88 88),(R Z5491 u60 60),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z2229 107),Z6942,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3399⟩,⟨⟨(R Z588 u16 16),(R Z4951 u63 63),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1382,(R Z5823 u48 48),Z1382,Z1382⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7203 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R Z5131 u78 78),Z967,Z967⟩,⟨Z1770,Z6416,Z1770,Z1770⟩,⟨(R u49 Z2694 49),Z7442,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z267,(R Z4496 u48 48),Z267,Z267⟩,⟨Z1104,Z5320,Z1104,Z1104⟩,⟨(R Z1995 u104 104),(R Z6806 u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u107 Z3028 107),(R (R Z7674 u88 88) u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z390,Z4826,Z390,Z390⟩,⟨Z1278,(R Z5567 u48 48),Z1278,Z1278⟩,⟨(R u107 Z2270 107),(R Z6980 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3460⟩,⟨⟨(R u45 Z627 45),Z4996,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1427,Z5918,Z1427,Z1427⟩,⟨(R u113 Z2513 113),(R Z7255 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4222,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z5175 u60 60) u78 78),Z995,Z995⟩,⟨(R u107 Z1827 107),(R Z6488 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2772 120),Z7492,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4682 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1131,(R Z5396 u63 63),Z1131,Z1131⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7783 u104 104),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z483,(R Z4891 u60 60),Z483,Z483⟩,⟨Z1314,Z5626,Z1314,Z1314⟩,⟨(R u109 Z2314 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3519⟩,⟨⟨Z750,(R (R Z5048 u48 48) u60 60),Z750,Z750⟩,⟨(R u32 Z1531 32),Z6032,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2531 49),(R Z7321 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5085 u60 60) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1614 93),Z6184,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2613 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z4320,Z182,Z182⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5232 u60 60),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1890,(R Z6664 u104 104),Z1890,Z1890⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7574 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z344,(R Z4759 u78 78),Z344,Z344⟩,⟨Z1173,Z5446,Z1173,Z1173⟩,⟨Z2205,(R Z6923 u16 16),Z2205,Z2205⟩,Z3339⟩,⟨⟨(R u107 Z547 107),Z4928,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1350,(R Z5697 u63 63),Z1350,Z1350⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7146 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z5110 u48 48) u78 78),Z927,Z927⟩,⟨(R u32 (R Z1646 u16 16) 32),Z6316,(R u32 (R Z1646 u16 16) 32),(R u32 (R Z1646 u16 16) 32)⟩,⟨Z2663,Z7419,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z226 65),Z4398,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5292,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R (R Z6773 u16 16) u104 104),Z1967,Z1967⟩,⟨Z2976,(R (R (R Z7646 u88 88) u92 92) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z365,(R Z4796 u60 60),Z365,Z365⟩,⟨(R u32 Z1203 32),(R Z5498 u63 63),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u107 Z2235 107),Z6962,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3420⟩,⟨⟨Z596,(R Z4963 u60 60),Z596,Z596⟩,⟨(R Z1408 u92 92),(R (R Z5831 u48 48) u63 63),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7227 u88 88),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5137 u63 63) u78 78),Z980,Z980⟩,⟨Z1775,Z6440,Z1775,Z1775⟩,⟨(R u113 Z2714 113),(R Z7449 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z271,(R Z4620 u63 63),Z271,Z271⟩,⟨Z1108,(R Z5326 u63 63),Z1108,Z1108⟩,⟨Z2020,(R Z6821 u88 88),Z2020,Z2020⟩,⟨(R u107 Z3037 107),Z7703,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4844 u48 48),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1286 93),(R Z5574 u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2274 107),Z7002,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5024 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5968 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z7272 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z999,(R (R Z5182 u63 63) u78 78),Z999,Z999⟩,⟨Z1849,(R Z6536 u92 92),Z1849,Z1849⟩,⟨Z2787,(R (R Z7506 u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z309,(R (R Z4698 u48 48) u60 60),Z309,Z309⟩,⟨(R Z1142 u88 88),(R Z5407 u63 63),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6879,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7803 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z495,(R (R Z4902 u60 60) u63 63),Z495,Z495⟩,⟨Z1318,(R Z5633 u48 48),Z1318,Z1318⟩,⟨(R u109 Z2319 109),(R Z7085 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩,⟨⟨Z772,(R Z5060 u78 78),Z772,Z772⟩,⟨(R u62 (R u32 Z1535 32) 62),(R Z6062 u92 92),(R u62 (R u32 Z1535 32) 62),(R u62 (R u32 Z1535 32) 62)⟩,⟨(R u113 Z2551 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5093 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1618,Z6220,Z1618,Z1618⟩,⟨Z2626,(R Z7366 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z187,Z4340,Z187,Z187⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5244 u60 60),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1925 109),Z6696,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7598,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z348,(R (R Z4765 u60 60) u78 78),Z348,Z348⟩,⟨Z1188,(R Z5476 u48 48),Z1188,Z1188⟩,⟨(R u43 Z2214 43),(R Z6928 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3359⟩,⟨⟨(R u107 Z556 107),(R Z4932 u48 48),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1354 u92 92),(R Z5795 u63 63),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7178 u16 16) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4134 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R Z5118 u78 78),Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,(R Z7426 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),(R Z4420 u63 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R Z5300 u60 60),Z1096,Z1096⟩,⟨Z1986,(R Z6783 u92 92),Z1986,Z1986⟩,⟨Z2988,(R (R Z7654 u88 88) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z374 u16 16),(R Z4810 u60 60),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u32 Z1212 32),(R Z5516 u48 48),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u107 Z2239 107),Z6967,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3436⟩,⟨⟨Z613,(R Z4978 u63 63),Z613,Z613⟩,⟨Z1412,(R Z5842 u63 63),Z1412,Z1412⟩,⟨(R u49 Z2495 49),(R Z7236 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4180 u60 60) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R (R Z5162 u60 60) u78 78),Z986,Z986⟩,⟨Z1781,(R Z6460 u88 88),Z1781,Z1781⟩,⟨(R u113 Z2726 113),(R Z7455 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,(R Z4640 u60 60),Z285,Z285⟩,⟨Z1112,Z5345,Z1112,Z1112⟩,⟨Z2038,(R Z6839 u92 92),Z2038,Z2038⟩,⟨(R u107 Z3045 107),(R Z7736 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4871 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z5585 u60 60) u63 63),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2278 107),Z7007,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3491⟩,⟨⟨(R Z694 u16 16),(R Z5033 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1507 93),(R Z5984 u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2523 49),(R Z7298 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩⟩,⟨⟨⟨Z161,(R Z4244 u60 60),Z161,Z161⟩,⟨Z1003,Z5193,Z1003,Z1003⟩,⟨Z1858,(R Z6556 u92 92),Z1858,Z1858⟩,⟨(R u120 Z2817 120),(R (R Z7525 u92 92) u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z329,(R (R Z4707 u48 48) u63 63),Z329,Z329⟩,⟨(R Z1147 u88 88),Z5418,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6895 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z505,(R Z4908 u78 78),Z505,Z505⟩,⟨Z1322,(R Z5642 u63 63),Z1322,Z1322⟩,⟨(R u109 Z2323 109),Z7098,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3546⟩,⟨⟨Z776,(R Z5067 u78 78),Z776,Z776⟩,⟨(R u93 Z1550 93),Z6092,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2555 113),(R Z7330 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R (R Z5099 u60 60) u78 78),Z905,Z905⟩,⟨(R u64 (R u32 Z1629 32) 64),(R (R Z6248 u16 16) u88 88),(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,⟨(R Z2651 u56 56),Z7402,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z191,Z4348,Z191,Z191⟩,⟨Z1065,Z5252,Z1065,Z1065⟩,⟨Z1943,Z6722,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z7602,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z352,Z4778,Z352,Z352⟩,⟨Z1192,(R Z5485 u60 60),Z1192,Z1192⟩,⟨(R u43 Z2225 43),(R Z6936 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3393⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨Z1360,(R (R Z5808 u48 48) u60 60),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7191,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,(R (R Z5122 u48 48) u78 78),Z953,Z953⟩,⟨Z1755,Z6388,Z1755,Z1755⟩,⟨Z2674,(R Z7432 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z258,Z4484,Z258,Z258⟩,⟨Z1100,(R (R Z5311 u60 60) u63 63),Z1100,Z1100⟩,⟨(R Z1990 u104 104),(R Z6794 u88 88),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2995 u126 126),(R Z7658 u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4820,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1224 u56 56),(R Z5554 u48 48),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2244 43),(R Z6974 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3454⟩,⟨⟨(R Z617 u92 92),Z4984,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u32 Z1418 32),(R (R Z5854 u48 48) u60 60),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2508 113),(R Z7248 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R (R Z5169 u60 60) u78 78),Z991,Z991⟩,⟨(R u43 Z1802 43),(R (R Z6472 u88 88) u104 104),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u62 Z2754 62),Z7464,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4664 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1119,(R Z5362 u63 63),Z1119,Z1119⟩,⟨(R Z2046 u104 104),(R Z6850 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7770 u104 104),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z472,(R Z4882 u63 63),Z472,Z472⟩,⟨Z1310,(R Z5595 u60 60),Z1310,Z1310⟩,⟨(R u45 Z2310 45),(R Z7023 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3500⟩,⟨⟨(R Z746 u16 16),(R Z5041 u63 63),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1516 93),Z6012,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2527 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3800⟩⟩,⟨⟨⟨Z166,Z4256,Z166,Z166⟩,⟨Z1007,(R Z5203 u48 48),Z1007,Z1007⟩,⟨Z1873,(R Z6580 u104 104),Z1873,Z1873⟩,⟨(R u120 Z2821 120),(R Z7533 u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z333,(R Z4733 u78 78),Z333,Z333⟩,⟨Z1152,Z5425,Z1152,Z1152⟩,⟨Z2177,(R Z6907 u92 92),Z2177,Z2177⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z510 u78 78),(R Z4914 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1326,(R Z5679 u63 63),Z1326,Z1326⟩,⟨(R u109 Z2327 109),(R (R Z7112 u88 88) u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩,⟨⟨Z821,(R Z5073 u78 78),Z821,Z821⟩,⟨(R u32 Z1578 32),Z6128,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2575,(R (R Z7335 u16 16) u88 88),Z2575,Z2575⟩,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24310 ok24310)
