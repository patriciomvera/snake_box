import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131093) (lf 8707709954294892953608) (lf 57349)) (node (lf 1946378251) (lf 11275624488) (lf 1062942977796063274) (lf 1946378251)) (node (lf 8929061900174174208146) (lf 6862963501421172195358) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322158224) (lf 1004379691844468744) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 40133315338247) (lf 3326211) (lf 8707709956493916209164) (lf 40133315338247)) (node (lf 125906229436549) (lf 7379454313390888255504) (lf 125906229436549) (lf 125906229436549)) (node (lf 94905178124558541550665754) (lf 7600878305864728363048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 1004399483859370004) (lf 15101272265) (lf 15101272265))) (node (node (lf 43432789811215) (lf 3211569) (lf 9002857866071852417044) (lf 43432789811215)) (node (lf 129204361732267) (lf 6715371531134182948888) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377247941) (lf 810743598491795502) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183))) (node (node (lf 10403094675) (lf 3490139) (lf 6936723459416915230756) (lf 10403094675)) (node (lf 34637904994319) (lf 92367030124572) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 113261912113206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542600) (lf 1098994320709419076) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1204359) (lf 8121147447) (lf 6493920523659648335884) (lf 1204359)) (node (lf 1302559) (lf 100066497855542) (lf 9003074054247129382960) (lf 1302559)) (node (lf 12685058227) (lf 7822230222052832739358) (lf 12685058227) (lf 12685058227)) (node (lf 119311307415701) (lf 1004406080123928584) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 110510650499205) (lf 3375377) (lf 8781397854696597929998) (lf 110510650499205)) (node (lf 127005875364007) (lf 6862972500923845558288) (lf 127005875364007) (lf 127005875364007)) (node (lf 33539064504365) (lf 112161460944936) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810587) (lf 116009618112550) (lf 1810587) (lf 1810587))) (node (node (lf 113811198828687) (lf 3359035) (lf 792724804620124198) (lf 113811198828687)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 927837188803641390) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1062965521945559082) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235091) (lf 3342697) (lf 9002803831672416895012) (lf 117108257235091)) (node (lf 97318524477583) (lf 837768490630152220) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 112162668904506) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 8559919828922833928200) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 4630618117) (lf 17114816747) (lf 1071944681640542220) (lf 4630618117)) (node (lf 10805829777) (lf 15033983072) (lf 8781532987974186729532) (lf 10805829777)) (node (lf 134702859460757) (lf 8265060166213724373022) (lf 134702859460757) (lf 134702859460757)) (node (lf 974919) (lf 1004399483322499084) (lf 974919) (lf 974919))) (node (node (lf 10403029131) (lf 3375389) (lf 801728704534691860) (lf 10403029131)) (node (lf 57727112224777) (lf 7527109330774125920272) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148527) (lf 8264952087519248678956) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 1004393987374891044) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398541) (lf 3227973) (lf 846773497706807344) (lf 44533509398541)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 9371783757939645825076) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 950367285460631602) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268893331) (lf 3408249) (lf 9003074047650059616292) (lf 10268893331)) (node (lf 26941055115281) (lf 1008908577555300380) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967695) (lf 112163608428616) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307430383788) (lf 846764700003172360) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1006706695) (lf 140204511707358) (lf 6936741460621285212172) (lf 1006706695)) (node (lf 1351717) (lf 684626316250775568) (lf 1351717) (lf 1351717)) (node (lf 1499317) (lf 7379481348182792060968) (lf 1499317) (lf 1499317)) (node (lf 1630359) (lf 116008006696974) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017453136196747268) (lf 3309861) (lf 8560036929110215540756) (lf 81000834017453136196747268)) (node (lf 15637749925) (lf 1143993478646005776) (lf 15637749925) (lf 15637749925)) (node (lf 12617908384) (lf 112161729380396) (lf 12617908384) (lf 12617908384)) (node (lf 2089183) (lf 1098994318561935396) (lf 2089183) (lf 2089183))) (node (node (lf 97316510998665) (lf 3457359) (lf 1044938478381236284) (lf 97316510998665)) (node (lf 130303739076749) (lf 139648178307096) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 954862085102796852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 1071979319478042684) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893333) (lf 734173610880778264) (lf 1098969576328642598) (lf 10268893333)) (node (lf 1466419) (lf 123153356161052) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1008918474770874444) (lf 53331750395921) (lf 53331750395921)) (node (lf 1076488969238724782) (lf 8560036922513145774088) (lf 1076488969238724782) (lf 1076488969238724782))))) (node (node (node (node (lf 90119) (lf 7852564533) (lf 7674728314962298044424) (lf 90119)) (node (lf 10671579275) (lf 918841538447507508) (lf 8707664940288851722288) (lf 10671579275)) (node (lf 33538661834773) (lf 7822194193255813709854) (lf 33538661834773) (lf 33538661834773)) (node (lf 942163) (lf 1004384089891045384) (lf 942163) (lf 942163))) (node (node (lf 40133852274697) (lf 3227913) (lf 8707745985290935238668) (lf 40133852274697)) (node (lf 8412526037914533249156) (lf 756683910288834576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399648923) (lf 9371765736944066543656) (lf 103916399648923) (lf 103916399648923)) (node (lf 778333) (lf 122605479116820) (lf 778333) (lf 778333))) (node (node (lf 87420906365067) (lf 3162419) (lf 747687708834709540) (lf 87420906365067)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172896167502018) (lf 100067235512366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 1099000915765919782) (lf 942147) (lf 942147))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 9002758795676143108132) (lf 7748434236364146507923)) (node (lf 25841409253391) (lf 837764092583575580) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 954863184614424630) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541313192) (lf 1099005866588143720) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1335435) (lf 17114783975) (lf 9002677717688710758412) (lf 1335435)) (node (lf 10551960982613777367054) (lf 1144021520219095098) (lf 9002857882564526833714) (lf 10551960982613777367054)) (node (lf 103915996995749) (lf 6863008537417445982238) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 1004417075240370184) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 6198790635083801870468) (lf 3522833) (lf 792711603903922190) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094124077) (lf 8265096200508301541416) (lf 4094124077) (lf 4094124077)) (node (lf 1728715) (lf 116010423418930) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574581174410) (lf 3178813) (lf 1044926383753330726) (lf 7600842271574581174410)) (node (lf 59926403964941) (lf 6863008534118911098904) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 123156980039726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 1004400585250062384) (lf 1597603) (lf 1597603))) (node (node (lf 117110136283269) (lf 3309933) (lf 9002812838871671652388) (lf 117110136283269)) (node (lf 131403384971431) (lf 98964099989532) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 113262180548666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 6493893499862860808200) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 9463472261) (lf 1144052310303654074) (lf 6493992581253686394892) (lf 9463472261)) (node (lf 123705863905425) (lf 123158389522528) (lf 8781587031169715273788) (lf 123705863905425)) (node (lf 34638307680295) (lf 8265096195010743402526) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1099000914021089292) (lf 1777875) (lf 1777875))) (node (node (lf 11476787339) (lf 3490077) (lf 1062937482922655764) (lf 11476787339)) (node (lf 92919941079177) (lf 7822320286348798918672) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705583) (lf 7379535393577343860780) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241755165) (lf 1004400584444756004) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389090457605750792) (lf 3293511) (lf 1044931881311469616) (lf 10035389090457605750792)) (node (lf 95119232770189) (lf 112160387203096) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 900818889574252596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1071972721737187378) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671546515) (lf 3539321) (lf 7674638259462424887334) (lf 10671546515)) (node (lf 1369121227842879504) (lf 109959216431132) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8191291231262545068174) (lf 116561655005256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 1062937482117349384) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 79187223900077411688054791) (lf 1040481) (lf 6567833600744187363340) (lf 79187223900077411688054791)) (node (lf 88255274414894044227608610) (lf 9663905808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1499289) (lf 95668786282536) (lf 1499289) (lf 1499289)) (node (lf 6510288981) (lf 1062965520066510862) (lf 6510288981) (lf 6510288981))) (node (node (lf 95117487743109) (lf 3227943) (lf 9002776801278559600660) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 10200776728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1004399485067329574) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114910844559501) (lf 3391829) (lf 107762877497406) (lf 114910844559501)) (node (lf 8707655931444491223180) (lf 819741997224149020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 12080578612) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 127558314950718) (lf 16577847527) (lf 16577847527))) (node (node (lf 88520954912905) (lf 1008895936929988632) (lf 6936768498711723900970) (lf 88520954912905)) (node (lf 92484965266054652776169490) (lf 139646433427484) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573325) (lf 123159127523406) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 765686707604766728) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 548883) (lf 134706416615636) (lf 9002947931467330224136) (lf 548883)) (node (lf 837756402512576650) (lf 12080930868) (lf 7674692308155511570480) (lf 837756402512576650)) (node (lf 64324987412501) (lf 6715398556030482104350) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 950350789967396872) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 738678309348737038) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 7527046280379342618640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001260109995) (lf 102265856147496) (lf 138001260109995) (lf 138001260109995)) (node (lf 778267) (lf 1062965520469164052) (lf 778267) (lf 778267))) (node (node (lf 96216999387271) (lf 3424565) (lf 846766900637040676) (lf 96216999387271)) (node (lf 8633913990596238000266) (lf 8264916047727113371672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172895966150788) (lf 102266258800686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 950362886877184042) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3162467) (lf 765702100767555620) (lf 29139004497941)) (node (lf 61026049810447) (lf 1008900880973791260) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 12214796342) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 1099008066416705644) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 7158066364012550996100) (lf 8121147497) (lf 792721504743063564) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 13691805772) (lf 882808885621538876) (lf 87421577519247)) (node (lf 12685058213) (lf 9371765731446508404766) (lf 12685058213) (lf 12685058213)) (node (lf 9002984002601856041108) (lf 1062972116733624328) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7379454317793767399558) (lf 3277077) (lf 8560136005003482988558) (lf 7379454317793767399558)) (node (lf 26940786663461) (lf 98965710602256) (lf 26940786663461) (lf 26940786663461)) (node (lf 4094074909) (lf 1008898683561574440) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 10738098238) (lf 1663131) (lf 1663131))) (node (node (lf 9346855575561) (lf 3162431) (lf 846770199171924010) (lf 9346855575561)) (node (lf 33538393350157) (lf 819738703118647320) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 1144009971320422446) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1044957720908464176) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230218758660702340) (lf 3244399) (lf 8560136017098110894116) (lf 7822230218758660702340)) (node (lf 1071953480082866342) (lf 927841584031383580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1695823) (lf 954865383637680186) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 720657313366704136) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 10000375941) (lf 7852630077) (lf 8560027917512914272268) (lf 10000375941)) (node (lf 303139) (lf 1597560) (lf 9003056046445689634876) (lf 303139)) (node (lf 11437512784544503480342) (lf 1008893186003435550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777815) (lf 950350790370050062) (lf 1777815) (lf 1777815))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 6272631656766815633428) (lf 7453250302387237781643)) (node (lf 128104984289447) (lf 9371864802941729341456) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216672799) (lf 8264979109117012951084) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 122606552858660) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015053) (lf 3457353) (lf 846774597218435122) (lf 97316511015053)) (node (lf 130303739125901) (lf 113259898847256) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 918833288083767348) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 950367286131720252) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282159239) (lf 3416479) (lf 846767993571999782) (lf 12282159239)) (node (lf 97318524526737) (lf 112158239719452) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 13503584176538181550126) (lf 6936714436824497684488) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 8560081960708442816524) (lf 10134610055)) (node (lf 99517413531813) (lf 6420178585559972954128) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148088985) (lf 6862999535715749363752) (lf 12148088985) (lf 12148088985)) (node (lf 8120967257) (lf 1098994317085540366) (lf 8120967257) (lf 8120967257))) (node (node (lf 774698310208405636) (lf 3162411) (lf 8560081965106489327636) (lf 774698310208405636)) (node (lf 58827831894059) (lf 7526983234382605828120) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681079912863791333380) (lf 1008900882584829996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 1004406082137194534) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 6493974569610265067656) (lf 3539285) (lf 130852622024766) (lf 6493974569610265067656)) (node (lf 1433647) (lf 86869471903772) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 102266795671606) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 130856849883198) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805780617) (lf 112163272884252) (lf 9002803834970951778346) (lf 10805780617)) (node (lf 92487031319406406267060242) (lf 7600815249972386922526) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 7674638242969750470664) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204357) (lf 1103514964915290292) (lf 6936615359831718608908) (lf 1204357)) (node (lf 10478164998020038606868) (lf 12214255651) (lf 9002857881465015205936) (lf 10478164998020038606868)) (node (lf 64324987297813) (lf 783713204634501150) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1004399483054063624) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 84122371432583) (lf 3326221) (lf 936836692953399310) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 774698308798349328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126003273486385306) (lf 109962437656616) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827037) (lf 1098959680724262932) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3408183) (lf 1044925284241702948) (lf 113811198713999)) (node (lf 33538393350187) (lf 7379481339386699038744) (lf 33538393350187) (lf 33538393350187)) (node (lf 98531217785703672605851654) (lf 900815591039369262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 950367284923760682) (lf 1990887) (lf 1990887))) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 6936768495413189017636) (lf 83417800140907063963435012)) (node (lf 61027123585039) (lf 918829986595848220) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510062301325) (lf 109963645616186) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 6124949611188743929864) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483101701) (lf 1040507) (lf 882793497290637324) (lf 2483101701)) (node (lf 999887088878010510) (lf 1008922877850550356) (lf 1071960072789671996) (lf 999887088878010510)) (node (lf 16443154597) (lf 837756400163045406) (lf 16443154597) (lf 16443154597)) (node (lf 729159) (lf 122606285062156) (lf 729159) (lf 729159))) (node (node (lf 2885787659) (lf 3424537) (lf 738678309751390228) (lf 2885787659)) (node (lf 57727649128487) (lf 100065222246416) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685107373) (lf 1144006672785539112) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 127558315409512) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898505) (lf 3350935) (lf 1062942981286101034) (lf 44531361898505)) (node (lf 59927477723173) (lf 837753101628162072) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 819754096281436212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 1099000916437008432) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080579607) (lf 3277173) (lf 1062939679261179940) (lf 2080579607)) (node (lf 1450033) (lf 100063611633692) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 12483231802) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233580) (lf 738678308946083848) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 13221666949) (lf 8523735103) (lf 6936723446222775697420) (lf 13221666949)) (node (lf 1351843) (lf 6420151563962208682000) (lf 9003074065242245660740) (lf 1351843)) (node (lf 12282290327) (lf 1144001175227400222) (lf 12282290327) (lf 12282290327)) (node (lf 1827015) (lf 1004399483456716814) (lf 1827015) (lf 1827015))) (node (node (lf 42334217707533) (lf 3178789) (lf 8560027921910960783380) (lf 42334217707533)) (node (lf 11879653541) (lf 123154966773776) (lf 11879653541) (lf 11879653541)) (node (lf 1548465) (lf 7527172396562072010796) (lf 1548465) (lf 1548465)) (node (lf 1040479) (lf 1044957720103157796) (lf 1040479) (lf 1040479))) (node (node (lf 114908697059465) (lf 3490125) (lf 1098976176351641650) (lf 114908697059465)) (node (lf 130304812916909) (lf 123155503644696) (lf 130304812916909) (lf 130304812916909)) (node (lf 7969930299079227113608) (lf 927840487338524724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1062965523153518652) (lf 1892455) (lf 1892455))) (node (node (lf 1261056275853262868) (lf 3383707) (lf 8707709970787567370278) (lf 1261056275853262868)) (node (lf 11879686313) (lf 1008922871206674460) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412361) (lf 8265096220299510841420) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 8781388844198808289288) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 846753699920838668) (lf 13356032135)) (node (lf 125905424130181) (lf 711647914015047696) (lf 125905424130181) (lf 125905424130181)) (node (lf 34638710399027) (lf 98967321215016) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 1004392886789505044) (lf 8120901657) (lf 8120901657))) (node (node (lf 918828891447050372) (lf 3309867) (lf 9002812830075578630164) (lf 918828891447050372)) (node (lf 90068884532266470469812234) (lf 711652312061558808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 1144008871808794668) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 950373881725190182) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 3473751) (lf 1099008062188847212) (lf 1204243)) (node (lf 61026184060971) (lf 918826688060915740) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 8265060179407863906358) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757368004680) (lf 1044951125180874820) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7969714099905612644488) (lf 1597468) (lf 7674692304856976687146) (lf 7969714099905612644488)) (node (lf 133603213598867) (lf 756691606870229022) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 15033368672) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 846751500897583112) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 90117) (lf 8121131061) (lf 8781496930589865377800) (lf 90117)) (node (lf 3959660571) (lf 13087637548) (lf 8707908131370195288106) (lf 3959660571)) (node (lf 8929061901273685835922) (lf 7379472335485979164702) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229187940496) (lf 950337595827666952) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 40134925950983) (lf 3350935) (lf 8781496932788888633356) (lf 40134925950983)) (node (lf 6641602578041397330052) (lf 7527028265980833103888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94905178124558541550600218) (lf 8264961092519480180776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 950357387842568212) (lf 15101272217) (lf 15101272217))) (node (node (lf 43433863553039) (lf 3244337) (lf 1098959680723992596) (lf 43433863553039)) (node (lf 102815948431499) (lf 6862945483724127797272) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747289221) (lf 9371756733043346669614) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 1071972720931880998) (lf 843843) (lf 843843))) (node (node (lf 12013707411) (lf 3539291) (lf 7674593222366639472676) (lf 12013707411)) (node (lf 61027123601455) (lf 1144006672784883740) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 927841586850152502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 1099000917779185732) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1335431) (lf 7986896951) (lf 6936642381429482881036) (lf 1335431)) (node (lf 10551960965571011592206) (lf 1008913531397734458) (lf 846774590641766450) (lf 10551960965571011592206)) (node (lf 12148170917) (lf 98966650126366) (lf 12148170917) (lf 12148170917)) (node (lf 134704738771093) (lf 116007604043784) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110512261111941) (lf 3408145) (lf 9002758783581515202574) (lf 110512261111941)) (node (lf 127005338427527) (lf 7379481334988652527632) (lf 127005338427527) (lf 127005338427527)) (node (lf 33539064504349) (lf 918826691014000680) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827019) (lf 122606687879206) (lf 1827019) (lf 1827019))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 801732003874881574) (lf 6420178585566483398790)) (node (lf 59926403964965) (lf 98966247473176) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 9371873826633658515502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1071972721200316458) (lf 1925283) (lf 1925283))) (node (node (lf 117110136283283) (lf 3178861) (lf 6936777502612443775012) (lf 117110136283283)) (node (lf 131403519221927) (lf 918833285130780700) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 918836586618650682) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483200005) (lf 17114816699) (lf 1098966279404814348) (lf 2483200005)) (node (lf 123705863954577) (lf 123153356161059) (lf 9002893916859104002108) (lf 123705863954577)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 950362884863918092) (lf 581655) (lf 581655))) (node (node (lf 11476770955) (lf 3391773) (lf 846764700808478740) (lf 11476770955)) (node (lf 57727649128457) (lf 102264245534736) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638576148511) (lf 98967589650476) (lf 34638576148511) (lf 34638576148511)) (node (lf 761941) (lf 950352990869733412) (lf 761941) (lf 761941))) (node (node (lf 44533509398537) (lf 3260741) (lf 96767761170480) (lf 44533509398537)) (node (lf 97318390292621) (lf 900803496411463704) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 950373882530496562) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671562903) (lf 3424633) (lf 6936741474914936373286) (lf 10671562903)) (node (lf 11215841098488869093392) (lf 12482723868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532717199) (lf 918844283200045128) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 87970057535496) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617319431) (lf 140204243271902) (lf 765688906628022284) (lf 2617319431)) (node (lf 29140078370853) (lf 9371630615761105649680) (lf 29140078370853) (lf 29140078370853)) (node (lf 12282405033) (lf 7527055300772736909352) (lf 12282405033) (lf 12282405033)) (node (lf 2023575) (lf 122605076463630) (lf 2023575) (lf 2023575))) (node (node (lf 81000834017453136398098436) (lf 3326245) (lf 6494019607249497178132) (lf 81000834017453136398098436)) (node (lf 128104447385737) (lf 711652306021744664) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1099000915631702052) (lf 1826975) (lf 1826975))) (node (node (lf 114908697043081) (lf 3539279) (lf 1062952876890751036) (lf 114908697043081)) (node (lf 130304812884109) (lf 1143997876692516888) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1098994320172548156) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520954929289) (lf 810737553325326360) (lf 8781695105466144456742) (lf 88520954929289)) (node (lf 32439284441139) (lf 1144037459110920220) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 13691191372) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696787118) (lf 8781397851398063046664) (lf 1144045712696787118) (lf 1144045712696787118))))) (node (node (node (node (lf 155655) (lf 7852433461) (lf 8560226073697495678984) (lf 155655)) (node (lf 12550660251) (lf 954862087988478004) (lf 9002812845468741419056) (lf 12550660251)) (node (lf 64325524299827) (lf 94568603549726) (lf 64325524299827) (lf 64325524299827)) (node (lf 679955) (lf 122606285029384) (lf 679955) (lf 679955))) (node (node (lf 40134926016521) (lf 3293449) (lf 8707908114877520871436) (lf 40134926016521)) (node (lf 8412526040113556504708) (lf 9371702673355143708688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138001394393267) (lf 7379535391378320605224) (lf 138001394393267) (lf 138001394393267)) (node (lf 761931) (lf 950367283447365652) (lf 761931) (lf 761931))) (node (node (lf 96216999387275) (lf 3195187) (lf 765702107344224292) (lf 96216999387275)) (node (lf 6862972516324592599178) (lf 756688308335345688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7822338331541218279556) (lf 9371765740242601426990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 950356289807319082) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3440993) (lf 6494019616045590200356) (lf 1220629)) (node (lf 61026049810471) (lf 900814488306286620) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 123157516910646) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108407095464) (lf 1099005867393450088) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 1597579) (lf 17114783927) (lf 738678309214519308) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 1062947375842574386) (lf 86441664369572064459407374)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1044951121154342920) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7379382255801213173892) (lf 3358995) (lf 846754799432466446) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 783705508053106704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094124061) (lf 116559507521576) (lf 4094124061) (lf 4094124061)) (node (lf 2056403) (lf 122607493185586) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581174406) (lf 3244349) (lf 1071947981517602854) (lf 7600842271574581174406)) (node (lf 33538393350181) (lf 7822239225953552613400) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 1008901982096457774) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 950362887279837232) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 810731505810817156) (lf 3342701) (lf 846766894060372004) (lf 810731505810817156)) (node (lf 131403384971407) (lf 1144013269854748700) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 927843785873408058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6936615357632695353352) (lf 1941613) (lf 1941613)))) (node (node (node (lf 10000343173) (lf 958573) (lf 6567779557548658819084) (lf 10000343173)) (node (lf 15100813465) (lf 1144037461594194016) (lf 9002947960054632546364) (lf 15100813465)) (node (lf 65425170161703) (lf 116558836432926) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827033) (lf 950340894765252622) (lf 1827033) (lf 1827033))) (node (node (lf 13624270987) (lf 3522845) (lf 1071944682177413140) (lf 13624270987)) (node (lf 128104447402149) (lf 109960827043856) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705567) (lf 7527109346167288709164) (lf 69823216705567) (lf 69823216705567)) (node (lf 761885) (lf 950362886474530852) (lf 761885) (lf 761885))) (node (node (lf 10035389090457605734408) (lf 3375433) (lf 1062946279820984368) (lf 10035389090457605734408)) (node (lf 130303739125925) (lf 918817894920978456) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7822338320538517733428) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 1098994319501459506) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282159251) (lf 3187075) (lf 8560081975002093977638) (lf 12282159251)) (node (lf 1369121227842846736) (lf 1144024264971190300) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781650092566125297806) (lf 123158724870216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538450182190) (lf 1098966279136378888) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 9597689991) (lf 8523817057) (lf 6936768482219049484300) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 79172890492944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12282306713) (lf 783718702192640040) (lf 12282306713) (lf 12282306713)) (node (lf 5973385289) (lf 1062972117136277518) (lf 5973385289) (lf 5973385289))) (node (node (lf 112709673787525) (lf 3260711) (lf 6567833605142233874452) (lf 112709673787525)) (node (lf 1400875) (lf 83570937004056) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 954857687056285740) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 950357389050527782) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97317584773257) (lf 3424597) (lf 114359947362366) (lf 97317584773257)) (node (lf 8707709976289488486540) (lf 954849988058529820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 139650057355316) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 129756532932670) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805780629) (lf 1008913529116033048) (lf 792726997066711082) (lf 10805780629)) (node (lf 92487031319406406334308386) (lf 6420223629252828135454) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858316945) (lf 1008919574282502222) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 7674611221371986198536) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134706416615604) (lf 8781695088973470040072) (lf 77978150488493595035746308)) (node (lf 33537050976269) (lf 98966986227764) (lf 8560136023695180660784) (lf 33537050976269)) (node (lf 33538661720085) (lf 6862972508620426952734) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1004393985495842824) (lf 1728659) (lf 1728659))) (node (node (lf 79791760605869319544422404) (lf 3244301) (lf 792721504877281294) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 7600833256674315042832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 846779546229620890) (lf 837761897721184296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 614427) (lf 1062972117538930708) (lf 614427) (lf 614427))) (node (node (lf 113809185431687) (lf 3506485) (lf 90170691403812) (lf 113809185431687)) (node (lf 8633913991695749628042) (lf 94568200896536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630279) (lf 837765196256067630) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1004406082405629994) (lf 1876163) (lf 1876163))) (node (node (lf 46731190542357) (lf 3195235) (lf 8707628904894762926116) (lf 46731190542357)) (node (lf 34637770711055) (lf 11543085084) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 139650191573046) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1099009165123027054) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1089541) (lf 8121131113) (lf 801728703997820940) (lf 1089541)) (node (lf 8191075032088930599054) (lf 112163273244748) (lf 936852081955291196) (lf 8191075032088930599054)) (node (lf 12685058197) (lf 7822257243650597011486) (lf 12685058197) (lf 12685058197)) (node (lf 9003002017000365523092) (lf 1071972718918615048) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379454317793767399556) (lf 3293461) (lf 8707709957593427836942) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 810727105817378832) (lf 22542605918217) (lf 22542605918217)) (node (lf 4094009373) (lf 9371954888128416448552) (lf 4094009373) (lf 4094009373)) (node (lf 2056347) (lf 14161281086) (lf 2056347) (lf 2056347))) (node (node (lf 26939175854093) (lf 3211583) (lf 93469226287146) (lf 26939175854093)) (node (lf 59927477755949) (lf 9371765728147973521432) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933166948361) (lf 6863008549512073887796) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 1062965522348212272) (lf 7047258181) (lf 7047258181))) (node (node (lf 954862087049461892) (lf 3285391) (lf 8707709969688055742500) (lf 954862087049461892)) (node (lf 1071953480082866318) (lf 954863182198259740) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 44535523106831) (lf 123157785346106) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 6936642379230459625480) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 11074117765) (lf 14020074998952721350716) (lf 8707601870102859120652) (lf 11074117765)) (node (lf 319523) (lf 17047249022) (lf 8781713131959281877052) (lf 319523)) (node (lf 12282388647) (lf 9371954882630858309662) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 1004393985898496014) (lf 1728711) (lf 1728711))) (node (node (lf 1155085) (lf 3473695) (lf 6493992585651732906004) (lf 1155085)) (node (lf 11342766217) (lf 113259361976336) (lf 11342766217) (lf 11342766217)) (node (lf 69823216607263) (lf 102266124582956) (lf 69823216607263) (lf 69823216607263)) (node (lf 123160135106764) (lf 950367284521107492) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 114908697059469) (lf 3375437) (lf 97867272798258) (lf 114908697059469)) (node (lf 103915728511141) (lf 8265096191712208519192) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 9371864822732938641460) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1044951124644003900) (lf 16443547813) (lf 16443547813))) (node (node (lf 1253401) (lf 3441021) (lf 7231970444888118886438) (lf 1253401)) (node (lf 11879702697) (lf 1144026463994478620) (lf 11879702697) (lf 11879702697)) (node (lf 44535523156041) (lf 1144024264971583560) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 7674584199774221926408) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 8707655913298387664908) (lf 11208351879)) (node (lf 95119098552453) (lf 6715326490739862650896) (lf 95119098552453) (lf 95119098552453)) (node (lf 1384601) (lf 7527082322370501181480) (lf 1384601) (lf 1384601)) (node (lf 6510288921) (lf 116009215361044) (lf 6510288921) (lf 6510288921))) (node (node (lf 918813498284261508) (lf 3195179) (lf 8707655917696434176020) (lf 918813498284261508)) (node (lf 90067113590792198824411146) (lf 7822131139562495524888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 116009617309734) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7674638247921714299016) (lf 3359063) (lf 134151156957246) (lf 7674638247921714299016)) (node (lf 26941189349415) (lf 1144001175226662940) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 837769594302578742) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 134154579509310) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 119307817394313) (lf 116561319460892) (lf 8707664936990316838954) (lf 119307817394313)) (node (lf 102816619602099) (lf 7822176178857304195102) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085556937) (lf 1008922872817385556) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846348531) (lf 8560081958509419560968) (lf 16846348531) (lf 16846348531))))) (node (node (node (node (lf 1335429) (lf 134705476960436) (lf 720657313635139596) (lf 1335429)) (node (lf 10478164998020038606860) (lf 12215148598) (lf 1062946276330946608) (lf 10478164998020038606860)) (node (lf 11363464594523139899412) (lf 9371729702649489375262) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762089264516544363790356) (lf 950357387037261832) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187370119) (lf 3162383) (lf 1098966279539032078) (lf 110511187370119)) (node (lf 100617059377319) (lf 9371720687753653223440) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224218816401005428890) (lf 900812292504485928) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 1099000914557960212) (lf 1810643) (lf 1810643))) (node (node (lf 96217938911371) (lf 3424567) (lf 1062939682751217700) (lf 96217938911371)) (node (lf 26941055131661) (lf 8264925054926368129048) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 112161863598126) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 950373881993625642) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 792723698531827748) (lf 83418980840614172431630340)) (node (lf 97318524510375) (lf 11677319196) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 900822188109135930) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 6493884492663606050824) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 4630585349) (lf 1007675) (lf 936836692819181580) (lf 4630585349)) (node (lf 999886538786652302) (lf 14228676692) (lf 7674728343549600366652) (lf 999886538786652302)) (node (lf 16443154581) (lf 9371783745845017919518) (lf 16443154581) (lf 16443154581)) (node (lf 974937) (lf 1004392886252634124) (lf 974937) (lf 974937))) (node (node (lf 2885804043) (lf 3473689) (lf 747685509006147604) (lf 2885804043)) (node (lf 57727112241161) (lf 819734305072136208) (lf 57727112241161) (lf 57727112241161)) (node (lf 103916399665325) (lf 7600842279266732589100) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321741) (lf 129757338665068) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398543) (lf 3547567) (lf 1071950180540858410) (lf 44533509398543)) (node (lf 59926403915789) (lf 9371783742546483036184) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 8264979113515059462196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 950362887414054962) (lf 7315693605) (lf 7315693605))) (node (node (lf 3691192343) (lf 3309941) (lf 8707908128071660404772) (lf 3691192343)) (node (lf 26941189365801) (lf 1144014369366392860) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 139650460008506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 747685508200841224) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13221798021) (lf 140204578889967) (lf 8560036924712169029644) (lf 13221798021)) (node (lf 1368227) (lf 6862873421732043227152) (lf 9003074085033454960744) (lf 1368227)) (node (lf 16577388711) (lf 94569274638376) (lf 16577388711) (lf 16577388711)) (node (lf 2023647) (lf 950357387439915022) (lf 2023647) (lf 2023647))) (node (node (lf 42334217805837) (lf 3195173) (lf 8707601874500905631764) (lf 42334217805837)) (node (lf 97318121808009) (lf 1008885489422041104) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548449) (lf 109962706092076) (lf 1548449) (lf 1548449)) (node (lf 778271) (lf 1062965521542905892) (lf 778271) (lf 778271))) (node (node (lf 114909770817679) (lf 3539277) (lf 103364830937148) (lf 114909770817679)) (node (lf 130304007577741) (lf 1008889887468552216) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 9371873829932193398836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1062952873400983612) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573011789929414664) (lf 900827137522073616) (lf 8781496947082539794470) (lf 10330573011789929414664)) (node (lf 11879686289) (lf 14227767324) (lf 11879686289) (lf 11879686289)) (node (lf 44535523123217) (lf 116561923440716) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773255855) (lf 6494001586253917896712) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7231970430594467725324) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 9371657637358869921808) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638710399019) (lf 810740299956912168) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 950350790772703252) (lf 15101272277) (lf 15101272277))) (node (node (lf 918828891648401540) (lf 3326251) (lf 846758097967349780) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 9371657641756916432920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713432342661) (lf 6862999539014284247086) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1044951123167608870) (lf 942181) (lf 942181))) (node (node (lf 3422724115) (lf 3359067) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 34637904994343) (lf 954855485616750620) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757368004648) (lf 1062965523690389572) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1269787) (lf 810737553727979550) (lf 8560136020396645777450) (lf 1269787)) (node (lf 6863008549520194945170) (lf 9371702681051725103134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 139653010145376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 7231970428395444469768) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 66528306045013) (lf 9002857859474782650376) (lf 155653)) (node (lf 3959676955) (lf 13087653934) (lf 9003074050948594499626) (lf 3959676955)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1004380791356112904) (lf 1728595) (lf 1728595))) (node (node (lf 13745036271621) (lf 3547567) (lf 9002857861673805905932) (lf 13745036271621)) (node (lf 8412526040113757855906) (lf 7822176171160722800656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94905178115550791936065562) (lf 100066832859176) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564270233) (lf 950362885400789012) (lf 14564270233) (lf 14564270233))) (node (node (lf 43433863667727) (lf 3309873) (lf 9002893894868871446548) (lf 43433863667727)) (node (lf 129205167038635) (lf 7822176175558769311768) (lf 129205167038635) (lf 129205167038635)) (node (lf 125907840311429) (lf 6863008546213539004462) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 1071979318001647654) (lf 942187) (lf 942187))) (node (node (lf 12013723795) (lf 3318163) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 61026184060943) (lf 810742494416699420) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 8265096208204882935862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1049465172316979368) (lf 1062977069569114216) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1597575) (lf 8523800631) (lf 7674512144379207122956) (lf 1597575)) (node (lf 10551960982613777399830) (lf 13087752250) (lf 7674692309255023198258) (lf 10551960982613777399830)) (node (lf 12148170901) (lf 810734802398773278) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 950367282642059272) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110511187435657) (lf 3440913) (lf 6936741461720796839950) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 7600842263873569800208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094124085) (lf 927833890268758056) (lf 4094124085) (lf 4094124085)) (node (lf 2056415) (lf 116009886548010) (lf 2056415) (lf 2056415))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 846768000148668454) (lf 7600770206283894702214)) (node (lf 33538124898317) (lf 810731503863889944) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1071979318270083114) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 3195245) (lf 8560090981101837107236) (lf 117108257235077)) (node (lf 131403519221903) (lf 1008905279020367900) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 9371864826031473524794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 720654014831771656) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630683653) (lf 16846315707) (lf 6125057699778824273932) (lf 4630683653)) (node (lf 15100813471) (lf 123156242038880) (lf 8560226102284798001212) (lf 15100813471)) (node (lf 9002857884217955877012) (lf 918821193455861790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974871) (lf 1044957718492545036) (lf 974871) (lf 974871))) (node (node (lf 13624254603) (lf 3440925) (lf 87970862841876) (lf 13624254603)) (node (lf 97318121824421) (lf 837748703581650960) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216705591) (lf 810742498980167724) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820701) (lf 1004399484933111844) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035389073414974177288) (lf 3293509) (lf 882802294725836848) (lf 10035389073414974177288)) (node (lf 130304007577771) (lf 7822338305145354944536) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1044951123972915250) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893319) (lf 3449251) (lf 6936768496512700645414) (lf 10268893319)) (node (lf 1369121227842879528) (lf 102262634922012) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 131405532684431) (lf 113263120072776) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 936836692550746120) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 2617368583) (lf 1148555360443678942) (lf 8707628891700623392780) (lf 2617368583)) (node (lf 55528894308389) (lf 756683904920027152) (lf 55528894308389) (lf 55528894308389)) (node (lf 12282405017) (lf 7600842277067709333544) (lf 12282405017) (lf 12282405017)) (node (lf 9076798002143725928598) (lf 1044951121556996110) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 95117487743115) (lf 3162407) (lf 6936741465019331723284) (lf 95117487743115)) (node (lf 11879653513) (lf 819738698689249304) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 113261241024556) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 950352991003951142) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773261) (lf 3244369) (lf 1071960076145508412) (lf 97317584773261)) (node (lf 6936768500368374268044) (lf 756691601501437980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 1008905280631341108) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1099000917242314812) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805780631) (lf 819744752580083736) (lf 9003056034351061729318) (lf 10805780631)) (node (lf 63225878454323) (lf 983068) (lf 63225878454323) (lf 63225878454323)) (node (lf 12396576851988690042896) (lf 139651667968076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712428351662) (lf 6494019600652427411464) (lf 1144045712428351662) (lf 1144045712428351662))))) (node (node (node (node (lf 155659) (lf 112434528969722038816768052) (lf 8707800026287440527368) (lf 155659)) (node (lf 12550627475) (lf 954870335466537012) (lf 846773491130138672) (lf 12550627475)) (node (lf 29140480991253) (lf 774706005379743774) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 950349690455752712) (lf 1745107) (lf 1745107))) (node (node (lf 40134926082057) (lf 3326217) (lf 9003074034455920082956) (lf 40134926082057)) (node (lf 1368103) (lf 6420241635954756255760) (lf 1368103) (lf 1368103)) (node (lf 103916399583387) (lf 7822257249148155150376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007709) (lf 1044951121959649300) (lf 1007709) (lf 1007709))) (node (node (lf 113809185431691) (lf 3227955) (lf 792723705108496420) (lf 113809185431691)) (node (lf 8633913991695816810658) (lf 9371702677753190219800) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412634141899923931268) (lf 7600896323561772761134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1004399485335765034) (lf 1892581) (lf 1892581))) (node (node (lf 15944596496403) (lf 3514795) (lf 6567806592340562624548) (lf 15944596496403)) (node (lf 34637770743823) (lf 918828887084204060) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886871749) (lf 1008906380142968886) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1071986468652433516) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1335443) (lf 16577781943) (lf 747685508469276684) (lf 1335443)) (node (lf 88521357615247) (lf 1008916280780783688) (lf 9002893911361545863218) (lf 88521357615247)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 1044957718224109576) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7231970431693979353102) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 9371729694952907980816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33538661785629) (lf 9371900844932887904296) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728667) (lf 103364831109180) (lf 1728667) (lf 1728667))) (node (node (lf 7600842271574514024582) (lf 3277117) (lf 792727003643379754) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 8264961083723387158552) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 9371954891426951331886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1004406082808283184) (lf 1876069) (lf 1876069))) (node (node (lf 954846693886673028) (lf 3162479) (lf 7231970443788607258660) (lf 954846693886673028)) (node (lf 131403384938639) (lf 837769590141796380) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 8265096210403906191418) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564993069) (lf 639585918038163464) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 11074084997) (lf 958525) (lf 6936714439023520940044) (lf 11074084997)) (node (lf 15100813457) (lf 1144037463741677664) (lf 8707908141265799938108) (lf 15100813457)) (node (lf 11437512784544503578646) (lf 954849990474891294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 950349690858405902) (lf 1777863) (lf 1777863))) (node (node (lf 11476885643) (lf 3359007) (lf 1098966279941685268) (lf 11476885643)) (node (lf 11879653543) (lf 900799098364952592) (lf 11879653543) (lf 11879653543)) (node (lf 34638307647519) (lf 7600896322462261133356) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 1004406082002976804) (lf 15101305045) (lf 15101305045))) (node (node (lf 79724190736521) (lf 3408201) (lf 1071953479075741744) (lf 79724190736521)) (node (lf 103915460059277) (lf 9371864807339775852568) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 116011093704764) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546503) (lf 3219847) (lf 9002803832771928522790) (lf 10671546503)) (node (lf 1369121227708629008) (lf 1008918473160097820) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781650092566125265038) (lf 1008916275747618888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503516619794991923246) (lf 6125057697579801018376) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 10134560903) (lf 991329) (lf 792710504392294412) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 1143993478645252112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1482921) (lf 9371729708147047514152) (lf 1482921) (lf 1482921)) (node (lf 8120901717) (lf 1071972719321268238) (lf 8120901717) (lf 8120901717))) (node (node (lf 112711552868493) (lf 3309863) (lf 6936768486617095995412) (lf 112711552868493)) (node (lf 32438747504683) (lf 6198817661073102192664) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 9371900847131911159852) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1004400584578973734) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114909770817673) (lf 3473749) (lf 127554087092286) (lf 114909770817673)) (node (lf 8707709974640019669132) (lf 1008893184392282140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 1144013269855305780) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 129757338239038) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876937) (lf 10939990040) (lf 8560081977201117233194) (lf 10268876937)) (node (lf 92487031301390908245950482) (lf 6715371534432717832222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 13825409102) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 6936768480020026228744) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1106053) (lf 134706416484532) (lf 9003074032256896827400) (lf 1106053)) (node (lf 10478020865789331144716) (lf 1008906383028650038) (lf 8707709976285125509168) (lf 10478020865789331144716)) (node (lf 64325524299813) (lf 8264925058224903012382) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 950352988990685192) (lf 1744981) (lf 1744981))) (node (node (lf 79791760605869320014209030) (lf 3260685) (lf 846764700405825550) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 8264916043329066860560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126003273486450858) (lf 9371783751342576058408) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1007643) (lf 1071972719723921428) (lf 1007643) (lf 1007643))) (node (node (lf 96217938927759) (lf 3522869) (lf 882795697656070180) (lf 96217938927759)) (node (lf 1417261) (lf 774702706844860440) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 9371783754641110941742) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 116009885745194) (lf 1876131) (lf 1876131))) (node (node (lf 46732801155093) (lf 3228003) (lf 9002776810074652622884) (lf 46732801155093)) (node (lf 61027123585063) (lf 94566053412892) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 1144014369366933558) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255266859) (lf 720652915320127496) (lf 8255266859) (lf 8255266859)))) (node (node (node (lf 872488965) (lf 13872496543863466164312) (lf 846764700271607820) (lf 872488965)) (node (lf 999887088878043286) (lf 1144026468625399884) (lf 1044938474622795836) (lf 999887088878043286)) (node (lf 16443220149) (lf 8264979101420431556638) (lf 16443220149) (lf 16443220149)) (node (lf 729171) (lf 1098994316682887176) (lf 729171) (lf 729171))) (node (node (lf 1138699) (lf 3375385) (lf 8781496933888400261134) (lf 1138699)) (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 11658617006051033448476) (lf 11275272232) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9224371956932425629850) (lf 116011631378500) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44531361898509) (lf 3244351) (lf 882798996190953514) (lf 44531361898509)) (node (lf 59926672416781) (lf 7379535382582227583000) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1062972119417978928) (lf 7047258149) (lf 7047258149))) (node (node (lf 954862087250813060) (lf 3342703) (lf 8781496945983028166692) (lf 954862087250813060)) (node (lf 1071953480082833550) (lf 1008906378532012060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028331806735) (lf 1008908579166224442) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 7674512142180183867400) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 13221601413) (lf 2089087) (lf 9002749775282748817420) (lf 13221601413)) (node (lf 352291) (lf 139648916504696) (lf 9003074060844199149628) (lf 352291)) (node (lf 12282388631) (lf 10604183582) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635))) (node (node (lf 24740957921293) (lf 3490079) (lf 6567779561946705330196) (lf 24740957921293)) (node (lf 15637749927) (lf 116557896908816) (lf 15637749927) (lf 15637749927)) (node (lf 11732696719070832541742) (lf 837764096744439852) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 794719) (lf 950373881590972452) (lf 794719) (lf 794719))) (node (node (lf 88520417992841) (lf 3391821) (lf 1044932980823097394) (lf 88520417992841)) (node (lf 97318390243469) (lf 116558433779736) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 8265069185507607035956) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1044957721713770556) (lf 15369543845) (lf 15369543845))) (node (node (lf 1261021641035644936) (lf 3506557) (lf 7674692302657953431590) (lf 1261021641035644936)) (node (lf 97318524493969) (lf 13825064988) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750412365) (lf 113263388508236) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 8560027915313891016712) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9002803818478277361676) (lf 13355835527)) (node (lf 125905692598437) (lf 6862900443329807499280) (lf 125905692598437) (lf 125905692598437)) (node (lf 100067639099544) (lf 7822230227550390878248) (lf 100067639099544) (lf 100067639099544)) (node (lf 8120901705) (lf 122606285127700) (lf 8120901705) (lf 8120901705))) (node (node (lf 7527046280383705464964) (lf 3244331) (lf 9002803822876323872788) (lf 7527046280383705464964)) (node (lf 90068884532267570048622626) (lf 8264852997332330070040) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 11543707692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 122606687076390) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7674638256168252850312) (lf 3408215) (lf 1098986071956291652) (lf 7674638256168252850312)) (node (lf 34637904994347) (lf 783718697226534940) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 9371783759039157452854) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 134155384815678) (lf 1908841) (lf 1908841))) (node (node (lf 14563942553) (lf 123156241842204) (lf 846770192595255338) (lf 14563942553)) (node (lf 102816485367955) (lf 8264898036627138740254) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724066449) (lf 14228062292) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 8707655911099364409352) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 2023543) (lf 6051198665889813790732) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 12214362166) (lf 8707746005082144538672) (lf 85837127663780156267462668)) (node (lf 11363716799950764785684) (lf 6715425577628246376478) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 1004400582565707784) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 84122371432581) (lf 3211535) (lf 6936714440123032567822) (lf 84122371432581)) (node (lf 127005338443943) (lf 6641611572038928285712) (lf 127005338443943) (lf 127005338443943)) (node (lf 1126002723126591642) (lf 7822338313941447966760) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 116009483894820) (lf 1810635) (lf 1810635))) (node (node (lf 96217938911367) (lf 3506487) (lf 1098968479770247204) (lf 96217938911367)) (node (lf 59926672416811) (lf 95667712540696) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 9371864819434403758126) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 1044951123436044330) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840616371454885892) (lf 3228009) (lf 8560081973902582349860) (lf 83418980840616371454885892)) (node (lf 97318524510351) (lf 95665565057052) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 9371846811632964010042) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 6936606350433440595976) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 1044923083876270092) (lf 1409392645)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 8560172059089269456956) (lf 88521357598865)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 1004393985764278284) (lf 729111) (lf 729111))) (node (node (lf 5033517067) (lf 3490073) (lf 765699907515662356) (lf 5033517067)) (node (lf 26940786647049) (lf 9371765723749927010320) (lf 26940786647049) (lf 26940786647049)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 134151156957279) (lf 794717) (lf 794717))) (node (node (lf 26939175837705) (lf 3178821) (lf 1098971778305130538) (lf 26939175837705)) (node (lf 59927477723149) (lf 7822320290746845429784) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877768) (lf 102266661453876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 116010422616114) (lf 7852564549) (lf 7852564549))) (node (node (lf 3691241495) (lf 3252619) (lf 8781695104366632828964) (lf 3691241495)) (node (lf 26941189365777) (lf 918836583665713180) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 1144016568390189114) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833036972) (lf 765699906710355976) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678942) (lf 6494019602851450667020) (lf 7231862348606289805445)) (node (lf 1400995) (lf 7822104113566684741648) (lf 1400995) (lf 1400995)) (node (lf 135801968418983) (lf 6715398561528040243240) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 950362884998135822) (lf 1826967) (lf 1826967))) (node (node (lf 80999653353768227677749252) (lf 3227941) (lf 9002749779680795328532) (lf 80999653353768227677749252)) (node (lf 128104984289445) (lf 9664659472) (lf 128104984289445) (lf 128104984289445)) (node (lf 12685025441) (lf 900814491527741484) (lf 12685025441) (lf 12685025441)) (node (lf 1843423) (lf 1062972118612672548) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559503) (lf 3359055) (lf 882808891795603516) (lf 114910844559503)) (node (lf 103915460010125) (lf 9371954879332323426328) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 8265096207105371308084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 1062972120223285308) (lf 7047274535) (lf 7047274535))) (node (node (lf 1261056275853262856) (lf 1008913528579162128) (lf 9002857875967457067046) (lf 1261056275853262856)) (node (lf 11879653521) (lf 116556286296092) (lf 11879653521) (lf 11879653521)) (node (lf 53331750412305) (lf 954875279242330188) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 6936723444023752441864) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1122313) (lf 3293443) (lf 7674692288364302270476) (lf 1122313)) (node (lf 125906229502117) (lf 6420223621556246741008) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064487979) (lf 9371756729744811786280) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 1004393986301149204) (lf 14564368585) (lf 14564368585))) (node (node (lf 1171471) (lf 3457325) (lf 7674692292762348781588) (lf 1171471)) (node (lf 102816082665643) (lf 6420223625954293252120) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377215173) (lf 7822230230848925761582) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 1044957720237375526) (lf 827459) (lf 827459))) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 6494001601647080685604) (lf 82814444134824463330082835)) (node (lf 26941189316623) (lf 1008898681950502940) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 918834387595395126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 1062972120760156228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080612379) (lf 1008895937332641822) (lf 8707709972986590625834) (lf 2080612379)) (node (lf 8929061901273753084066) (lf 6641602572536254922782) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 941365585509941392) (lf 1144037459111116896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679221) (lf 7674692286165279014920) (lf 7852679221) (lf 7852679221)))))) (node (node (node (node (node (lf 548869) (lf 66528305913909) (lf 936823494652968968) (lf 548869)) (node (lf 10671579283) (lf 900827139937992756) (lf 6936777509209513541680) (lf 10671579283)) (node (lf 33538661834789) (lf 7600833264370896437278) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 950340894362599432) (lf 696403) (lf 696403))) (node (node (lf 22541666230281) (lf 3457287) (lf 1062926485121646604) (lf 22541666230281)) (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399648939) (lf 819747499211669544) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008925627771322520) (lf 116008409350164) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 81605370723237347941498886) (lf 3326257) (lf 9003056024455457079316) (lf 81605370723237347941498886)) (node (lf 102816082649227) (lf 8264898033328603856920) (lf 102816082649227) (lf 102816082649227)) (node (lf 125908377182341) (lf 7600878309163263246382) (lf 125908377182341) (lf 125908377182341)) (node (lf 876611) (lf 1098994318696153126) (lf 876611) (lf 876611))) (node (node (lf 12013756563) (lf 3375457) (lf 8781397866791225835556) (lf 12013756563)) (node (lf 34637770743847) (lf 819749693805658140) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 116560447045686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1049465172316979368) (lf 1062977070374420584) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1204363) (lf 17114783987) (lf 8707529812508821061644) (lf 1204363)) (node (lf 10551960982613777399822) (lf 102265521111098) (lf 8707709977384637136946) (lf 10551960982613777399822)) (node (lf 16443154611) (lf 9371756724247253647390) (lf 16443154611) (lf 16443154611)) (node (lf 134705007206549) (lf 950373879711924232) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 110512261177481) (lf 3457297) (lf 6936768483318561112078) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 8264925050528321617936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 33539064438813) (lf 9371873823335123632168) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826971) (lf 122607358967856) (lf 1826971) (lf 1826971))) (node (node (lf 7600842263877932630150) (lf 3506491) (lf 91270203031590) (lf 7600842263877932630150)) (node (lf 59927477723179) (lf 9371756720948718764056) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120453701) (lf 954858786567913518) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 1098994318964588586) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 3244397) (lf 8707664933691781955620) (lf 117110136316053)) (node (lf 96218744414351) (lf 12080021532) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 8265069188806141919290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250155) (lf 6272532570977943535624) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 4630814725) (lf 16846250171) (lf 6272631652368769122316) (lf 4630814725)) (node (lf 10805780625) (lf 123153356161091) (lf 8707800054874742849596) (lf 10805780625)) (node (lf 1499191) (lf 927828392710619166) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1062972117002059788) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10403045515) (lf 3473693) (lf 1044923084413141012) (lf 10403045515)) (node (lf 11342766245) (lf 9371783738148436525072) (lf 11342766245) (lf 11342766245)) (node (lf 34638576082975) (lf 9371756731943835041836) (lf 34638576082975) (lf 34638576082975)) (node (lf 761933) (lf 950357388916310052) (lf 761933) (lf 761933))) (node (node (lf 10035389090457605750796) (lf 3342661) (lf 936845490254381104) (lf 10035389090457605750796)) (node (lf 103915460059301) (lf 8265060162915189489688) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1062965522482430002) (lf 15638241477) (lf 15638241477))) (node (node (lf 12282175639) (lf 3506553) (lf 792724798043455526) (lf 12282175639)) (node (lf 11215841098488869093392) (lf 13422362652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 927851482454802504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438094895) (lf 1044923083607834632) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4764852231) (lf 1040505) (lf 9002776796880513089548) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 837748699420655632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1499305) (lf 8264925063722461151272) (lf 1499305) (lf 1499305)) (node (lf 1777753) (lf 1044957718626762766) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3211559) (lf 8707628896098669903892) (lf 112709673787531)) (node (lf 15637749897) (lf 1008889885857382424) (lf 15637749897) (lf 15637749897)) (node (lf 1614019) (lf 927836089292013612) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1004396186532397094) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114909770817677) (lf 3375445) (lf 1098981673909780540) (lf 114909770817677)) (node (lf 8707709976289488486564) (lf 774706000279355420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181295691) (lf 9371954894725486215220) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 127557509644350) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268893321) (lf 900827138058944536) (lf 6567833617236861780010) (lf 10268893321)) (node (lf 63225610002451) (lf 17046683676) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858317001) (lf 116562057658446) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372022478413690945710) (lf 6936741458422261956616) (lf 9372022478413690945710) (lf 9372022478413690945710))))) (node (node (node (node (lf 548875) (lf 134705544077493) (lf 8781587002582412951560) (lf 548875)) (node (lf 12550627467) (lf 1008913530995081268) (lf 7231970450385677025328) (lf 12550627467)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707))) (node (node (lf 79790579942186610048679940) (lf 3178765) (lf 9002677718788222386190) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 7379472327789397770256) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001394393259) (lf 8264979106917989695528) (lf 138001394393259) (lf 138001394393259)) (node (lf 761883) (lf 1044957719029415956) (lf 761883) (lf 761883))) (node (node (lf 87420906365063) (lf 3277107) (lf 801730904363253796) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 7379472332187444281368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 8264979110216524578862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 950357389318963242) (lf 1925349) (lf 1925349))) (node (node (lf 46730922074131) (lf 3539297) (lf 6936741473815424745508) (lf 46730922074131)) (node (lf 61027123585067) (lf 954857684640038940) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1099008065611399276) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597587) (lf 1144050111280365750) (lf 765699906978791436) (lf 1597587)) (node (lf 88521357582479) (lf 13423370312) (lf 9003074055346641010738) (lf 88521357582479)) (node (lf 134702322573461) (lf 819742001653530654) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 1062965519663857672) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379454317793297612932) (lf 3227925) (lf 7674692289463813898254) (lf 7379454317793297612932)) (node (lf 1384489) (lf 6862999522521609830416) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 123156577386536) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 103364831207484) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3309885) (lf 801734202898137130) (lf 1187857)) (node (lf 59926672416805) (lf 100065759117336) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 11677925422) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 122607358165040) (lf 7315726437) (lf 7315726437))) (node (node (lf 954862087250813074) (lf 3211631) (lf 7674692301558441803812) (lf 954862087250813074)) (node (lf 792729753094504590) (lf 918834384642424860) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8707854109071898083468) (lf 116560715481146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 7674485120582419595272) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 13221568645) (lf 892989) (lf 738667308863750156) (lf 13221568645)) (node (lf 1008894837821472912) (lf 1335416) (lf 8781695117560772362300) (lf 1008894837821472912)) (node (lf 11437512780695877238806) (lf 123155906297886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023641) (lf 1004392886386851854) (lf 2023641) (lf 2023641))) (node (node (lf 13624500363) (lf 3408159) (lf 6125057704176870785044) (lf 13624500363)) (node (lf 97318121824393) (lf 112159850332176) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216672815) (lf 7822257251347178405932) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 116009483092004) (lf 15101305037) (lf 15101305037))) (node (node (lf 88520417992845) (lf 3424585) (lf 1098975076840013872) (lf 88520417992845)) (node (lf 130304812884139) (lf 8265069170114444247064) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668971721) (lf 112162266251316) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 122608163471420) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282224791) (lf 3391869) (lf 8560090982201348735014) (lf 12282224791)) (node (lf 11879702701) (lf 13690830876) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 13422755912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538449985582) (lf 6493992579054663139336) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 7231916387398939181068) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 6346391609265000529936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1482905) (lf 6715425583125804515368) (lf 1482905) (lf 1482905)) (node (lf 5973385241) (lf 1071979316391034894) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552835717) (lf 3326247) (lf 7674638249566820237332) (lf 112711552835717)) (node (lf 25841543503883) (lf 6862900447727854010392) (lf 25841543503883) (lf 25841543503883)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 950362886608748582) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114910844559497) (lf 3490133) (lf 129753110380606) (lf 114910844559497)) (node (lf 8707709976289488437388) (lf 10603446300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634004080183119200394) (lf 7379535399074901999670) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 130856044576830) (lf 16577781927) (lf 16577781927))) (node (node (lf 14563877013) (lf 13087473688) (lf 8707655929791062081578) (lf 14563877013)) (node (lf 92487031319405306755432466) (lf 6862945487022662680606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858284177) (lf 139651802185806) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846332147) (lf 792708305369038856) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1138821) (lf 1103514964915290292) (lf 720654015100207116) (lf 1138821)) (node (lf 10478164980977407000588) (lf 1008913531129298998) (lf 8781496952580097933360) (lf 10478164980977407000588)) (node (lf 64325524299797) (lf 95668115193886) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 1004396184519131144) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760605869320014209028) (lf 3293453) (lf 87970460188686) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126003273486450842) (lf 7822320299542938452008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608356753915930) (lf 1098994317488193556) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113810124972175) (lf 3359031) (lf 936838893184614436) (lf 113810124972175)) (node (lf 26941055131685) (lf 6862972505321892069400) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528711) (lf 109962840309806) (lf 4899528711) (lf 4899528711)) (node (lf 1925351) (lf 122606955511850) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 3309923) (lf 6567833613938326896676) (lf 46732801187861)) (node (lf 61026049777679) (lf 1144008871808172060) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 8265042167208377647162) (lf 130306960662733) (lf 130306960662733)) (node (lf 7181262891) (lf 6051162634893771505672) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 87970325970956) (lf 1409359877)) (node (lf 999887088878043278) (lf 13826023502) (lf 1062952873400713276) (lf 999887088878043278)) (node (lf 12148056213) (lf 102265185058846) (lf 12148056213) (lf 12148056213)) (node (lf 778329) (lf 1099000913752653832) (lf 778329) (lf 778329))) (node (node (lf 1006739467) (lf 3408153) (lf 9002857862773317533710) (lf 1006739467)) (node (lf 26940786663433) (lf 6863008529720864587792) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685107381) (lf 139649252048936) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 127557510103144) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854089) (lf 3277119) (lf 1044928582776586282) (lf 26939175854089)) (node (lf 33538124849165) (lf 102264782405656) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 100067638165556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1071979318672736304) (lf 7852630117) (lf 7852630117))) (node (node (lf 1237015) (lf 3482023) (lf 9002857874867945439268) (lf 1237015)) (node (lf 1071952929991475342) (lf 12214255644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465414) (lf 9371954898024021098554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833233612) (lf 9002677715489687502856) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 11074183301) (lf 8523833455) (lf 6494001588452941152268) (lf 11074183301)) (node (lf 417827) (lf 139651063988344) (lf 9003083068043453907004) (lf 417827)) (node (lf 16577388723) (lf 139648580960286) (lf 16577388723) (lf 16577388723)) (node (lf 1728663) (lf 1004396184921784334) (lf 1728663) (lf 1728663))) (node (node (lf 42333143965709) (lf 3522847) (lf 6936714443421567451156) (lf 42333143965709)) (node (lf 128104447402121) (lf 954842293893496848) (lf 128104447402121) (lf 128104447402121)) (node (lf 11732696719070832476190) (lf 9371783753541599313964) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 778319) (lf 1044951123033391140) (lf 778319) (lf 778319))) (node (node (lf 97316511015049) (lf 3457357) (lf 1062947379332612146) (lf 97316511015049)) (node (lf 130304007577765) (lf 954846691940007960) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 113261777895476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 1062952873400885308) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10330573011789929414664) (lf 3539325) (lf 8560136018197622521894) (lf 10330573011789929414664)) (node (lf 11879702673) (lf 113257751363612) (lf 11879702673) (lf 11879702673)) (node (lf 44535523155985) (lf 927853681478058060) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452495) (lf 8707601867903835865096) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 9002812825677532119052) (lf 11208417415)) (node (lf 99517145063557) (lf 86871082516496) (lf 99517145063557) (lf 99517145063557)) (node (lf 1531963) (lf 8264952085320225423400) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 950349691261059092) (lf 5973286937) (lf 5973286937))) (node (node (lf 918828891648401546) (lf 3260715) (lf 6936777493816350752788) (lf 918828891648401546)) (node (lf 90068884478223274941366282) (lf 86871619387416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 139649520484396) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 950367284655325222) (lf 843877) (lf 843877))) (node (node (lf 7674638256168252833928) (lf 3424599) (lf 1099005863165591656) (lf 7674638256168252833928)) (node (lf 26941189349391) (lf 837761893560287260) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 950373883738456132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14563877001) (lf 123158389325852) (lf 7231970447087142141994) (lf 14563877001)) (node (lf 133603213615283) (lf 92369580261406) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556881) (lf 139652204838996) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 7674647250169005228040) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1138823) (lf 8523817079) (lf 6272559594774731063308) (lf 1138823)) (node (lf 10478164998020038557708) (lf 13087719478) (lf 8707908134668730171440) (lf 10478164998020038557708)) (node (lf 11363716799950764670996) (lf 6862999530218191224862) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974708232082422267924) (lf 950362884595482632) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92918464454789) (lf 3293455) (lf 6936723447322287325198) (lf 92918464454789)) (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548349) (lf 8265060171711282511912) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 122606553661476) (lf 2056413) (lf 2056413))) (node (node (lf 113810124955783) (lf 3522871) (lf 765703206855852070) (lf 113810124955783)) (node (lf 33538124898341) (lf 783709906099617816) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 8265069182209072152622) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1044957720505810986) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237060) (lf 3309929) (lf 8707655926492527198244) (lf 83418980840616371656237060)) (node (lf 131403519221931) (lf 1144009971319816220) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793800333) (lf 8265060181606887161914) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2483134469) (lf 17114816755) (lf 1062937482385784844) (lf 2483134469)) (node (lf 10805829785) (lf 15033720928) (lf 8707746011679214305340) (lf 10805829785)) (node (lf 134702859460773) (lf 900806794946347038) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 950352989259120652) (lf 680007) (lf 680007))) (node (node (lf 9597722763) (lf 3522841) (lf 792721505279934484) (lf 9597722763)) (node (lf 57727649128485) (lf 7379535378184181071888) (lf 57727649128485) (lf 57727649128485)) (node (lf 103916332548268) (lf 7527082324569524437036) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321693) (lf 950350791846445092) (lf 6510321693) (lf 6510321693))) (node (node (lf 44531361882121) (lf 3195205) (lf 801737501433020464) (lf 44531361882121)) (node (lf 90673421238059478307651596) (lf 8265042148516679974936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485861384) (lf 837768494790950964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 122607492382770) (lf 7852564517) (lf 7852564517))) (node (node (lf 3691175943) (lf 3375481) (lf 9003056033251550101540) (lf 3691175943)) (node (lf 26941189333009) (lf 927843783054671900) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967755) (lf 8265060189303468556360) (lf 131405666967755) (lf 131405666967755)) (node (lf 1067481769849749676) (lf 792721504474628104) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1105927) (lf 140204511772894) (lf 6567806579146423091212) (lf 1105927)) (node (lf 1466531) (lf 83572547584016) (lf 1466531) (lf 1466531)) (node (lf 1107986125593821334) (lf 6862972514117985091624) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 1004406080526581774) (lf 2023623) (lf 2023623))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 6936723450620822208532) (lf 81000834017446539126980612)) (node (lf 11342749833) (lf 139647641436176) (lf 11342749833) (lf 11342749833)) (node (lf 1450145) (lf 7822338316140471222316) (lf 1450145) (lf 1450145)) (node (lf 1827023) (lf 1071972720797663268) (lf 1827023) (lf 1827023))) (node (node (lf 88520417976457) (lf 3440975) (lf 936852087324147772) (lf 88520417976457)) (node (lf 130304812884133) (lf 10201530392) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 116560312827956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1071972722408276028) (lf 7449927719) (lf 7449927719))) (node (node (lf 1261056275853246472) (lf 13087408144) (lf 1044926379994890278) (lf 1261056275853246472)) (node (lf 797232803100295312) (lf 15033171996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535388905489) (lf 123158993305676) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983726) (lf 7674593206973476683784) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 8560136003903971360780) (lf 13745036271623)) (node (lf 125905692565637) (lf 6862945479326081286160) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638576115755) (lf 6863008542915004121128) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 950352989795991572) (lf 14564368537) (lf 14564368537))) (node (node (lf 25840603766799) (lf 3178801) (lf 8707709960891962720276) (lf 25840603766799)) (node (lf 96218878664843) (lf 6641584554839210524696) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111478853765) (lf 98967723868206) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1062965521677123622) (lf 876647) (lf 876647))) (node (node (lf 10134659219) (lf 3440987) (lf 6567788577942053109796) (lf 10134659219)) (node (lf 61026184060967) (lf 11274616860) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 9371864823832450269238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 1071972722945146948) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946378259) (lf 13087522846) (lf 8781496949281563050026) (lf 1946378259)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229322190992) (lf 17046683768) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 64329148440629) (lf 8560136001704948105224) (lf 64329148440629) (lf 64329148440629)))))))
set_option maxRecDepth 524288 in
private def p38333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c7da818300ae101412c92fb08d60fea97dc3150306015c15782811fe20964181900725f61c94018805f058e0b847ef900b06f61d74987c295261b0f14982c8e5139623fa97dc18300ae101412c925f08d711ac0d54353880a0d4c7f592fb068e09d47fe841726094c2e013830308014bee202825925f61c3c38887532022105c7fe84870802009c18852fb880a0964145801700324bec200871f06214bee20284871ffa105c8088467260d4b960298f9f002e0a047f8825906620cd47fe900d2577121c9724353880a0a047f8825906a64aec960c31b063a3e7c80680530e9e0a2a95dc40525f6111c1a982e120160bac14082c725563f7c1578ff104b24b04388874f0eaa09e495d83ff201a40242b880270f2215ec17a8f9f11e203d4438812f261323fc1e352c1880a4c1c80887310eba096414580190066014c02d83ff1f3e402438f84e3258215c42bd87bf20194c1e12c87530fe20a2c00c83fe86a70bac157840505020c5413a82c705c23f7c955900b0eba0d4c80687910e5e0bd4478887113321dec4019305a0224c0e3f8881286a70c541408ff106c23e7c1a9930191e221c497fc8ff07894bee17582af05023fc497d8315058e0b847ef92ab20161d7414988e710ea23cc97ec35305ea3e7c3c8836120194bee20282eb055e0a047f88259058e0b847ef92ab20161d7414988e710ea23cc1a98f9f00a60a2c3a7900d0f220c7417a435381720c6c179428186a60a0297cc8e725ef273447952f5802a005c1548717061d4bce0bd83e8a5e302e417d878d0f221ee480652ef90b2135243dc87b121d4bb610980b9064a12d417992e312514bae273805b0eaa1432974c6150c2e4024973c4e700b61d5428752e58f3e0c42459c87f11654b8e4e588f0a5b71e7c3dd52d785260fac447c8e7139a242a2d7c01f061d16a62d7869d0b510d4e12c835706a60d541a0900d1ffa3e7c7f592d725b640243aa888f05b20a22447d2db20121d541ab900d06a63ff41aa8f9f06823fac96b8791062a101421b8fb5111e108c7fb52e1930a225a447c03d0426139c05c825508fa05ec17c88f110e2223c45680e1033a15c430a8510a5b70d547cf83411fd602e41ab900d0f2209541a98ffd062a1ce42bd804125b64b847fb847d05f223c4438888f01c2084c4288fb508864042970c04109c610ac2168fb52022084c30b80e109ea4b7e44992dd937a250296dc3551f3e0d5c80683531ffa0d047f592d704b20b64144875325b3214480852d781721e4412a831504b20064019805b04f6015c8048fb509c61ce42bd821301c2223c449887110f223c44a082f909ea11dc23e86171fee4044969c7f108010a0616c8259259e4024969803300a6015c7cf8fb505020a142028423087210c47fb90111ffa095c0bd87eb0c2e084c0ce88ad10e224241f792d588f2401a140c0571f6a014c7cf80330032005c27182590e1e1c4439687490e9e1d4c140900b201a40442bd861709ea24f44a0887110f22394478899111264b547f582550f2202e419482f901c211dc10984bf1ff94b561878371073e0e741cd900f1f5e3f7c3c7875b00ca094c38582990fd6111c1ff8ff6a5a70b6412c8283050e10e4218874f20223ff4968c85120194b3e12c805b0eaa0a1a966c9a7259726f446e52c98e76010c13752c78f52033c18852c5890e3ff2961c7530fe2100400c828aa58302e495f887111ca23c414982f3088e0f8c23b83fb1fed4afe447893d01c2065c27a52bd8f4a0c3a95dc72d0e9e40343c882f525731ec447889cb13454ade1fd83fd00321c441454a919f3e0ee47d7817302662a423e0c6cd0cf61bba3dec7bd0e1e1f0295ac25500ca0e2414a52b393b22332095c7470f0104a6094801f02554ac662a8add020237b240bc7f1085a205a6eacfd31ffa104c7da4dc59b8a375456785d315a537165658dc10bae37127f7cab310162b5a6eac5df0bb637527f4cab3164a02246a44fe580c61d7414a4fad996a20046554fa9819e1ad27d3cfa91f4e3fa41bb8fac9f4f0e041ba8fa69f533fbc7d4838d1fc94abe064879f06254ab63b687990fcd1e2e3c58c3c92a326dc4a852ab9fbe3fc41b98feaa5531b7434085f90ddd1e2e5fb877718a91e263c5870d0f114a9e36e860d0cf619927eac2b905623f52952c6dd0bd215a42e452838dbe4a0a951c0c3068603c22a5c3a9254115062a585410cc94a863d287e0908f1e9c18747f38cca1ad43f9872b108220ba422c847108a1caa94fc209006115863ae82968ab71584326855aa53b139c31487510a214a6e3d187a10d694a664e88968a52f1b1430d9295842e4a4e4b59291938a2312947c6bf042e1b9c946c8c313a22622945c5650afd445688a82d922894a2681582d920614a1e34086dd0bda4a0434e86eca50b1b7c28d85690bce1722941c51b0b994a0628d927f8dba17b42e4527d9086218293dc6dd0be61b3c376527988e62fe293bc8430fee10023f2c7a506251f8e3f287170fc549d60ee9273919a276445a44958406128c24040cd891a03341884493892a1acc249527187ba0f5c1438017061d49be0e48207047549b61d682aca4d71d143c05269841608d2933c3e308991a2630386370d121872932c1bd0449031606080c50d69498e391870f00ae0a2a930c255071e11ec17a525f83060ffa92ec25104d5) (ReplayFast.packedGroup 6 0x404245fc9cb1211221644288bea6071abc2d552d3921a26f447a52c38e16268c4e5899087e30fc448452c180ea199295fc4e70a214ae63b0878493731d843c14817928626cc4dc43f1939624a21a9c43107ca404413c887f20121cf440b874f201a498c7cf85a90af632fc1a38feb06a60fc2931c25900a60d7414143f18f22095405c857b07e1205e1f2901110fe402439e84e304b20a14144834706ba0d7c01980571fd60d4c7cf900d1f6a095405c87910af6185c17b84f511e2272c49e43e584b21d4c1f288171ffa10fc1a3828498c701cc1544ba38792224444bc9cd120121e615282a7003e1c5c189481787ca11ac1a487530696096440b8f9f201a09e402d827b00ae40242d48fb50af6084c5d1446b8ea6096423543e58ea609641f2846b88720a121f2c753050209641f2846b06d6014c40bc439051111ae7f583e5201a1e441a98255087e0d7443f8f9f201202e42bd873907e34ae417b43e59fd61d4c12c835f1ffa0f9423b847d1fee10b4969801905110f9621c83e486a73fac1408ff125560ddc1a980731f5d0f961b08f9f06be3ff47f582550ea609e412c8289002a015c7da92ed06a73fac1408ff104b20dc4955837905521db4807427984b2101444b827908ee0f941f8831508d60a2400c881720220d4c969834b06be3fdc7f5847d1ff9205e20283e504b211ac14480571f6a014c7cf803307e20c5443f900909c6225c140873d082e3ff41a3835f26223fac8068817017215ec17b92e3257d11ae1f8831507ca225c13c874f08d63fac43c8f9f06ba4cac7fe487987e20c541f2874f08d63fac140900d0ea6404440b827f0e5a1c34202887f2012138c44b8259008202e42bd87b11346269c438887911e2250417b84f506e24aac30a861705523ed401081b287e30f9420282811fe2096414282830e9e014c8068c6307e126ae12c92c287cb26ac44b827908ee101412c83e50ea60a2c00c92d31fee498c7f592b788fe401a931c259112e09e423b84050ea60a2c0298f9f00b6005c1408ff106221e7c806833525810f9680883e5256e3fda1f2c2e120161cc41638fdf0eba26ac157889704f21014140825907ca0f8c2088fb500ae0a2c3a78755201a402427192631fd64aac3c882930e16239c4e68992a4c710149318057112e09e423b82590622030c98d931ca56f26ac44b827908ee10142338259256d26ae157889704f211dc202828104b20c544d58feb264e3fdc16382e11fbe4aac805875d26563ff41ae835f1f3e403405c87910e5e4c0c17b844711e20ff443887f113324044401877aa65711ec803532793563fac18a889704f20f8c23e8ffd06ba0d7c7cf900d01721e44981cfeb055e0a0416382e11fbe4aac805875d05264be417b49ab912e09e41a384a51ff9220e44189aaa5cb272c472489784a63f7c16382551fd6101412c889708d61d3c1a58284912f095c7fb82551fd6096418a92e5050511ae1a983f108d6404213cc40505023fc412c8279112e0c5414282830e9e014c8068c63866a3e7a44bc40504f2096444b874f050a0a241af80571ffa3ed420b840920224c0c7fb489784f20d4c80883f108d63fac40b900d0e6e101443f9009112e3e7c1ae8a9190a23ff244bc0b90af64ae417c487f84b2016c3aa828887e340342028259259e0a0c804805307e1205e1a99011201a10141408ff104b21e343c78791201e3fac23592cf0506402400b8053061e3e7c2d483ab0af62a42235d00d080a0a047f88259068e0d247fe8f9f0816105c7fb8fb500ae060c14487110e921d5492f8401201640242d4845305fa15ec7ef846b200d0d4e806840505023fc412c8753050a0a2400c801d0066014c02d80571f3e40242d48fb50af60d4c3c6878f0f22403c7f583471ffa10247fb87f125a60ffc39582fd08a61d848038fdf201611ae15c837b18c50d4e80687390af6138c3a987b1134e26a443c887f1282225c27a8615032e038405c8feb068e3ff420488171fed09e623583531fee09e499353298ae2268c3d8532785023fc4170900b058e3f7c3ae82af264e4c341495327858e3f7c992c449200d4c8e314881aa64315c43db52c1a582402298fc87911d14c7612c828b0eaa40243a792c1a01a0fc67cf85a90af6338213cc40505023fc412c831504f24b047f54279862a0b8480582c71fbe1d7423583531fee0abc202825907e2403c13c828b0e5a1d3c3aa8753201a4024808878f09c61fac385899310e7401c43a844911ce0a4a13cc31505023fc402982791f3e0cd480687ad8f3e1ee21f8c40526360c541638fdf08d60d4c7fb82af04b21e9418783ab1f5e401c032844905222394473887110ea24f44cc88731216264c1f8828b0066014c02d80571f3e40247da80b709c605ec00943f185c2402c1638fdf0eba0d4c7fb82af0e5a1d3c3aa8753201a402480884e30fd61dec38583f1100e1eb400284f4a6370c541408ff104b2005c061828b1f3e1d3c19a900ca6331ec42b8857b253a4022235c46b200d4bee27480750b8a1dac291446b85023fc41bd82c71fbd0d4e202825906a63ed402b92fb05161c44235925ea62f0c7419992c5a58a3faa235c183080a11aa97ec79105e94bee15782811fe20c5497d8feb058e4aac98092fca62b1edc989c79b0f3a1ad297ec31505024bf47f853119fd63fc41ba9006a5f7)) (q (ReplayFast.packedGroup 6 0x1cc2018faf0e3e0ddc9a1418786e21c5c3b68313201e0de47f540759fe23f7c03a837b200d01d67ef8ff104be00347e982511c4e38a40c389cb11b222b47fe84212576375413580330002000c0238043007e40247da8f9f09ce060c0d581b303de07840f58625258a1c443fb87f5018a1994018851f00ea14342c786b5091208e410852c58306097c0068fd304a2497c200844708ee121c1488feb11ce4bdc1794dd5884200347e9873f20221fc46ea52bb84be00347e98315065a0c5c1978f9f1fd6403406192ba9bab1cb440948ad801a3f4c128849f065624c48088427258a403439d826904d637540198047030622b480452c584be1fc49838427001a3f4c1288e271c521d2c5fe826704d637543a0873524be4024805845709ce016431485410a1d2ff63a5800d1fa600cc0238043007e40247da8f9f09ce18a4996493184a21cfc20a8268830f3f7c7f88931030e108421393111ff92a4605b813301b924c649888f111ca097c0068fd304a2111c99f82910eb21bfc3af9007001201948078faf15220bdc7f587a507560324189847709aa21543ef4a9184be00347e98315065a0cac18b8f9f1ffa3fac061848707560c2a0c3cfdf1fe2097c0068fd3030e0fec1ff87f120224b140068fd308ee09445488feb090e21347fe4a9191e2239417a82f30dfe002414a451188ee00347e9825125fa3fac2438a90830f23c47ef8ff104be00347e98251004e00640178179030e06140c18fb500864c849a583fd0e221c7c3fb87f120221cfc20c826d11be26cc458934d17fa0c442888ffd069e4d12288d2d1001a3f4c20c80431c4e38a41a88f9f0426067430a8617201216342884bfd801a3f4c021825108321cfc13688df136622c447888e51fd60bd417b800901720a447cf8bfd269e3ff41b39331095606729a7c363268b212c8064bfd9c52401c23d84c31ffa4d145fe534d801a3f4c18a831706223faa9a5c00d1fa64d2c962c32b062e4b129a5c477001a3f4c7da804304a20bd47f584871baa4d269a38266a64300347e981831f6a010c47888e51fbe3fc412886f90dfe0a4c14a800900ca3ebc990847726823fac2438ffd1baa0cac136934791b6273448083c4a683094418b82f2a643060c7da8185030e009c7f8825f07fa1c443fb87f50fe240449a0932120194d1626d8234a6831e343c8934126870c4c7f55321801a3f4c20c800d1fa6010c12886f904da23744de88930f1a38a49908feb062e0bcc803847b098613147fe84db10be08d46135321801a3f4c021831106a20c541a78f9f1ffa084c99080e0a6831e443c78feb0756403a99fc00d1fa6094422384531fbe0ac41495307884e11540c283fea55719f4332499d80b222b631481b290eb01e4155435380b24a72006c353058e0032007c2f7001e1c2a439c77b120621c64de899c85031e643dc4279841e0834018400d86a60abc45688751fd63f7c14092ab05c2402c3ae800d267e21c447f83c51fe1003613c800d084621cc456835305c2402c2338cc5260e20cc80852b784aa11ec976487390ea3fac3c8900d06be0d847cf8ffd06a609cc006842310ea0a049558feb04aa09e4803847b25da3ed42398183035500367ef835305c2402c3ae887505024aac7f58255055e3fdc006887311e500367ef835305c2402c3ae887505024aac7f588ad055e09e495b825505ea0bcc3828009001a0a5444783eea67f095447288f1052a002417b4891939a224299ec8f5263e4ad299dc793201d4ce638f87de90df21bc0095325874e01cc187871705594c5e09983c2a5d30e0c1e252d5841a125a43ad2e908623ff443a842325a94ba64568279198621d41a3834b1ffa403497492d5a5aa3fda987c17302662ac2974c47706a60964233885107fa1fc4808487590ea3fdc211930f25d221d47fb842304f24c5c17e8d3ca62f21d47fb8423115a09e4661530f90ea3fdc1a982e120160b1c7ef875d04a622b415782811fe24c5c7d7806506fa4c3a98cc74f0f714c5e2118353058e3f7c13c82811fe20eac803837b19fd4ba61408ff106a60b1c7ef8279201e0dfc67f487586a60b1c7ef932510ea0d4c170900b058e3f7c3ae8253115a0abc13c825907d64bcc1f486fb0e0a1fac7da800b2022015c22182970ea60a2c472834b069221c48068f9f13464c6243ac35305c2402c1638fdf0eba094c15782811fe2242c43a88e7200e0dec2248292a5af084c25a48ad86a60abc13c82811fe2096418a88ad0e1e1d243a78753201640348088335063a3e7c7f580c3061e0c441b88477262e3fdc80382570fd60b1c7ef875d08924b5a456c31505023fc412c931d1ffa0cc47cf8053051622b421c9010915b0c5498e8ffd05023fc4199900d06323fac3cf825906623e7c029828b01860c4423b933920124cec1a98279058e0b8421184371fbe156c7fb8fb504a64ba43f5817b07de242443888ad0966067299dc045086e3ed299cc0530b4203e299bc7a70d694cd64de89a68b3b014c12c859ca6674c141e553318c2a185c804932f89ce4cb62d08510a64f138c39e861709e94c7626d8fc4a637096402b843d05151676218828a8b1b16742c686b486a70a047f8825906a60c5498d8287050a014c7cf833108623ff298dc35305023fc43a7900d066a0ccc7cf8ffd07cb10c4931435386a63ff41f29311909a) (q (ReplayFast.packedGroup 6 0x9443af8fdf07360e847f58faf08fe02ec17d88f3139a24cc97740b5816a40341fc8359201d0fe68038371001e3fdc0068fd304a20e7c1d183a51fd63f7c7d783f90892019447a931f05310d6605a900d200e0dc40078ff7001a3f4c1288359139a23cc1fc8feb073a0e6c7d78fdf00ca11242b0829887f3094423f832325f90d66803837126a902d68038371001e3fdc0068fd304a22ff43a5893520160fe47fe83590f5a3fac23f80b51fbe0e8c1d0900f1f5e02ec17d88f3139a4d564d792f190b21f2a05ad007001e3fdc3a5893520162ff41fc8ffd06b21eb47f5847f06e200347e9825108920ad414988e511ce272c4e688d911e609b497882fb081a3e7c05a80bb1f6a3ebc02892c582a203c22b0c8e910b226f44d887ca87f3401c0078ff7001a3f4c128840707f20c7c7f5839d07363ebc7ef806508920ad42b08dd504d924d65fe900706e2003c7fb800d1fa609449aa8ffd08f20fe418f8feb073a0e6c1cf8faf1fbe403c0328449053223a44de893525dd0fe60078ff7001a3f4c203900708f20dc4128826f11b2272c47288f105ea4b147f58fdf073a11241fc8faea6ab1d2c5fe900706e2003c7fb800d1fa609441ac87b90e3e1e7c7f5847f26a63e7c19092f111ea26f446e826f080a204a9a9c3590e961ee43cc879b0f3e1ef47138e290b4603149a9934b1fbd4d4e803800f1fee3fac23f8371001a3f4c128828d08920edc0a880f100a23ed420692f3121e26cc47588f726a30a6400482faa69f094446e88e904d60004148529d801a3f4c128826704d200cc0238043007e1cec39f90091f6a3e7c80690110b424a729a6c79f01860d441884897912e236a07dc74b0f7d03de07b801701f54b161b8839b24c23faa2d7c76d0f4a16bc156445d84be1fd422e92c505554d2e3a1876705a21e0a9a4c75110254d163cc836ca6871e4c1c880bb05ed4d061d0876705a2318a496c9b312594cfe05d838905ed4c1e366862e8a830324983400f8a82003a930c00d1fa60c7c128926105e6403c05d83a51f5d4cc637f8298a65b138c2bd84f4a6571ad4062858f01f14c8697188d8a623097c21387f107fd4c3e4c28944a60f0e7418752d18e861eda6ead2e511b122b6388871f0f7d18962c885a30d69150626f8fc48a2301440d5448b891613647fe448b801a3f4c19b83391f3e4034061879f07ed0fe6032829887ef0d0c18840758a3e00c2007c25f001a3f4c1288e271c523fc400782af05620afc7ef900b08a61d9c155801f004201dc03a83fb0806101421284270e221c7c3fa8fb520224d34021873f04de23843c389850a4a15044a29009030f138c30b84f280eb3fc40068fd3001e0ac47ef82af08a6097c15f900b0ece0aac0398faf00ee01e40128021054e0dc41288e271c5211dc03a83ff080a109421084271f6a3ff480880430e7e061c1958feb04de0c2446c872b13961d0c47885112019061e128831701760bcc47a89bd11ba09ba03ac7110fea0fdc33284750d0a1e1a007cff104be00347e9825100ea114c0c3847725a20dc49878feb062e22b4983931105563ff416a84211baa122c80593210e4a1fa41fc87f12022189446c89cb11e226449a0800f0176403c1d68fae8c4b00347e982511c4e38a4134826b083200cc023803f1f6a00c48048f9f018a18940d95321801a3f4c18b837104be094492f932b1f6a403c02183ad04d63ebc46c80bb139623c41795307801a3f4c38c876d0ece403c8058735265522b623b8e271c520054010807900ee01cc4568faf0fea1fc41fb8665260e4042987cff100ea061c9688371001a3f4c243930ea5a311dc229825f001a3f4c99088ad054a0ab416a876d2016403c39a932b1fd6121c7fe900706560e0c968532b84be00347e98251062e0de43c982f511ea26f446e826904d61014021925f1f6922b623b845304be00347e98015003e008403983ff1f5e10842138ffd202222b446c88db13962734478890126563fac1bb80bb26814cae0068fd30656401c1c085110786403409781331f3e0d44078532188ee114c12f8e271c521c6438f83f90fea1fc41fb82ad2022005400f807900ee01cc3328faf260e3fac1878487062a3ff4803838125a14c1e0068fd30e7e09441bb831701760bcc47a89bd11ba09a420c8fb503de06aa0c3c07508a6097c0c393070e320ab4153802108da0fea983c25f08a60ff4201802108da0a92962c0210805061e7f8807508a6061c12f92c52642008403983fb1f5e10847fe88ad11b2272c4788489260e3faa962cff100ea4b14229818704be1c5c38c934d07fa10849688ffc891302ec24453219fe201d4229818704be00347e98251260e3fac18b93111ffa10841fe83fb0fe2060c8088fb5008610649a4400f8f261d6c0075311801a3f4c18b845304be22b446c89cb11e2122405d8faf24da403c80392618f264982983cff100ea4b142298187001a3f4c1d39307261f3ff419592d0a60f3fc47d7825f001a3f4c21083fd07f61c7c3f88183062240447da834d08324c3c7cf52d1a68e22b2962c453030e097c0068fd3003e009c05a83fb0806109421087191f6a3ff41568043065622b446c88dd139626f4478889309123fac1d380c31f5e3e7c95dc213152112260068fd326564d020c3c25f06e2061c00f8027055a1c64201418786e2097c0c382ad0042) (ReplayFast.packedGroup 6 0x401a9c9c6cb0cf2200496c53818dba4e029c8c5c102514046350869920214e3e94c89c0a71b027404c8030a7171bcc0ae84e0a71308149c3c44d09024e1648c892393a2248a9c1c60709de186248bc9d9122d4e0634186f0a6ff1f549bd537d8a2a25ce4ec89730c8d4dee41388290e5525864db8960a6f302240ee5377832607629bac0d7207d499e4109266a6e706ec9b8c6c503264da64008fb490bf1b8c421936910bd12561f18494a6df06442588218a6db02240eb536b8e920a12934c6e324d14da632d866324d14c1e306930691af24ec46b53678d9e17dc377491b938a246a9b2c98b26c7271445c536190163ed29afc6e1046a1acc42f535d908220fc395535b80a206ac9acc02701f14d5e1c8921690cb1b8442188648c5f1834368862ea6ab1834317462b89ee18aa9a9c5690b4d4d463a187b8a69f1834315533184324c8e46188b6a63b07f40dc89c7044902ce93981d8816302c400a80b2a5f31f543ec872aa5df022429d52d9832638a63038e28a57b1d1440c529d87e6125a930c6e32023073c11a500f931a232410c500d841204241194fb58cde181c7da491f9276247a805c79f061d40260988216a00f073c9344ff7840a20ec36d81bd07c6130c240892313a2233c1124ff18a36157a4e7c9d1139d3fae1f1841c9fa725a44e8894c92d727144b54fb58c3a07647d7c96913a222da7cfc6e110bd38a630e8e2792d62714462821897fb1d8442e48d5931a2352461c9d11185271e10c88cd919a276446047c18dba1f024cac5150a75251633986e684d7011c135490f8da213dc316490b8ada4a02484c0c307524af2479c7710ede1992478c7a50fbd23a642188759056217a149c73110661dea07dd3110fe200bc39540b584b61dc443a400f8b4603e2002c00f1fee00347e982511c4e38a40028ff1052602d418a8317065e0cb41958feb201a3e7c7fe825d0f3e4d3406180cd091e18941328fb5008610340bd88e911e209b446c89cb12120fbc3f580fb202123c67148e27000a3fc40068fd3016a0cbc80683171fd60cac7fe831504ba1e7c066832d1f3e4d3424786250e5a1efa474c0051fe200347e980b5065e403415f900b062a38a471383171fd60cac7fe825d0f3e03341968f9f269a123c312801084cb014407c40b5816a00147f8800d1fa6099480582bf253a236c4e6890105230dc41e24265816a00347e9825104ca0a44396874704de011c80448e58876204a148c0b505223f7c16a88dd8ece1e0a132c0b505223f7c16a931d1ffa1d9c12d8265025e0a4c1b8800f1fee00347e9825111b223744e589bd11e2242449584b511ca23a47da817b04264bcc1f78f9f088e1fa438282ab05ea005400f80251fd603c4180872a91d34c747fe80b511ca23844c2894505223f7c16a8767001a3f4c427884d201a40445fe843b07f2206c3c390090c2a1494271874109e523963a1874525b2403245ec9c7131a22f2245c0c301e10a460028ff1001a3f4c158800f1fee401c224829306e2094494e88d913962394484829100160fa21acc8bf11b1099614980051fe2401c1b8800f1fee00347e9825106b23ebc1328fdf075a0e9c8078feb0f260bd4244c8f3139a24041e4426588920ac41e18903137a09949a743f98ea24c8a1dbc7430f050d660028ff1200e0dc40068fd304a202d498e8ffd06b2240c47f89bd1396237447889ad253a0ac47ef84891fd60ea4807884f109a2164806901117fa09bc37b86f90f9502d60078ff7001a3f4c20380b486b300147f8837107910a4e803800f1fee11e405ad31d1ff900463a187ba800b401c1b8800f1fee00347e98251016a4044207873f0fd6004423b847f1fd609741ce839b073e3ebc7ef900f00ca11243af829911ca239c4e589cd11b2242c1f68005091609ba008c00f1fee02d480887eb001a3f4c39f840f06e209441498feb076e3f7c1d183a106b2403c7d780bb05f623d44de88dd121a26541f78005002209bc38583230eb640349a5900a876f0a4c7f5800f1fee02d480887eb001a3f4c207900706e2094422483eb121e26cc47588f7076e3ebc1d2900f0f261d7c9a843b78176019499882fa8527003c7fb80b520221fac0068fd3081e401c1b88251073a0e6c1cf8faf1fbe403c22480650ebe0fac4478298816b00347e983f9016a1cb439d900d05260d143d6429387f202d48038371001e3fdc0068fd31fd611fc1db8faf07423f7c149844911ea26f41324293a00e003c7fb847f001a3f4c1fc80b50e6a402c39d900d0dee0dc412882f524c20c847fe93531f3d099637d86f704a223a4486829304ca0faa1dbd2ef001a3f4c1fc80b50e6a402c39d900d01fa4d2c1db52ef87f202d437b900706e2003c7fb800d1fa609441cf83a3074a3fac7ef8faf08fe112403280bb05324be417d43f9a00e0dc40078ff7001a3f4c128878d0dfe0d647ef844925de403c1cf83a507f23fac7d7900d08fe019405d874b0532239c4e688f305e64cee18a87b8a5df1e343c9878f1fd640341a289358e961ee21acc39b07464cec7f540b5a00e003c7fb80b50eb20d642248fdf07460b34807875b201624ce3a2878286b31d648038371001e3fdc0068fd304a20d64807839f07460e947f58fdf1f5e11fc3ae80650176402c17d874511ea26f44748291055e1e0a1acd00706e2003c7fb800d1fa6)))) (q (q (ReplayFast.packedGroup 6 0x4a549ca540780aa03e2a02c1b903fa088aa01d2b3044550064668222a7ff255c4b653d98d8213bc9ec861aa7fb072401853fb81a200c29fcc7510a19206e2b485c6902b206c3888814a7ef497444b83cca7eb4a6c3f053f3a596497297ac6c903264bd29f5c35907d94ec64158f9ea7171d1c286536f8cf2064c9ca933f9f5e075a996c6cd0cf61bb2992c7a506214c7602d8755051516de2b285b6a6171afc37352fda5b2037a97ac4ef0c3625c44429376a5e71b3c37652f183764dda976d36326ed4b6643b8892a593146c2ab52b78d9a1bc294bc04b009e18b20e5c1cb00614a3e4ae8952a4e31b5c9f5526d8dba4e2a7f2c6db26393f5636292d893b3095497649d18c0e4a5a4e6c6d5251d272e1ed9270938b20949d849c38d964dba07dc25f01f526f63ad92f0936f0dd495b426b8e8209aa43cc25d10f126d612e932487ef09741fb49b384a64cfa4d6c7392659003e1b1800e8b5f09742d749a5856e3f524d0c0292615265e12b92f293270aec7f2499184aa4bf24c6c25d25e9261612892c8844f1b6c113493b84b649b21f6c25707d90fae12b83ea87df095c1f743e984ae0fa214ac25305290a66129829885ef095417b42f384aa0bca17cc25505f10bd612a82f485f7095417d44f189c613c2279c4e309e513d627184f48c3f181c30f426984a209a2137c25104dd16e636b85b88c3b181c30e46198c0e1862115c6db0455088e36d822284531b6c11445bd8dae16f22dbc6d70b6d16ee36b85ba84db0944136426784a2099a48ac93b122925d64c68974919326344644877937a21da457c9bd115d22264de888892f327344bc493f939a24fa46dc9cd11b5260e4e689a480d326dc0344957936e255a47ec9b711f9229e4db88a6910f27144434981938a270a488c9c5122122ae4e888aa92ab27444aa494993b225220bec9d902f924864ec8920927324e44da497f927226824a3c939128d14664c28518913f261444f488b930a222a49bc9b3126d22c64d988b08e17272c385486f939621ba4bec9cb1359226e4e5889a8e172644385497b932e1c2a4bcc9930e151a5e4c1869692ef25fc34b497593021a5a4a4c97b0d2d22ae4be86968c8f25e4323488792ee191a440c9750c8d14664a4851882fb22ac0be4069910e01a2009c881002521de43b8012a7e31d7414bc253052d08960de86db04491b9e33984558daa1b9a0c2c4270fe2061422a83fe8c5719f4368862a97fb1b845fe53678dba4d9a9e5c685279511763b7845ca64f0114993534384aa4d0a2a0c25d0a81318e12d8c629213097448452af84ba4aba4d5c42d1355152e3b6854a908f0974423527d8dc249f293bc25f24ed1f9612e87e485170964145428984b20a22284c4e70a11143e273850e8ff318443fc40cd84ba03320c4c61303110a1612c8284850f0964143428384b20a0a155c25b05550ab612d82ac8617097418546f38dba1bca378c6dd0de11bbe36e86ee8ddb1b7437642a984b60aa2153c25b054d0a9612d82a48c671834319462d8c1a18b2318c60d0c6115be275856e8a17139c285450d89ce14322e4c6df0b911bd636e86f48a4713a4291431384ba0c4a186c25d06190c4612e8310861f097418745cb8dbe172a2e3c6df0b8d173636f85cc8b9f1b7c2e7485d8dc22172430c6e110c1100612f84008807097c20143ff84be0ffa1fdc25f07f50ff612f83fca4bf097c92f42398dc608e2119c6e3046508d63718234846f1b8c11b48638dc2218a99ac68126694d3612e934ca683096c9a052c784ba4b1a93dc68124f549be371926ea7df07040fc423b8dc608ea9f6c51d0cc94fae11186930b714d960dd89458ce61b540ee936512894fa62b485aaa7cf012405453e582da02c29f1c7190f052ff64148bfca7c31b7c28d8664a7bf248c467500d8dc640329eec1bb1f694cd636e86cf0be61bba4a0c7b1266a25029edc6cb040612ac10c496992d2274445b81d49c53202c714495993aa26344ac53d99fa614e29ebc67910024e549c7d38f10694f56084810f00614e5633c86cb272938a636584b11c514f4e99881d4a7a31b3c2f485a4a79f1b6c0dc8224a6d709649b553cd831607524a7c9c5129d232e49d88ca951f023454753cb838608f405281f8921b26f448653c9918a4f1e9b181d4a78b20f4262849490eb1b8c43a53c381d600c230dc6070c354f0606b821aa77f064436288071f694ef636293bb83263ed2878d0f120e2084c9094cdb8eee336a29ec5150a794e8636493a09c53065c71453b9832e0862228c8d11236114243ec013130a21f29dbc7430e554ed60dc81d8a767021c0ee52658db6134493248e98dc223a2805c6db099a49927f1c66103f1228e46188a29177254445d496f931a25ba454c93b11513f668098fd9056a3f8a4aec9d912b92c3e043808b161d077e12e900a83ab077c31e81d4a763133c9d453af8c0e19b40cb88070d8a1872315c60d0c55243e306890ea75b1ddc33a808b0a2a176c29e45058a0a01729d5c71b00614dde3379376a7530a3c22853a7832608629d2c6cb03224dbc948d32303b122e60eb86c901ae22e49488216a72b181c0c99394834706a40d18030a747080c251819104314e8606b8216a73f15a435a539d832e1b144038e28a7371b7447453998d8a064c0dc8fb4a72f1a7c3508496a72b200430e50078dc6) (ReplayFast.packedGroup 6 0x25c44428641276a4bc46164641aa8e549c23684671b3a14949d78971110a201c0c886791d321bcc378864f0ca24d7c9348641106206eca9a85290db21b5c56f85f11bdd20c69d78971119622144b386c5100e181c6158ab91b2635c42fb85f10db2080c41e8d7b28de3602320c5d10a4a4ebc4b888cb110a201c33c86411042207c4188c2b157a524c2fb8d7a9d33201c0c886790d42512440a8e99277e14a4410881f1b254efe0db82349b3b551c0c88467277e36740db86a104694efe9df95469b3b4ebc4b8891512ce248440394450de2193c328935f24d235dcaad8d9d07c6128c20e555ba78a3662aacc8671ba1555e4338adea8931a8434f94491f3d35be0c8954c98571b140c8900903aa4e8c0448d6f24d230aaaaac8032199554e3e1885caaa3551c0ca88072a9f549c236954d902a43329bec6d726f9551ea9f952708e611b440a8ba72a8e2c8aaa5d0c705ce3ec2aa4c82127ad551e0c988012199551634095438bf21bd29c7c66d271e1872aa0c6c503764eeaa9fc46d1abd54f624f84e0aa7707f49e755398c9e3e7aa9bc5f70de554d633c8089282554ce0908236a4cf06f4933553187c6130c2529222aa5f235448e552d984a2c94a848fe924ea517aa95c80b22054ffe36084ef27fd54a686184072171549e239846d035d499e261926692eb25d44ea55258d863ed2059c1bd01660892a26c5152899548e09685f10245548630e896f92de1072a8fd2cb1125547634f8f9eaa371944378551990ce21b46db50a187020e0c1bd90a0aa2f47c441991ecaa235444a8c951723d20cdc82e5519862e0cb41959060aa2f0c7c190906aaa2354448cc9049064a462aa88d511208e0cc48c75515862e0cbc19591fcaa270c7c1919214aa230c6c18c904caa1f0c5c1969066aa1b015ca85c75305153046a858c1109a613246144c119822132c682550baa1613142688c12aa17133426084cf1875541e6c288071a6914b633895068a53181c294896712e24a644b988851382076c2968834937f06e405993ce8d13016495f461f823205d2294c6070d12187c4df81db116a22144b989c90a5126fe295853512e626fc41a544d81125132a84c1bd03762be2a83c66d0cf22d4aa82c6c10c39540e2a785430cc954063b287630cc953fe5ab86731be553f612a831704d553ee3a794fa923f247c4b854fb86c20a2aa7cc1bb03b153de59894ef1b1153d6277861aa9e7005c18754f192d6274c42954ef8d86202c9b08fb529db06e461754eb81760ddc17941df86a2077aa74c2fd0931539e1ec836ea9cb0c14395496f92de244a7f5c4a51fd5538e4008d38a70b2cec4338b38889b0f8c2628825278a4e1422654e1a5ee2402a6fcb2525e234e2a6ec2030d9612ac10d54dba02e3e9409e9092a9b319c44e65295a52a33a2a5dd4bb0aad535e0c881d8a52b2c4ca678b93048a093454b8c0b252a33d20dac8c9124d06be0da8019035d53560438a8ea9a7080c9e954d190fa238492e536183764d82a67d4b919dd533646193daa88f49cca2f5009837207f433781930d8a511c30e896712e24acc4659009044550264a488c0a52b06e40fe9295272a4dbc0989408a96752cc4604013928e004aa65c05301e153260648030936b03244da54c78f4a0ea418754c58f3e4c62a61c69d0dd953069b181d6a97f030c18754bd80de4f9a65fc195197d52ee02792be99e352ec6784cf38ea62042678ccf310ce33c2a5dc86d10d233e2294c529106952e64368cf48453134c11454b78d721152a5ac7db10c552ce959945ea9631334114c0ff0451089e2638226a95f014c14554ad8e9652ae3cc872aa95320ac3eb949aa94f0fcca52c843092d528e1d687e0a8bb0404a2e85baa9431a4c2c1549f82020512a4ec1010445526e9ae8f9ea8a70814a295499928e238a3e9c7d70fa61caaa4bc74d0a1952564108834a927065c9ec549183fa4992a47c5230cc94ffe30c93ff0b0d52362779038a91720ec4a45489902a521e4059485832e520e2589100a9032304959895d28c35184111547f8e8a49aca3ec719102551ee401924aa8f319b4714456b8ad616b23f7c7ef102551de05f80f0a8eb146c2e3547383fa0862a38c3ab254151be2b28948a8db193c33181f8a8d7015428554698a2a16daa33c23b023b046c08e8030927701cc49d52718a2a49c2a32c755257d518e4c48454a8c3190c2dc427784ee00c2a2fc4c3040a0892a2ec6930445516e28d85fea56f19ec95b54599186085aa2bc08903a9515632f85cea85b035ca16545389964f3aa28c0550a19513e3fb925ea89b06e408081d728374d8ca0d544b817e03d2a24c6630469511e99f861ca88b1a0437854438d860654405861ca83319dc3fd863309da506429d54418d5e16b2a1fc07d0ab950f64ab88c6a87701ac0555271820249c2a1cc0ab286f00840d5543590863e7aa19c96111a550c602780490b5150be2d280550a1d50b636488c312aa085c349857ea85701440785429814613fc2ac54278f1e1cbc3be94258f62260c4cd5423841608eaa10c04b0155507e01381aaa83b1c64408453f8a7e3f4e7e98618a83723444af9270a833190c0ee45c3a536170c2b754178a361722a0ac56b0b4d504e0dd81dca82314542dc540f809e142aa06d2970155502e05f80f8839707440e55409a806259a94ac6cb0326)) (q (ReplayFast.packedGroup 6 0x17b46a88d5901ae1b242b2857f0202500c4a941d9ab0609142368c230c821b3433d957d08e611b423381d903f608140fe8ba12b16537a0ecc46708da11cc3209583049a1b3433d81d9031618b42768d37265a562455888d126c6233c4aa81bd2b1a351c33a9379164556362e8927b0bda353c5d38d5701ae1b249455589a4ca56220ecd583049a0914239846d08ce0762ac5c8432b02125a0eccd3710ce308c59181bd0cf2076445a92b32b1207f45d35589a8be06f480582232b12040455855899a7a35ac67f8d572b0f1f6c93e5459919e035c3649458ab0b19e40ec5583a56e1902ac0c67b0d9a55dc3f8925f2af155fe3a58812aaeb4d3caba9354aafb136c37847f787fa1fdc3fa8f9eaaf7082c127557990261d443165577a6aa4d3c0c1957580b206aaab9c69f0d421262ab8c2fd06cd55be300956b0bfd55b62558d3aaad719f4487556983164f6aaa8c2411ab953ee33e855ea89f11b46b153d580a201543164d5d839235729ddc499289e124a94fc74305d135769ea8d35839208e411b81cd253d2c869bd88628223042c0888030907b014ca7d4641907a19042369551164235946ae84671a6a1b0c40081bb27762e92ab3c0bf024d556e4348d6caaa320f4aa7c46d2a9721b46b45529a6ba4dfe7cf937f10c1549e3be950992fe238a590c46d107a19042398b2510da2c82a83c24109c1227635785a48d73082c11b45b38ca219842ae452793164c2a033c1bb10421ae430386730daa064c97881fd016622d445b9363099a4acc4b988c32532262c11182170c3652dc2d98067016e010409a85270aee041c278893f11394d8629081130b91247e48f9529081a1024888491fa1824544209910e907b20f4436891e907b20f49b08bdc9fef12947fb41c9840e072411a536188e620f457584671772554448f86b926c153de1f18c38923f20f4320891f17c153bea4c84f097c7219c5f14b6b898606f4933820515af247446a822a923f20f4320847315ce20f4320846717b2201ca9281bb176921ce9d7891f24cd20f656b84730c8221cc296883d03fa11b42338b6b037a4e947148b5296d72cb46c2950703720644a774ad790da21ce41e822108e6119caa894f7107a21cc23981fd0442549c23695092a9e19cc9d2487388e6554432084671b1a55b45ad483d8c8211cc233883d2aa2559c439956d1b1921ce56b84d909b6127cab38473107a5544a93846d08ce19cc86290bf16d620548668fef10e607640dd955b1b1121ce33990bf16d61afc15788b726c6230c4c5821f2616034c2e8817700fa0b4caa590bb0e620dec3ae887307952b5eab38473107a5544320846715ae31446268c2f0d7e4d8256bd56708e620f4aa886412a4e55a4ab584df048255b435f8673096243b45b5936115ad55b66f986c526c155aea93883d08e6554486184ad09c20f6467a556988ce549c320883d08e65544ab38d8d1b1219a425890c309be09048768b6b1575559e41e846d08e6549caa7cb572aa22054aa7880b09b64332aa7cb572aa2553aaaac807275e065c25183e312dd55363be80912523222c4cf483d907a11b423995270c82136c9488197100e55329f9c3cd0e764fcc4814d8f90ce363a595c1910d7e2caa948c81515c60644aaa4b2ba5224e8a41ec64108e620f4571846d2a4e12c459554858b8217faa41c0c321df01240794c1d8aca16ea5b5c6bf16d607540a1813d08aa4a3410f4b6b8d7e22dc9b188c31316087c0a0930a9657064440a880322012b8e4368b52907b549c2368197100e2054a414641aa4e11cc23684670c82137c26d824521de30745718b2b102a20f45798803290920f60c8883c965743bc0fe8b2b037a2dac5aa956583fa51e2595c1fd185651e45955561832e44025b5c67927492b96933952f28bd2b8e60e846708da11cca93864109be136c877824510062b94ab08ae32aca2daa5d9d37b1f3d2b965d98ae52acb2da4a92556195d206f4aaec80317b654960ca9524983b11b460e8ba6aa7f0bf424954df90ce2eaa60ec46d08e6307459153698d5e218260ec46d0c82119c1228c1d26d254faa49c20d07fd30760dd81b918394da60c986c508ce11b423995270c82137c26d936921df09341229493164a35845d494df184a2acca7686c5032622d445b81fd2566230c1118217020204d406b81331ab235442f490eea92709341229492a9df1b147da54ed837653b2a49d551102a5574a77949316ad53bea7b950929de313456b86cb096207f487693d3027a5582aaed55117ba53bc5755551aaa22f740ca8aeaaaa306440cb8b56a7fb1fdc1ff4d6f839a4ff2320c64117ca11b423995270c825544aae8d6f032655326b7d55d08da11cca9386412aa235bc6b0555d8c8255746fa556389721382ab0c1fd042e230446292b326c6088c09b81d4aabf045411b555d88da19044058d68aa6f1b3ca9b501b81ae406aaadc80b1a7102ce0c9866f03fa02caaa8cb57164a202c5758b2516ae065caa6554f902a524e40594828c831904239949316a9551e2f886f2a927524caa381971006553aa49c47315d21906320955117b52da60dd81b916d120f640194828c8320f43208e99277f219c6fb535f822a08e274cd4490de23676327865126bd30ae0fe867903724e9241ec6412a8e19e46258831837207f49d24641aa8e064433c8467275e) (q (ReplayFast.packedGroup 6 0x1a9479b84991e1a1f9c60d8f2e8fcf3cdc78686a70d4a12643f38c1b88c2304637086e31822306c68a8d0a8fcf592c7a787e71dea0ac476884391e7d1f9e79b8f171e9e592c18a87e71ee24d0c47a890d1d123cfe4268f749d130abc20284391da210ec21382bf057a3a2479f965702f611f422383e88fcf3d3cb2586df0dc21f9c9568f6d10a210e47ba4f0d9e1a0e041bb8f169e1b3cbc1c68f0c9e6f03f4b2596510fce3cdc698c6e10dba34b6b2d8d2d10da34c2b2dc86910ce34aa94ec6a70d4a4a727c5cecd1e5a0ac47784f019e0221447844f879f0e21447c5565980de0aa2b2bc2a7054a1d9c0378e2cacab01bc152565388fa2762b28c34b2ca1593e3b382a89ecb593c7b2884b1eb95946b288f5d109610e47b256518872593e427884d1f2159364278f349e733ce479656219eaa21347c547e7ac9a0d9cb1087e71df9593636f86e11a464ab477ed64d2c9e3b0415f8efcac9f0ae41588ed8ac9b3b1479882b51dd13ce64268f38ac9711b43cbc6dd0f2e21a44338cb0ac9304cc1e64cb380c202425f6c13100c2023a4bac97517f61334644497589a6133c5f647978dc21b74659886d19711e563ca879712ea214ab23ccb12c8b21a465c5643912e4c5ab20cc8910ce321ab1ccd23076958de6ea96289e6f3cdcb1b83832c7158deb1b8f2e9e6f39bc7b883811e6d58fea8f80dcac7b00943955613874e584ab1dc0631a1958e61b88399072a3964b098ee8ac6f0dc41c2837f1cc6584c77a56358eda0aa2b19c38d01760bdab18c063052d3a6e36f86e3017e3a6ab17c6df0dc601ac096562d8f260bda74dc14d1d3558ae3ad877cac5301941cb8d0cac4f0194686562580de00c268ac4c31a29588e23182ac9a471d8436f86e10f321f72686c75f0529304e36f86e10dc6306c69181011559304637086e318212a8636f86e3182634340808aa08f671ecc39547e78dbe1b843d2876d0fcd588636f86e10f4a1d843f3561f81921f92b0ec1fd0d7e085aa5bc669296d586e3be961992fe23ba74dc06b02493a4e74d88511d25585e3b68c62ac2b00fc13356138dbe1b8c0648073025954ae0cb952aac2303241d3830eac1f0c5cb06c03924b9582e03c80730b9115063cf83450a81582696687b0aa4f1d6ca93560581725812a93c7352a4e581aa51c7990eda1704a515607807e4972b02c79306f20f1ca7082f6a60b0194982560387560c3a982c75d06fa0f1c98282948def1bdc37f87b0ac030244446c947111957fe05c837305ed273e41d84c30d9607f411288cf1186248c4e7821b09060ca442953678d0609249b355fd8a2a17642dc555f8482557aafdc7f107fd560e024814d2b0557e63cc87b6abef14042d255f58a9a1d1c027850ea93f175ca4f55f38c3a4a4c9d053ff8cd64ffa063c181018e00c2af8c07324c957be0e782410471027633f809d034a07e2af6d06b23320cec90a55eb861a0c4c061836eabd3013c3a3854d0a19579e3cf874f06961eeaaf2c34900a603e2ad0c39f061d550620184449fb728ec50f89ef2a8227e27e6cfdb057e0ae41618fcc9fb7568416082b51fb55686ad08fceabc7468419b9074abc3006407955df8f4a52faaeed5dd236241fc1969212abbb5774838832b20a1577619b8331233944a67e3912905664462aedcc5b19b633d2aecc04b015d575e2e487e0ab6f575cadb906106464132adbc3292b6d575e84091b3064247f2aead5d5064a0cdc8c955d5a0ca0c7c82955d382a205a42e455d1802a00840d655cf82da1382ae6c2b505724662ae5c22d018e048aae4d5c92b9648041929086ab970c9c19e9062ab9348dc8fa832920f1571e0f480a8ab8b008c012937aab2b1d3caca8286a3735714ae391b9066646aaae3c32b065e48daae2d19b24360ce490655c3809a57063a78286ab7f08fc11a55bd87520a9aaddc5e90dd92b063a9828494cf299c06d80d5158124564038914ab7340bc18f902a94cf299c06c8bbcab6f0cec8c755b580a60a0aad9c64108e956c60ec8474ab5f34fc2618c24ab5b133455055ab8f321d3caca828aab530314a1555a7a51a086aa31c8c328c524569d7819712e2245420f5195a32a470418e91a0ab4b0e7cad1c7a50619568615d917cab3f2ea45e283e31771567616d8282a9ef1afca599472a4133094a7b8c2ea34f35946da83e31b19403e0dd8b2b8ce62caa489d00f122546368c6959d24120c5c8d3559d863a0c8c8cb51e7804e06ca8c6d1f323ce0cbc8c6559b832e4e3a834c0c527aa03c2825d59b20960c5c834539d8cda4e72acdc3210636465a82fd05f23ce0cb48c65599a6be045c3f055978e9e0a12acac01b003a4dea49dc6c901b6087210fc76d1275085610a868f043d564e3b1882eab23297c2f08b48ab1f155c1738558ab1b4214419907eab172184431882926b9562602a9583817e03caaa7c0c301e554b64cf877ca9bf096c12c82e8a8b3015c319544f80ae016c31654038e2a006c39381ab10264d52938c70f0fc1499615688290eda21720ecc1d92a9e513a7f4c4b304350766320847308da119c366867b2b060914126932d0ba207645928d3917523094a768ab303fa3fa493d85ed280635446ac84ed020218b4111818b28b13fa65598c25164a35247f4867703ba54b445a8d3f25662574a58926524e234046b695871ab1500e0fe85d124f6) (ReplayFast.packedGroup 6 0x29be0818a6e951b2a3465d80ff15252a3608281011519391e06487a52c0539169a683b29c433884722832b06723cd2722cec506663b72720c0550e9a4cba71ecac709862af271dcdf91c6f21a46ff41df8186077a4c9c25313250d661ac83ee9c630584a5e4e2d80de02a245ec8bd1d1138867ae8f2d065e3b3270ec0532b813866061830a9c2f1d24707c053050d382e74f8ebb065e3a9a700d3212c29348e3b382a69a171fac1f74cd9857e0cb462d4c29840a4f3a608c74905c62a860268286903f0b5c70747f98122222c47047e78e2e1eea32dc31b2c090d462bd8cd885471cfc608410b8fce0f3c08541dd8b6a2b4a0bcc6a70d4a53a2085d64b055e05e4085843903ba2a8445e876712650776085843b0cba1a9c2138189087205e423084bd0fce592c15784051c323b147448f291d020acc3a28ee90ece0aac039801504b605ec7628f2d062a3cbc23c82a31c121fa41f788bf11b224a44c284b51e6a084c0ee42a386ce348c1d9410b897a3ce40bc84bd2c960abc705810b1a160dba085ce0b02f2118425e87e72c960abc35386a50cb6197412c827b04fa108c21b87f90312042c71082b705863bc47aa8e090ece385c1b5410b8d4e382c25e84370cba108c0c4865b0d4a1fe413e827b04b209840bc846f08c21f9c1b8964b055e101436e86e31c0238241b58e170ece207c151810b1852093c1a84e17855e0aac01280730e561e641d94e0986020bfc1518e309c0338041a58e2d056e3c02700ce37056e380470b8e1d2ca6382271bcee71c7a3bb4b298e7c9c17382c25e8f649c6358f41554e2d9c6e21447184e0b82f2592c15783611a172a8445e8c158ece0eda45ec8bd1c5a0af476c48bd857e30521a8c2c31c1507761a88e4082f307740bc84bd1e7105e60ee8461097a1f9cb2582af117a05e47078f651c8e39aa40fc25b0fce1a9c351865d04f6108c1b0818901a20a8a0bcc8bd03ba11bc23087e72c960abc353865d18520ae468581791da2207c77a4d0b88de118425e87e72c960abc353865d1d9a3bc440fc25904f6108c21b806f03120aac68582ff054505e645e81dd08c21f9cb2582af02f23a6c40f83af076601bc4f8c76d0555207e1a483511dc6214476e4179ac96077445e8c290572118425e87e706e20abc18a8e4504ba0bfc4f88efd1c7601bcb0982ab1c9e1c6c09983c912062404486889102f2109440f8e49807a4aea0bccee3080a1114764804b0fd611e4018817907dd27c63f382ff04ba0774353865d0d32192c13d8423086e0d2c9aa81891e0227c4b124e4588de118425e87e72c960abc20286a70cba0d9412c827b084610dc0c48d0b1cfa38f44db8ee69a1701bc15580a90eda0a8c08583b2985312f42028ed91eaa3da421b8f871d1e0d2c1b08e48917b077425e964b057e5884b2584bd08c2098415f88bd056207741578e0f109a3c2245ec2af1f16383c7aa41dd88c212f4b2582af087207747968f8b1d9a383c73141dd887610e42378461097a1f9cb2582af0dba1b8c0ee881f117a093c685815f02aa084c1b78e3b18520afc7224c299c1e58e245ec2af1d3e0ac415f8ea31c1e3ae240fc2af1cf20ac415f8e7d1c1e3a3a0eec43b0cba1a9c213818908721fec23784610d4a12f43f394e92c9610147948e811e5e01f415786e10dc611e473787751c1e3ba42248d73165235d4614881f0cf206e40ee88bd106939be7628043055e0c5477e8f3104b61cd4737826f1c82237c1098e93925a12d2724cf1f136e3912723c34b1a460ec24f9c553015927c674986990d46139c2d689f31f2239247c1857b042627c24f9c4e710a2391c7be82130c2e27ca760d63f04dd0a8e38d82a300613a267628e1905823cc2737c04900de02a415580e5275539ae766884d1dc5399e3b382aa9cc70afc7aa4e5f84064e4a72bd32104dd394e3f5817b07d9383e3b3806f055534c63c882f68fcf12f43f34d158fd605ec9f5826e9a171b8436e8d0797ce2f7c4358be4982b0b0c7074c11807e09ba54fc76d054d243e970892e8fcf592c15787e7153e395c6088d071a16192c79c964d0f121d1421d83b70e2e1c643db890f10213046b2587e7153e341c36f86e10fc61a9c35284611a2a305472990a1056230447278423092d345636f86e10fc63bd468a8f70982b592c3f38a9f1a0e1b7c37087e31a62592c3f38a9f1a0e118435386a51822305424c4e57953e3cb43f38e5f08c2395a72cc0730549395eb2586a70d4a3d3c72b8c11092e126418184232c2658bc5504e5786f60dd477896131e25384e0aa84e09a630dec1c18f049a2b0dfc6984d0b9dfa10e479c4d07855e342c6838e589a170abc6858d151cce1d9c702c461054d345615782c31c0a1184b2a4d0b855e341e039846105493056064962f2ca22a82609caa11dd238641598ec495432a8415882b71c1d2a8670982bd1d812a7e3f386df0dc21b8c3f18d3107b604a472f8e6f109e39ac1a28e57071e398a3f3c6dd0fce2a7c1ed965b18252a7e54f8f4f0fce1b7c3708c151e2e0e441c48f711dea4ab45504c15982a3d3a60dc78f0f6130561a28aa1909e3db254fc7e70dbe1b8454f8399071a1f8c7b08f25068a213c7c64a9f8fce2a8494e86df07b6304c60a84d11a0e040454f4c1587b6304c36e86e318292a8636e86e307b62a8460984cb182b21a460a47e78d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef65df85d517795ba6415886508be152c24e453b8a2a174c29d56e780e60aaa9d4c1bd099a4ea2b72c64f11771d343a5934e88a306f4266900b051e114229ec1db117614f24b1c0510359235e4b188d704455b8e9ed932327695b863a687b8adbf55ac21d862aadbb1c5c3dc56db8f3e0332b6cc7230f715b5e0dc927504455b560358030ada71654a3556d1809606b2b67c6c901b6086ab55c4bb2d555b3640796cb8a0218cab64c73504dd5b1e2f68d80ad8b0fbc37d826ead87035410d56c180e6048ab5fc46305515af625d953ea7db13bc9f69468ad774f5407956b989fe4a5c9ea944f00b951a62e99468a87b1594a1e857e9b8337043bb8ca0ad6f03b40bb4f918d9e17a47c8881aad6b17e43e056b38a023b62b58c8150d5e1a7c3f785010e96169214fc82b053d5abe5a08b510bb6297ab56c1b91ee94d26316934926a9520608085652902086ab55c2fd2ae559f63bb925aa7db59f49f656a989de4fb633686c10c3137a66f487db1a5120b641693ecad4f0d24a8d56a58e9a1422b51c51b0bde3f4ab50d31f11255a7e3409688ad3b175c945569ba47615ec83e56998bae16e2b4bc65510b95a5638687e0a60f19ec98356938d02146c2f68558ad2309f41b3568f824a0eba03ac4e900e9256e454895aa5df177c97754bb8cf64f54b294ff18bda146c34094bb1fe15a363a687430aad5a2e45588cead1317b437656878e861e02b42c82910b95a0e2f79282ad034c3c279567f85d60d92b3ec96112d959ee2b2895d129218fc2db56798e2a1c9c409567782ee17040b8567580a65432a3ec70d28f958863898725102523ce47982aaa5771c34b10482f8e361c9441792baace71c4c38d8780ace31c5438e8782acdf1c34344566d817e2c12b35c3450f792c16035812294bb2c140458a5cacd3134c84b546580b651924bbc88712ed599e21b966580ae0a22b31c5530f11187e2f7861eacc3015ca96565f8c964d3ab2ec1830801596ea8083b6acaf0a94153807711e5594e33d930727f239aa286c549252e14322e1c6790372076a28fc51f0b851a2e3cf83108b0f096412e83648b0316043458586aca350cc378538b8a8e4e2a14fc29f08bd59360c1842507fd592e0c18496ac7f1d3c144563d8f3e1edab1cc74528fa1e0ab17c7430f02588638b87b6ac1f1c3c38f8812ac0b5684abf4e3d9c7a132c2688ab6ac0701ac05455ff8ea60d5470743f187e212d2afec1b9293957964158862ab8f0d6c3de55c18c961ad2adfc6e1258e030c35a8841062156f63f893d8ab771d2c3a68632ab431c4438f87b6a1831b6c860559d95ca323aaa9c79f061954b63a7828aaa4b044c0ba551b818603d2a89c303093154363a98288a9ff1d2c4085447a88e3da2a7ac6df0a36170aa6bc0c907691396272952ca9631754945548b898e30a2a39c7af01b2160aa2dca1b143e00c2a21c55d28b6156aa19c64f286950a63a68688a8272b946af53ef8a3604326cccd4715ca36629f5c06f01594f663a98812a7a3124c22983b09f531b844218fa909314f3e543808919314f0640088031abd4eae1768482a69b4a5c0fc532f802a005c0914ff18d0217b47f85321903a554a982c5650202088ca1985b8a457467c79c91eea3e747cc900922b08fa48da8f9d30523fa11e48f9530588fe11ec91352bb89d2183c33252ad978e1ddc5bf52ab81ca03a4018529d8cfe06849f747e7876e1d0c3f352438c92195c0fc5195a32a490c19783172409490e910832323e148c683a86172041478e0e08188a397071403d51bda41e486430b90eca30f48dc918857524653f8e3268fe2a30b147c03d4ea3814a3b9c7514fd38abe15643a392be8ceb01ac02480ac8a7319d436384ef1002025e7e98538812b02540008096a1830814a45409b838a026c0fc5013846e08e4350951a9fc304642f794169fb320ac41383fe9fab073c11c4f918c9a1bba7c6c86715793e1e2f886ef0c9a19442e486b104653e0e36094f49efb0ae49824f75901654927b8c6c927813db60dd94d69ed319e49d94f658cd64f624e5c25d13953d8618d95fe9e9f012cae34f3f857a583a79cc3172a253cde29694fe9e6b06f4a584f31897253a2797c67d2851182e33c94128a331afca39417d8c1605f2272c4e50a3138c61678e309e531d841db4f258eda56f278fc6cf2b753c5e0e195be9e271e94ad04f0d81865792784c04d2b393c16120935e9e0319bca21426b84a209aa4d6c041135916be1d485ae9de3070c7784e6b8cf639aa74cc2451d313bf6221950c9deb092c95b4ef1847e49a22e1c60d2555032e35a80cb0b853bb62b295fc9dd3200c4008a0c9dcf1c6c38987829dc7490c92a857b2109280e51887af14053b7627384eb27a13b6633d86cd269d3b16275872109d21c6c2f88ec50b913b4627384eb0d9e17dc2d24ec989ce13a438d87130d0217e42ab8559014e1e0a73ece7d1fb20aec16091869d8b04643ef85c69d7700743898eb985b60a1a73ed01323c60acc8de49a59f9a39f44d29185057a3f82751c4e709d21a142ae4e9b84c256dc19c95d49d1f232c10e4e89abd60d9a740c0a50d0a156273ecfcd1fe6467415991ca9cf34c2c94693a29cdf3ec415990b88adb430420790b887ef030c1fb410d821a15b42e44e6b8d9a18b2731c4bb05fa09f41b24e4f802a06aa65dc66f1fa9) (ReplayFast.packedGroup 6 0x231446392b3122e26044ab8d8b104206f4a2f900b044603f48e5828d089e0f843478da71a3e12e4a9f468f848e5ad40698469014a362c41086850aca4a2c2c184ed0aba1dd44258834845716dc08980a5048e0f6c94e809d25561a1404d81a701d2039403a81c508e65e44234818b01a65ad42e881750abe156407e811100e613f4436822a8c732ec42ea8bae845718e46418c6718ee2df40de84cd03fa1b2c258822b119a087231cc60d18265c2a2dbc113014a091c1ed929d013a4aac34280e901ca01d40e2847308d25ad430685b723065e2a30fc5ef2a4916de12380a51e0a04440ba85f92f15044e34280a5048e4a7404e92ab0136069c07480e500ea0714239979108d2062c1ed8bbf02263c1430f811102ea17442fc8c551bf22f9406981fd2c3a2734460863912ba138425c834d07661f0c28f85b71afa368c7fb8d508a3f360c6d58ff71ab1044e123846908e6026c0d3818b01a61834052868523062b5c0898a9f00e6595c15396830d321b743b3947d269e22f42768ca28227071404d81a70316034c0528685230a03f40a981130ab21f042768ca31232304c28f868e923335f46c68d830baa445c8a382bd1f891a3e0de868f1231328e63d8ca3194a2e0465886c70baa12c4a1e8518923334ac5ce8d0103fa12c4a0085188d1f06f426693a9123224744aa88d504561a3c0fe8bd717c252c45e851838dc6043cb2b91ca95af091c0e2846908e61834052868524f230bc6228c19051e2b5c7efd657054e1d9c45e4ad7a30a054c08987c1188e31442ea8fdf23060af48e4409d848e029494e83db177e1a140b8817701fa17e4237847308d202740889795093e12e46ae8ad72f32396462a846908e611bc052824707b605dc2fc817101fa2efcbc6818b01365bcc064836925760edc4d28cb4af3311a4239846f0d0a5d7443f863103165e3462a4ad788e611a407e8ad72f15596eb2d8368af2f21b45fa5795ae52032403a979106de1e7c3db84fd2f274aec1db855caf2321fc14487490ab92b5ebc8978f104221b45ef81fd1a5232bc2668ad6af2306f4bc7563981920c4a04ec0a50d0a13fc04e81a50c6258e42d954639ac62dac6d946718ce21afca318518af1f21b46c5578d9b225e34689959f8986567abc6c4cd1b72567e41d82052ee6233c46189230902469c28c959eaf1721b46275647ac8e32bcbc4c86b196d596e609965b13495e1e105943524fa198c723823a911b1ccc29a8095111a13c26fdc86d10ce37eabc2ce992f075df46b45781809a5dfe3a48288aefb21b46b1577b81920c2abbcc6130c1a06cabbbcc790eee351abbac1c3047e08e29a6c67f034a4d32bb9c205037a130c11557718d8e035ca3194dcaedf56dc1b68c5aaccb110cb32576d8e5e1d7429b877caed71ccc4c9976989e224fc473576783e202a2ba1c74111b624fcba1826caecb4ebc0cb95ed92e2232c10a504dabda4132af8c8011069535e18694d70621499693295f1039a08eab5cc67d2d715d8e3d38310aec319fcabcc6d12af218babafc03d04260372baec4392a195d6e1a3975988620a0ab03c2bf2c0d5d5e2bd9755816e037aba9c06506fa0a52ba8c06f059202baba7c213171957b6ba795ed06560cb484055edae9e41cc19b95ecae9f0ce419d832f20d54136ba7904d20920cf4af6504d86664132ba7d19f20a60cc48d9574d8f4e0c32964c1911fc9179e2f392c8ae971b5c35d946eae9306040d55747a7aa03bc94a57458c1a5d129f0d3e129ea5d1630888189f0f20849d4424391d220ac18987a710b908ce08b8f8704861a7435085c90cc208caba1c19509e55d0601a872f0af65cfe29a84f0ae7b02ec179573b869654b2b9cc3fb07fa008438c82ac8f531ea41875737832626fab9ac0f726e95cce0c98fe4ae63257495986428b7b0404959895d10c61f0c2de4023804600a40914f8784863e1a7c1c66b1f0519d60a6867481371a1404d4e0984b63822294c6770a511e563c88794abe71b14af950698c1a41a2a01c02d280556661209598939f12cc4e7572f83764e9229fc66b0a7d4bd633792f4a93720aca4d526d849a49b2b70d6e10b4d5cb62f18dcea8ab5154431572b810e322a6d8c80b1b61348608080ff1a41235e08088d70b755036002852128195ca61b5963f06c9413619a904c950b2a140448c96ad97542cb65828aae4f13ac27385ac99372a240448c9aae4b1f6cb8e572390d22d82b90c025005613a409185c88f771d3c13887baa7df17bc9f7451f903a147ab8fc5ad0b5215a4300571d823217acb8dc5690b955c662ee8d80a73f1b7c9cf45038a0618b2b8bc0b10f122692b8ac59b0b22171ab89c58b0d69517649f899a8c8704042ded45d0c8616f2b88c7db2ae1089e1028226aae315a42f39474a8c315940809460844f03fc11343d187a255c2b87c4ad12755c3626681fd04495c2ea80878295af2b5c9d4570983261872b77c0d32ddd5c1e00d802d03555c169aa86330cfa4baab81c74d257d5c061919130adff00e439d826cadfb015c0d956fb8676452ab7cc7550a1d5bde49c88eea7f318b49fc9354adeb015c14156f382e205dc2f7812cadd31a140d296b8830720ac309818103064f84b7456f184be096c22f56ef82e205dc07e85d10b715bb6231821eadd70adcb1d429f83a20a7ab5bc25f04ba124a5dfc5f52d6d)) (q (ReplayFast.packedGroup 6 0x310647a92cb121a5b120e3c1c70d0a20b25ecc47908fa44ca5e6c0b5055601dc3324bbf91c2185cb404bbd883226125d8d2cd04dd2a960fe845084db58dc1364417827616d45524415803e005c056440ba2820ac4892440788162ec45de8415080e43e2205c40b082e46dc20891a2882f102420b91a88817435486b840b21b92ef65d890f7081e44025d8c419082610349144baf98a2219c6294ad796ba219c5ad49c1803e005c054491d923a56da4b4cc5b2ede3a6c48ed5d5067a0c9c823491983ee1554058419b82f6066a2a7c54f0f1122f63f583ec90e71cfc20c804304d9212600f801705520bfc14347c18e6a09b23cec8ef11f61e6e14a800905ed1b9eac495830ab11af6359823a8ce319dc9bc465d8d761784373463980d6559a2f7c24b2701113e0ca89691e0110be4ae92b303fa5182119c5f1046509fe05286850da213dcab585f52dd215640d0807501ce50520ccc17b033108ae28e855c842300ac00e80f483c31d44a2841a7885e497a096c7451025044e0108027024d039629b8aca80bb091c1ed956300b9027600b844e8137005401081b301350176237805d025a091caa28d6280bb091c23980e51d4601740748d5d048e5514234812d013a02941ed8bbf022637846bc8bcd1882367c4398dd88227091caa2805d01d211bc04e80e508e63a8c0d3818b07b602945df812d01a6044c34296a308d207846288deb1b6a37cc5f082050aca181c36084a3043a430446041e1848e55140c580d303c231246c28bd91b5a081493386c909460874464891c83c3091caa28685014a0f6c5df80e903660084338818b100e19b4a8284e12532498c4e08fcd292a5e3a0d3c0a50d0a026c0fc81c12555044e342824708de11ccaa18ca9193e32c45be8c77191e1b040cb93af0946080c087ce8f12e10176052824707b605dc2f785f902e203f42398ea308d211bc09680e5013a2efc342810f2796026c7f181f9248651b4369865d0382069c02e887f2f2209fc2d980170226084438b87190ec215bc35a88631091017602e89a505560a941d392bb06d101762a3863900ba53241b441a797ea1af4658410f814a091c1ed81770bf205c42398ea308d204b4072809d177e1a140f081a7021e3c1408486711aba3c5c02b86ad0456596c657422b86261c3c38b8783134a32ba0d3c1a7045519c6155966f0a31069e096846f08d20f6c12380a502e203f40bb85f90316127c0d38671189d1b560c082108d7b320c63b8b6b191d19c607e94632f1d069e6288d8d2b3e36d2096c09d0c82039404e8247014a0f6c5df8ea3025a07040e292ab02e205dc2f786630386071c0d3461f901655820d3c0fd0daa21b435e8e3718aa50d46fa8db91b2237b46f18607040a20ecbb985652d1504b604e8247014a0f6c5df868503f211bc23481a7002a005c00c80e900ae01640b881770bde187c09683fb10da19c2347c821271d19c640a8d691bea36e46c88de307c6202c91690770af648ba30fc0a5048e0f6c5df861f0c734aec1db461f8d0a02941238469034e00540fc80590a320f6c02b89a50a8721b465a4519816a0aac3b3855c889f0324b9441a78a3e113c0d3870f0e1a091c05283db177e1a1404e96a303f2062c234846f1d4603940d98021004e184c0c082ab0ade357443686e50da638dc65a86e1134a1ad443f88371086156c2e8953d0a31113e123846f08d2029434281f9034e1c44387870d07b62efc04e96a303163a8c07287490e861d1c0d98021004e184c0c082ab0ade113c338854302ea04b40bb80d302ea03f42b786e50da61ad44248d5d0c3e138424f86390d7e1e5c3cd868f1aae17546a7479b9b4217546d4468f8406087446088c52566244434747978dca1c76bc78d908d1f5dcc7f58689a782315231cc639177a2e9c5b78b6b17c904b677884b907a204b230fc8371086357430f46718d0a07e40c08613031611a423786e50ab2174433295930da61ad441b88430392187e270849f0a32147e4368be48a331afc4368c5503fa146428f88c11186262422a94b70c6a5d2c6ee444f98261e5a0d3c24708de029434281f9013a0f6c5df86890512069c28e855d0ece113c30981b2889f54043708c132f1259120d3c24708de0a24052868503f202740d98021004e184c0c0822b093e072412380a507b62efc04e86e50da611a4155868503f21a240c58783089e26942ad855d0ba2197c5bf81a701a605c41b496f30756218cb2286712f2d069e0d38b7e8b6f21a462c444f8f061edc2ae879d0f36196435a41a7996a1b94bc581fd29b1044e05287830b65027604e80e584b2096c38e8715014a0f6c2398783134a280204ec09d08e63a8a04ec0a5048e4a7404e92ab08d2026c0d396b5022616dc43680e5176a2e94572844f1781039612380a5253a0274955809b034e044c43696b50d96039425884ab089e34ea072c247014a0f6c5df96b5013a034c94e92ab0136062c0d3861f022616dc43681fd01ca18d410e88c1122e1a3c6aa8d4d0aca113c8608d3a8d1f091cb5a8469022616dc4368d8b24ce044c123886d2d6a36cc227c4b90457091c1ed84e081cb091c052809d253a4aac08985b701d2039403a822b10da091c234809b034e5ad405283db177e113c6bc8d4d15ca558c6cf444f83fa029412383db0c3e11a404d818b01a65ad436482171182) (q (ReplayFast.packedGroup 6 0x40246c3871d0d9a19ec0ff890b2d123602485c0d7085e2284a4f48a98d9a19ecb4441ff8a4230b42bf8ab90f2e2cbc5db8087190a07fc293c797165e2ae40438c8500fa35ec5db80132012361c38e852701ae07f49d088c1085e36042f6890b2d26146c79780f30c5240922bfcab9176e35ec06b8797165e07f40dc80fd0446233c46988c3114e4e840a28191010e520469b45218e3a004c5db8797165e091493481b70a424ef46c34521a9921c7210bc01f01e5004e5db8797165e2ae43fd8013185a06e40fe88a90a4202246bb857f1b161afc985898713124acc4618955293a088c6c080fd02624a142898217043635ec6c3818b0cfa18c427688510b0115fe55c8797165e14840448d7700fa22a40098c2d0ff650545db81fd0f2e2cbc06b85271b0e064c33789d10a2613b44609693085e3602293cbb701ae1b240fe8797165e06e476c930709da062ca1693a1119e231c4ca822312ae360407e857f0ac64a02290c8a9176e004c61681fd0f2e2cbc0dc87fb1572263c6c385211af61b2406b85271db24c1c276818b285a4e84467894d116e231c4ca822303ae255c6c080fd0cee15fc9778d770ac649fa293cbb70a4235ec36488a9002630b43cb8b2f037225146c545219572004c61688a9131e361c3cb8b2f03721fec5db862b1aee19dc29081d703164c1c9e68d8b129e149a290cab9002630b4454898f1b0e1fec3158bb703fa1e5c59781b9116a4d8c959898b293a088c9858d8101fa03fc6c592a50bd234249838521284200124c7cbb703fa1e5c59781b90d8a064c33781d7116a22dc9b192b311864a644c5949d0a264e8430d930b1b02034c6bd84ed1b1615a436785e90b4d22a65db8013185a07f43cb8b2f03721fec55c88a9131e361c0c9866f03ae22d445b92b31186088c09a8512931f2ae43fd85d104024cb46c548a9976e07f43cb8b2f0372022409f81391aee088c46788c30a26361c100862b1b1635eca3093068a271b140c982168027518ca0c80fd0ff62ae4a648d8b0a26048468480130403178c2f094b080271e5c59786730c2a2edc50e8a19261626244c5898f129e4d8c45493cd1af6035c0a38145077e0214044807f190a004c0ffc19103b1004e4aa88c30d7e2734a1693a10e6e13cc0ff82010025144e3cb8b2f1b161fec5db8ab91b025c64916930b13164d8ca5b818b0a2635ec31594568a271e5c5978bb72616263c454898912aa261c4ae80d70aca5284b4c8eed028a13b42898d7700fa19f42ac54b78f2e2cbc5db97192616262c9b1894f131225544c3895d1b021fec9e68d7b29423bb42768d770cfa18c29e6c7fb0f2e2cbc31586d1279950663fd9419296e518aa64c245256d52de55c8e371ae23b64983818b09da1b3433d94b7118a26549b18d810f2e2cbc37685ed28af515c6bb54b7976e55a49834e37841638da977c797165e144c28d8d770cee4bba4cac8c712ae23144a78797165e2edca508d7b0c5635dc33b80890bb62652a50c6c901ae5a72a31cd8710023642a0ccab91b165064a3c8d8728c635c45db8797165e1afc339845513164d8ca1181b726ed518e5db8797165e064c35f867308aa518c4c454199b162ae4a3c8bb70f2e2cbc35f867308aa262c9b1894f0ff652846b894b7299235ec31593cd9aee02249e69418a9932edc3cb8b2f0ce65dc2a5bc797165e19cc5db86d12ee235eaa50cd8b2846198ca5054b19af618ac6bb54a1a86a4ee2a3cd4790bc635da124c2491a3d52564338d928f2f1e5c6c988671b2152062368c84a8f31784b8c92851af5518ea668bb6a8c3062c9d047978f2e3a6438e543d83fa035c2eb9480a82b49ec6bd47978f2e362c5db8c2d03fa3bd46c3846f1a6e51e46c854018fb621827f4c0d51fd14f7e19a9000a797045435c4c29837230a26c1d3df1b054ee64348d92a5db4bb446253ab8b2a56229c7c7492e154e063a99664a6f31cccb9f533d8416210c24c479b8ebe1e4c1c5879a93674b9497192b50dfe26ca94ec2952c321dea93cc1fd02025b5a933c6d109ee16924e6c0d729422732921c1c9023948be03983a7054948b62ff862b0c0148a606080f29b6336c469f4c21a35230828e5c80b1bb9472661291a99006202c62651a3a06204c47df4c21900230828c1d18322193b0619d873b1d81463e194918aa30b1c34b6e5183a25a0c848184fef9fde200456a45bfa78235a44058df48adf4a6c2df856ea1ef23a4ba695a310b93ce687b95151e7247a287bd19923660c748c74c29810e19bc93a8c28a1af0b749b550d5806209e4a8950778dc220ac33286ab1f3d3f3636293b883eb0b5473341e583ea07943324ea383da012c17281572c053a3e1bf87cc9c6f091411b4deb8f5e33a26ecc04b036536b625996ce8907080c25594dd0906034cb3f4dab953e5a141534da7904211426cfc4c729164f7c6c2495992b2214a6c2c203094e4eaa6c1c83b09524eaa240c83b0956080c2404d798d9a4a5cb294b3da67a26ca1acc6f90e0a0d641374ac9ab7618cc9aa85a10cfa5142542c3a70ece318a52eca5d150a02340438ac894bb297459e4d558e8e143a6a6c5750a6213c2284c5470a11347e34186f4977f1cec0218bbf177932963a1933a99471c7c3dc48178c2e061c40b880c8bcb16d42f244598ca211645e64c9f881a104488e4c8f97b2456c23c847f2261) (ReplayFast.packedGroup 6 0x51c45088a712ba05f42dd869109ca191a3bcc7390ef9011614b831d064e361c3d58d7922820b64022419b8eba14d439c961b132501163d58d871af22cbc0298297064e0c748a08739062a0a0c70b95ff080a45848b38ac12186011421191510fd6066c2928833102d066e41987eb008a185c39c8779101a14d44dd8fc1116605840cd81d301611de60228739030e205c9878701133e1de2560c31500a6350a14bcd870f560c548858297165e44c4199912d05b249d214bceb9226a1ce45608d8722161eac18a84311af60a5c16f82d905c23ef450d91371dda28646c58fd4852f44f421887390a4a0a0c9318285002a006402b804d205e1c343888749217a3ef42bd91370c2e061c49e92e5117e0a5c89e8c730576447c155844708a6394c8974c7398e618ac63a4d8b933642f40298d8a830f01140c34eb99b0e442c02d83150eaa0a2c96782d9086244b419991309583361c885914d05b22b026c5c93f24fd2b068a68d8722161eac18a8ac1226e435c70b8eb89583361c88583151582351602b8d43886e0a0a560cd8b1f7a361c8858315259e44d429a914d0f5642f493a8b2f205e15ecba0893d25ca5d6400c843115820a1489e87110c2e350c14bc411225e0ffc2238453223e018c3ae82bb052d350e6a28d4313131b444c4527580a657fc141913d08622144898514d9b0e442c3d58315143644b450c833300a644c4bac83151b0e442c3d58a1b1432014c89683332262287489e87371b163ef493a931b087a1d243aa9137226a453493fc03b0a6a13cc9bc86150ae206cc0138264a4eb0c546c3910b0f56286c50c8053225a0ccc8988d8b1f7a42f4776913525d65be42cf84312d953bb618a8d8722161eac50d8a1900a644b41999131143a44f439b8eed229b4c3c4cf8fd4a04b1d24a574fd5855e0b1c170911f226e1d7429a877c9ddb00dc18a8d8722161eac50d8a1900a644b41999131143a44f439b81870a6a0b8489b4d8b9b0e442c6c5912d066644c416f8eec9f470534a3b4eed862a0134bac4d8b9b0e442c18a804d0f563c2416d8d8b1d7310c45974d8b82c2362a036c06d03ce02a26eec0ab1b27007c0784d918092362e20a80f09a1705ec6854d878f5635dc197832309b244b26c0c0bf258935ee18a8ac10ea652bc6bd82d9143535ee16c8a18965f2cbc81a902f064e40fa6bcd10b22360c9c8884d779aee0ce4b804d77a2720c7c8b14d719336267cba1888b012534de3ae929c9a13013475c4c85959e036c5344c2d985a442c19b9130985b0c941909110968b15ec30b8b44976f0b649674b2f965e44e41929162965f0cf41949130943f287c81783172055287e196831b2215250e55c8a1f062a44b4818832506424504886894300b62cba4a1c315064a4504190910d0e9e4c6c85f803d0f7e2edc8a78799229a1e348a28617185a2b5406a80d9264e250c4588c851a96200c6ee4c85880a10a40ce817b227d30b68a79145064244341929141062a1d3c98d90bf007a02e43188651165e10c40268fbf0e7a1d3c98d90bf2b2e12fc157847724d230b417d88f5263e4b74b1d8187224214d41659148985b005c00a83710722048c8494bb7887e583a597c4312a592ae618a80f6943f0c5450d80f71431287621f950a9437286c19a83292259286e89c831b22952866818903f063a40ba4e6c6810bda530ca3a49958e8213cc4c7d49904d5179e2f38f829313016ca2c4987a4c21acc43a4951822a3f524a7c0890bb60512485c5150aca5bbc94547978aca51ca30dc1930c351c7638e8d91292a004c6c38bb70f2e2cbc4008e99273230b22f3c96712ba51a2100c1b925e9004e009871d03ff093495b41a3822a35749ea929702e1004e50d8a1f157207fc2e88013265a362ca3c85e30bc25c641008d771af615a428d957109ee19f4ab586d124ce179c2ac85a70e961e643b0929700d602fc395945b03461fb40bf93e08027361c38e8bb715721e5c5978013201230b46c888671d32364a2bfc6c52e11149e0c893c9042907fe38e8bb70f2e2cbc55c81ff129e149c6c0927b1aee02242bf824524f230b22bfcbb700261e5c5978ab9256e361c6c886c52e1225b44a88641275a3212293c6cf0bd2004c55c8797165e2edc99686f31b0e09148048c2c83ff2edc0ff8d7104061c740098797165e2ae46bd80d70a42361c293857f1182231c95988a7028a532407e8c2d1216522ca298d811a12364c4a2c7db11734da4a2a457f976e035ca6e4527976e1e5c5978ab9002607fc6b882031af614846c380d70e3a02246bb8527031639ac27694dd118e255ca5096c72659149e38e8ab90f2e2cbc0448d77176e004c0ff8d71040635ec2908d87299230b42bf85268a43064c33795f283ff07fc38e8797165e148461681b9129e251493a88b8928b2ae43cb8b2f011225124a7c797165e19dc4a2d27b1aed22e638e8bb715721e5c59780132012361c366867b03fa06e4a4e82231b0203f407f85e9250a4a94a068d0883ff2edc55c8797165e004c2908c2d2012361c0fe81b90e3a35ec06b81ff1aee19dc0448945129a22e4366867b03164c1c7358d7929761d446c8884f10ce3e8c6c995f924f9253606b86cd0cf63dc4462936303ae062c6bc94bb1f3925165db8797165e127c25b8f711a6e23140c894c083ff14846168ab91af62edc3cb8b2f0026)))) (q (q (ReplayFast.packedGroup 6 0x35ca1e89531709301e327885c98071b3c2f74c0181ae405a5ffc5f104912edea27950a97231b149d340978cd613bc2e98515012d2e2e0979734970b213c2c14b1383fa32ea252c1bd0949069e3f881a683af4c8c0eb49c583762712587c04b28712b0626592c892df4ebc251819712dd2a6e966826a953300ec9bc4a97898e26fa54ac4cd137d2a4e8e290a7071247a2547c4d1137d2a360fe866f2e6d29be0dd93b2894b0f8c10284a5270d26fe36584b1259123569d4952f1e69205e1538a9f0ede218a3c3c8d528bd004e00994ce8b8708e411b86630d663e7a2ddc1fd1c5114f64108aa483f74f1410184a3124e23247e641058e8a204438c8786802733d45c9801303f614f43de81052a8a1a0407b86f50bda338454b886701ae33dc74c8c0b102e213c81f410599ea0414009871d10424adc6748b9303f6576c2dd846f0d8a2004acd8cc28b7707ecaed801319ea041438e8821256e33a45c993d7162514f662d86cf24f654dc2f787892bb602c458994d51f8d004e0098b130496533a009ccf510da14f467781d3252a093467a81fb020a316c5c986791d32004c6058a97104207f4043927908a25b5c6728cbd0a7f03f44a2453d99ee219c67a4539810e4f4a227c24d2a8d041667a8469137e041465e8b130cf207ec62d886719ee4e6c4158e9919a652d46058ce50a7e2a5c0438101158104162348b13137e11a423081fb18b6041429c853d198a2a646738087077e16ec2278cea8b774adc45484df01621e24aed8ff28a7b041429c8371137e11a423081fb18b619e45c88c0b0a7a4e6c41593b121ee218c34f85bb152633345468b148b770dc462d83df0b764a5499688a90b8202c47d38b0f151d16ee1b883df18b64adc37986f1288a20542e0854f0162336c7d39177161e3fba29ec1b90cf207ec62d8a9b010e03fc7b496d7116a07f49598229172d14e64df8461049a16ec95b85390a7e301c43385f1181e14f4379453f849a551495b846103f6316c674880127322e2c0468b85032a3c047d785c28a7333146758c0d10164e645ca4105937e11840fd8c5b020a093495b95450b7614e46628ceb19ba30340ca8f010cde02340dc933e8a7311844df85bb049a5514a9b92b703f6316c29c853e8b770934af78b11202212fc9364539849a4adc23081fb18b614e4674453d8d3e4ec229cc1b92a8a54dc4009399171602343bb85390ba62e3229cc5150cf214f429c8cbe8a7f30246108c0518061b0c2e984ef011a1ddc29f4105937e11840fd8c5b152a2edc2dd810514dd2ede1b88b91848a2c4425f83df09c116ee2d8837103f604a42dd8c0b18b62a5c33c808724f22b045c44b15810e2b022ddc46111d216ec4338c0e8b7707ec62d8a9b077e2c542dd4a9b90ce2a6a2ddd2b72cd206e42dd4b1589b6137c85490a709a6331c2588b96952b16c41b88a99077e040c54a88e919f22c440948c0d09a6425c26f90a8962309148034a9588c233141b88cd5094a2c4467c84c908c2331466a84a5152a303412284bf22b52a56110812915292c461b88e99025230342638a95a12e136c85549bf88d211840fd8c5b19e223a44df94b919822c446688a95094a021c5c886cb0322534a560c2052dad26fe677882b1f3e1acc4dd88e908d211844368b15198a303466a8673037208149d28b949377090493041fb88ce07ea4a1c6c52e6507ee23981fa902f2e4c54b8ce119ca2036364943c8ef30f8c9c441fb99ea07ec4338cf683f733d4a6781d908da190474c92b709b65604589867903f62e1c4188bfe83f719e45c9972f03f607f410194a518011a460fe89be8c1318ec9c344558d7611522ddcced1eea331a272c59527150f9e02a932a85df1d1ca284297874658d20c7c16905dd0116022829706520c741938d870f560c540c78d7922ba2edc8a0418f831e0f9c81c9289259d0f9e21894af24c61d5488a42ef8b2a03da0a3c66508b623ca022c29706520c746c38315008a051c0c7843105de40c4812914885df10c416c90d724c640f20cdc25501760184437418f89b244320a3c045052e0ca418e8d87062a051c29285350a5e066c218818f24c60a0c0268f94831f0b640c7419ba21a40ac7dc819b05ca364216dc67f269d066e0b081691f89051e022829706520c746c38147033644341f29030833713640224147852e361c0a3803b03360b6c1728fb885b70b640cdc31d221a063e16f8fbe828f0a5c18e8d87028e1d7417782d91b0e051c3ae819a828f0a5c18e8d87031e051c16d82efa21a0b1c89042db85b2361c0c7814703370b34884418f855e063c39c82970652361c18a92b505b6266c4cf893f111613c42b882ef03360184048812f07ce0b1407b902a87cf03dc81642ef855e0a5c18e8d87221a44844a182c9025e32cc7df42db855e1de20cdc19b1f760b147dc419b859e0b6c884418f8e72586a0a3c2af028e066c14b8329063a361c18a818f05de0b6c815909100920584a3b42ef862a44348189093009a3e8a0a3c2af0e720a5c1948791063a09546c3831505de0e241c58147031e1df44cd893f09e215c42ba83e7128640c40b1914687cf0b6c815909100920584a25418f862a3ee47df8f951f4a014c6c041478e72138c03187791332266c4cf92e50e1621bc49f888b2c6218246a6937909e6024c04881bb07ce208c2b9866f031e) (q (ReplayFast.packedGroup 6 0xe1420b40e5828603927cac03b2ed5223601d888c813b02fc04e4f358cda57c2516c04714592fb601a8bec9ddb19e4a7c47978d8e1e5a04bc6c1012d14a633b8528932b011c4ca461b8cde186a6a6c7391a993ba619696069af31d046bc40bb863a02ea76ec34b2989342e2088d0a9da31e649a84ec982a64eaa48cc14d2cd915fe337857e8e7b0b9c48c41878e7a061a762c04d2ea104b63f6812c9b0713ac6c14eb99d8a03ea607c04d181d38761a796da8f530d8470e40cf819e1ea274dcedd01f539e61d38c630e2e58420c1c17f0305394e36b967a9c8352a4af24d918da25b2a6c5c20f1f51360eb9080fa9b0319cc9da4d79808e13d26bbc1f105d133f64668f7099ef081411384c71b0533c60fe8fe897570124a3b4b85964e064c5d54a4da09a28ea51ed0e30642408251dc36f002528e602480c302c603c251bc34d01ed28b63a094ef04d50a5e03782969457015472085a129f6525a514c3ad2c2d289639d925c81770ddc05d8d30944700fc2bc813501bd13fe1978335205513ee27f84fb0da5140e3688502942f0cb40094a0f865e004a506c6e30d6a195c11a4a09a1a6407486d83350025281eac88b5886175dec1858209046d27fe40191ca93ef1cecb0647978bae1e5a4f7c3ab2c3d27ae4f5912b06f2447a4f5c37f06e644ea4f3c71127c52776934866310c9276e08b86b88d231f6c09088b88d1b07241fd91528c13128c1f184c3040a06f496486910d1a182207dc0fb0eeb29444368a4083b70f5c27040fb8e4a1c4c07d881309ce1dd440840fb946e294407d81db13ba0094110802b1d9204942738ed91002276c4ef81012136092c7ed49db94a203ec4fc81db13ba3b24234880113be40244f741db89ce3b6407d89f903b6294400e8725005e276c125846913ce219c51e88432ca211bc3508ee9141a06cc1ff90cd272e456424e84732eb6327a4f3ca5101f627e44ed84e713ce19b412581fd100238a48ba84ef08de300c50449e78cda07f4714846f140d276e2738ed9003a00bc0d689eb13ce33dc51581932012433412689da93d7139c76c8cf513d520be3908713105d27ae4ee801d09ce3b6401781ad2ce627bc0dc819326de441429a910693bb139c76c8a3a8eeb10ec73545d58cda181c36b8515170914a62ed944c83b7175451240fb81f6175452889ff19e2288c74c8867145103ee67e8cf113ee36044f589ff14a228dc36b801d0e4a00bc38980fb147220440d6880103264e544b8888503b64bc450b8461141e12c426d910083b7064c400939512e2221433c84e709d2401c9348a170ca206dc41095490a52076c3ba943f145903ee6788d8119fa2944273801d005e03ecb108cf90356219c319864f2a3a293207dc9ff14a233c467e89dd0416139c390871b0e2612dc4338a4d10863e7c24b864f01f635e24eec9ff200e090467e8cf113ee36044f58a51003a00bc01289dd08c2283cb1081ab1aee06444018a2d015602247db4cfd93fe2c4467e4d87908621d267eca511b02361c0db865119fa33d44fc8a3b277a27ba67ec4e71db233f467c4d8793fe09149344d8193fe3bc44ff8cf10baa288c6bdcf170d4217ba6bcc4250c61110e9a784430c5935de33e8cf89a8710949cb4cfd896e139c0178cfd087618b267ed311272d33e6273801d005e06acb10863099ef20045154cf190da2942472c4e71db239ac392871311c928be1269544905f3b444178a2e94a701148a54a2f89ce13ac2fb86cf0b4d17562ea8a508d330934a9b45d590da28dc2738a410baa27e44f782030956219c5298e9913fe4e4c51d8e6b256e062c12693db13be23049598ce48bab092c3418ef50bde347c36786990ba227e451d8a3113fe159421785d519e228ba417c0ed0f711a663508699289249844174a3590ce28d267ac801147532ce4338cb28943004c2508f3899e3277c7648a4099db08f40e1935e905f070c4174b158cf22c52675ce6b1dfa3b62674c875039e1af2673c3ad024d129e10186bf2616035425395a697b3456c5ec915299cb0814afe49518482254248ec0131d362472663ccc72336464418d904e980304046004ce1a5da4f6a30cc5d30bab1b1c30384ef0cd643044a989670afa212c30c44558baa115266ec1fd26624ed266dc67f0c593356735843b1db1334e06a903499a30b8cbc04ccd9aee35e2352c6ab0d4a1992663ccc7065a0c848f54cc7a0da0c5c8314cc590022c4a661cadf18ae04046f74cc1894e5b0a3e8c4bd00251f3e3e786ff0fa132fe35f8e78997b12e43de4cb390da2932568c0db01aa2b4263ac16701ed31ce3a5872a98c326f449c88fa887b015c21e828298431cc429a8186981f0b7cbae4c0b868e287258cc7911ec1160e36b85651292160a57ec1331f2925866058b9c92ab255457e808918c12556043808b1631252e7e4884b1f9522060c9819119f914ee36b85d30a2a181c36084ef110225cc32389551296258429d4c0b90ce2e7a5e6cfd1056e460246bc2410dc604549e5955f1e0a0f5c46b86ad041219443318bcd0e2e1db418883b291af090408a93cb2abe0f5c1d783b504124c922c1c9530b05215e0289359035914ee29d807d121518fe36481fd0db215942eb9305293a235c31f88cf10ae22aa604c67726d92e164b989672d5119c608085db0a2a06e4a0d8670885f1b1c2b285d7085e) (ReplayFast.packedGroup 6 0xb4c7858ee50eba5d4c72a819f2876012471f80d7033a002c0bd93f11e1e111c1ff842106c9067e04082d305ca024c1308d771d4905ae2b8860d033e2b52049c08122160c5430682e72bea3c64023874102d606b473f809303d23c9c30b8ad5083209bc470930f11664c9c0c385710a4a067e058841503a6067c06b90ef1c7d07a621a9120835b020402581ac812705ac04082e701263c6c2a991150161024e0b5809301021834afa8f192216098430881e91e160d942f98e5502762b5430b90908be70204024816b05ce104e88a960283d31744885831501021834afa8f19008e1d04788841304de238498792e102d61aa434d81e90be638fc2d382130aee2f3a2f9c6a90d3601241ad80bf0b4a03ca0f4c5d11e320c5435486530d3639542e485f31c7e0d6c79085a50aea13c429281e88be704d405b975e82d702042f9860d2bea3c647528261221602043bf8e7f1c7e04bc023831502da05ac0aa8f1b06d20d9472a8577202e02dc79380df25be4c9a3bfc60d0c2607b4b6845f3a0da0202049c0810e86024c8368081221609841b483c382d63a92049c7451e4e1d0c79080810c1a57d478c8741008e0b9c88583150126154c058841503da39fc5de861711c24c3c4d684f51c7e15c487740938e8a3c9c3a18f210e2a020430695f51e320b9c885831504c2024c72a906306d23a8c7528e7f03e22efc29280b08127020430695f51e321d0c3a28f211e36024c79382e722160c5409a8e3f1d4a07c482980b11cfe14945df40939e4e3c84040860d15aa185c73f8dd910a23c42040c08122563c2a040ce1501023c6c0a18039057a44d446d890122160c541e640819c2a00e415e913511b624041dc910b04c2024c2f98f1d0f0a1d840408e55026e0f0c772825b22a6441c1b443c3a2160c541be83c28103024c3c28525010217043bf86008127385401c82bd226a238444583b9221609848548e55012638fc1b4813d0122018c77294a30f09024e70a82bd007244d4470888b215239540408153012652143c2ce1522ee3c8a049d10b062a4532040ce150072098489b8f0b057a44d447088e3111625fc8a280811e3a1cd42f990a901263954174878519ce58ac7914785a2160c541308e3f06d2528ca938f228be7442c13090bd22760da2049ce15226e020478e87351e16451401c82bd226a238c4bf88e1111642a472a80930be638fc09e8a810eff056c75245f38efa1d743ad8ee519ce3c8a049d1371e16385415e8039226a238444590a91caa02048a286530c9217e42f9855d1d9200e478582bd226a238444592e122160c54130860d1c7e0da409e94290122025456a8e7f0012064c06e40819e16442c130869b0c920204049957d06c9024e01c82bd226a236497280931e46451c77282d50ece238444590a91caa01cc12d91450c1e184c05f803100a2326473f4093857a00e489a88e1111642a472a9145261e442c18a87610b821e1477280630122024c097813d03a638fc8298e7f19321dfc0f4914d8ae216545168f188eff1844306877f0a8e3c640c3909190223c9a64cc039057a44d4470930f1932151c78c818712663c9a64cc2bd19311e1616a8a2881033c2c3c2806100c6020472a8ee5229a0b545148f228f0b1494785914500720af489a88e31106238444588d925ca442c18a8785025e04f409b80891c7e39548488f190e82460c79091771e461d842e08ce71dca07a42b886f70f620a543c683710fc145de01c82bd226a236c480910b062a45da8c1c039057a44d446d890122160c542cd85fd0b823c8c8bbd2e91e291e167858039057a44d4470888b0c1a023c8a68f230ec245dc3208784a2ef4514885826106d2074c306869b0c921bc40b3905315aa29a40c98e7ea2a7442c18a8ce71caa3c541c083c2a29b00e415e913511b6240446c92e522160c548a38ee505aa1d9c1e38371070a318c72a47858e861e128a3c37f2dd5451634d86490dd944ee30685250a6a3c642c996a4a26f1a6c32484df0de144d6885831524ba099c39f8735080a3c9c8908f1ca25b1d8488345598e8e156285ec60d2179337e30b857b19bd37663068613086637627cac5351f29442e885912b89be3a9280bc435202d4486308860d2579447e5d381931abd44560f88ea4a2173c2c88584db1d49442e788832b0025441e308860f0e8652aa87bc3652529435e1b28012a1831e643f050bd8a4a14d429b8f192da63c6a854c061026e0242849c3690025424630680551aaa13942928f1b02860252837c0512ef141b60af8ea4835b06b475250638092183c30980bf2da907a62fe8dc51e3506b6306861303d206b2829c60d0c26258a827c6492b813ef609c85751f79411e3af96292dee1f3281ec319210140e681c903d20ba0c9c835503d867a0ca48f45039a0e647bc1929214a05f40bc19683350636464a817d02f20a60c5c832502f863a0cbc823502d865a0cd476d5025a5d64e049a750178e965d12808c70d0e1e1f7a804c5791ef53fce012802b02453f6e33593829fab008401381229f931f7c47893449f8b09ac512923e852f0b3c14b4fbd9a9a14c496e89650bc93eee8a391452292443481885770a5e28b27dbd23120dd287e50f91829f53082ca524fa790025aa27d2c53509e5339e05f81530b8201cc67344598cc611627d1c84326fd3b0601f8ec0882f))) (q (ReplayFast.packedGroup 6 0x3e240fa8f0683d3020c02d847f05e23dbc23f81e907de098417583b901a618141b2835c8c0b10d47b9803f063602e4202961511c625fc46c92e302f609547798b191ec21c1c37f886f00c639847598f6b1c4607c41498f6705ce44b400d81ac87df0ac477941e9807e0c6c20283ef055e0afc1588efb1dde07a4783873f04de236497180bb1e523bfa1f7c37706361014b21961485e305ec041803f00b611fc18d80b9080a096c7b78f4d086a3dcc39f826f11b2236c97188bf120222f422383ef06ee02ec17b8f6b225a3d9c15f813306360bc41e345f38c22183ca564519859259621f7ce61043e3dba1acc9390f9509de35596968107016c23f80831d9d044615c8ed68107016c23f808281a309f4009405b863602e402d80d1022210c421c8e851dde3d8c1b98d0b25a60bca088cebf1d9639dc1b9843505e63b8447a890d1a15034618d80b9080a098401f811102f6034202dc05b063602e420280d1007a05ec08882771d9623d421a890d1a163b8213bc2f329d60dc472681bf03623b7a0dfc76d2dda318a088c35918820be2068c31b017210147428e77086a00fc74b873f04de236497185f303623a5202dc05b08623a1202dc31b0172016c43d88f705e60dd4041c4311e99016e0bd803d07c20c6c05c82eb04aa034c20283ef132e1c24382882305f223d443b805f01a20b1c07e80d305d6111c02f8277037e096c18d86ad0d56183c30986551cce0a9442e849d00b6044408e80830a2e01a2041c13d010629fa28bc46f2c05020e09e82c314ea38f47b340698862387a02dc05f051a1814306864900b609ec026851918b6333c66b8cc90db2020c335851700d2191a068c25b0d5a1aa4307861301a200c413d801284ef096c35686a90c1e184c3b6821f0556034413b45f3a5c622fc17c82f329d61c141b983eb07de111c0bd8e4b043e39ea21fceef1e0e10fc75f459d81a61a6c27686a90b5a18347178cdf1c0d0d7618d801286a3074c0d641b186f258b20c3c12f026602b40358e4a81030204761818703620d442188cd086a3020476181b1009a061c8958f0b0d52184430686130d363c741a88f1906ba38fc6078f271bb210c416f8e7f2c7e185c79085ad0af632746a582b908223b94787845307fd0f0e02682df2ecd0d760408ec3030e10c41ae435f8ae24c9a1aec0811d8606c40c382df24c50d460408ec3030e1d541a8835d0b390d4630680811d864b9c0d8854928ca061c354869b0b560d7c218931c8363061c8958f0b01023b0c35486110c1a1a6c70a84310362074c1e18f1d06a20b0c2f9835f1c7e3c8409e877f1e32519497385ab0bea33cc56e8ab115aa201c793477f8af622321e1c0811d86061c2188e1522563c2c354860d0d361d240f482e107863c9c931936b10fe599c00a8e3f06be3c642d68e7f1e4215ec30b8c9d1a960adc2088ee51e1e114c0fa41b181023b0c0c384311c2a44ac78586a90c1a1a6c0d8874903d20b841e18f2724c64dac43f9667006638fc18a835f1e3216b473f813d1e4215ec30b8b45264e352c4a381911132038a0d8c0811d86061c2188e1522563c2c78e82c30be638fc09e8351062a0d7c790872f03623c6429a97410af64c3c4d4899f0dee1df20d8c0811d861aa430686130d365194973805b0b5606c42fa8e7f14be2ac40ca8ad486a33c742f980811d86061c2188e150ca6192498e8f190aba14d41a890172cc23c9c3bf8e7e86a33c6471f912b1e161aa434d8f210b5a0cd41a8477f9c2a0204761818708624c7478c853522563c2c161860d0c2e190464b45f3a2563c2c70a82c301023b0c0c3843100a60d7485e926320de0a2c50e931d058e39fc3968f271e323b94610875d28ba1df2287c4b300250fc61f88996830f061c78880811d8610e44268f26882b20045ed44098c1a19020d6c1552c05061e35586ad09323c44308861308023c3c78a84790812061c70a80811d86014c8958f0b0c1a0f0c78e81ad058642f43208c8a8813184c0408ec30c1a5bf471f8f110c22184c2008f0f1e2a11e473f821308122e821e1c2e12efd06b630686530c9215742af859528c9061e0408ec3107a3c8478880811d86303c4288f2682d7183430996fc810302040d68e7e81033a9426f8080812721646614081810207c41e18e5502d63c9c02180931e3a442c1308f0b030e0afc024815f226a236497284131dca0b4c71644138eba5d4a1e1c16b1e4e010c0498f1d0102442c13083c31d4a07c426f8f0b057e44d4471897f030e0124831943b04b614940cf8ee48787055c0a6818786ca405c1b4416b810205ac0c381551d49061e0b5910b062a010c0498f1d0e6a106413788e1261e02041e184131e32061c2978f1b02da3a92209c08122161ab4354860f0c26013c2878ee504b601bc95593fa878705ac1e1808082d7442c18a804301263c7439a841904de2364972808102d63c6420a8ee50a1e0b94209450f81263c743ae82b50102013c471897f11b24b9488582610c1a3c2cba98e550be6143c292819e8be71c543a6906306d1104e0498f1d0eba0ad42098e5500ca0a541c98f14882702040278412882b020402782d300de4454054419f8e6a0ad40cec75d0ef905ae88583150086024c78e8735083209bc470930f11be22c446c92e501020984308860d0c26185c993818715aa14940b582af05ca) (q (ReplayFast.packedGroup 6 0xee472380d313de12ec1b7912d00b60c5423b81bf01c2044420284b512564b2cb0a8ece82230ac408840e1880a038475f82671d26237a070c2af14520d7206ec05f0016020406e849f0662084c16482f9055e03847268e51057a1db41d496591c05038602f805b001602041dc80d3080a02dc0998a9111264b2c070836f05463afc7608efe81c30abc12e912d01c217cc3b6835d9d7e0afc77d40e1880a11140708ebf08a63c9217cc2c90662017c02d800b0102101417c8a9111262254965892d2c2a3afc175847709690be62028e4d1ca2099c17588df08ee3a4a164c05f00b60cc4005808104ba0b24158840504ce236c48082f101a6127c1dc86110c1a0be41b7864116f62e0440094ff1ce10be6198801285930cc41dc80d31c9a2a44449931f05923b5c15c84128593127c8968a3a81bb017c02d800b0102183406e83150592094c17c8e4d1d96108476380b7026601941a7817b1db60d7415b82b91c1a3b5cafa8ed309c615ec97e435d86fa04cc05b930900ca094c972886f0e065d4a17cc315080a0ac413388db12020bc472e834f086a39a44258e7085e30df498b42c981ba0c5402f805b001602041dc80d305920d3c25d87a5086a0bac75f8f071ca23bfc05b8133177a238446d92e11116240406f8a230ae215ec77c8ef705e2005c02783131c220dc415e931685e318349c5850b1df614942a482bf21523842175c76d07521f9400f962305510b2618a87a504ba1014308860f1d963bbc1b7876d075244b439585f31ea603843a684451ec623847a88453261e308415382d31c3d037602f800b010203741518a171d7d0a8e3b683a9298e16bc00f96be81bb017c02d800b0102097406986a90c1a1a6c06e82b1056e0ae47658ed71c1a10d489695f51dc240b41518eda81bb1e9412e80dd0592285c76542c981a61aa4308860f0c1a1a6c21a8a171dc23b5c3b0912d0e5640b476d8747054716b466f8ed281bb1014306875d0546108421a80dd1c9a190466c40dd81ba1d74ba988e711b63ba47638ee102f60b2476742a39d96397419682671baa5d4a12ac8511f09017e21884390846002c040825d0f4a0a8c20286ad0d56195432b849713de0bc422f82eb066209547798e7b1dd6394401e821308f2017c548425586621aac356849706ba0be412a435d9cc23d9c0f482b92d42104a17cc21305f2396c23c844917590be61bd8213007a0cc4548889525c224b448284b5262e11e415c8f4485d73cec7b18e851ea63d3472e82eb1ddd0bc63d2825d0c22183c3b683a90e5609f4ad142eb82f60b2622482b90826223c45e42a38c22183c3b087490e55095672581b11d1907a67a68e871c9239820d8c1331ef9066e748857b1d15063619683311d950386b64826f0e7e3e2202dc03f007a39da005c00b0842016a06ec7350e623b82041c5772011016e005831b01a6004c17583b908460d92005c00b080a3a0c02d80831e7626dc79e4083807a0c6c05c80d308623b1c04188e111c64b844bf818d1522038406e8e5b0ae204bc0a0813d1e86386c2e081b10bfa528c29285531dd6067c7a2418d863600f405c808311c24b8430686530c9206340cd8f430282037c2b885791e8e5c0cb52801b009e44b42af419b831a0c6c21880d3033606c43a695f883630bac1dc909283370c6c17583b901a6164c849418d863610c4763803d080a3d043a0826f11b22384987888b031a10d47a5418d89c63aa401e860d0c2e4c9c06b857715aa3d0c0b6815b1c36396c15e819b031a2fb202dc1e9086207a402d800b063602e412a8f491d063cec77581b1007a084c47a88f9263e4b848a3975f1522386c754812f1cb601ac1e14255884607a602d800b06360bac1dc80d3080a07a421090d683d30c6c05c8f491dd63b1c0d882b11c01016e0f4805b00160c6c05c8405007a0954211842708423d7c7658f6303621cfc72b4299885a10a47b14255863602e47a48f3b036223d49658083880a10c421a8ec701063d2a0f4c00b063602e42028e831d2a06c4211842711ea39dc74b92cb0545020e39f826e80b7002c18d80b903d21d9c02d8e831d2a3a341bc81b125c623fc1e282bf084639da02dc405136e020c23b805a8107084c01e849f063602e417584050d5a1aac25a808313b224ac494892f09360fcc1b8837906ee4b2c97192e11cda0be4baf8e590df204f41378e3305923b7a0f4c6ad093e002c17584050d5607a412a847709360fcc4ec837106f20ddc15680731cd9095620289b700b7016c79e41e9893e07a417586ad0d5612620f4c00b1d06016e308861308a6100a005c05b08fa1ab424f86ab05d60f8424d808304aa392c099831b0172002c73d81e909120bca12ac05b08fa1ab424f86ab05d60f8424d8083063602e40058e7b03d20bcc73992e311fe01cc18d82eb0772034c30683c9025e04f470383c303e243da0dfc3ad037d07a61b8837906ee3a540df8e4a8107127c18d80b905d60ee4069840504262e241b2827116ee27641df975f00bf243c25a400b80b611f4202837313b2101418d805b08fa02e41b982f311ea243498f800b08923a1a005c3e907d6002c380829880b7016c23f8e87010600fc18d80b904aa10140bd81e9036223d447c92cb121a099c13782af057e0ac437d86fd0e7e0fb443e844700be0d7421a82f086bb3bbc7338f5285e3) (ReplayFast.packedGroup 6 0xb2c3b38c631c9503465bc8271171901a67ac8e1f1d0a3d7c7a88335027a00d439c857b009e269c4d492dd11124b844d680df01c600240c9808e807b002c76e80808023002c0408069007a034401e806900220ac4005808101ba3b2c070c34f0025037601e801102220ac43a186110c1a20444268ee0807b01a400882b70562017c1dc80d30d52183434d803d1cee044476f8e0d1db657d42d68ed30e7215ec02789a725ba4c9c770843506de5d3c765403d81ba127c034801105720adc02f800b0102108c21c825506ba034c34d86a905d616b40268c11007a21347c7403d84a600f474a8e8b1d063a5c3af878f09c61ce402787eb258500f612e860f0c2600f410988511f263e041bf87390af6013c5cc89a905fe4b840188a9100d639c206ec0110572094c02f80d308623a147ac8f5f1ea6108c21c878f0ebe0bac79d8f631ea21fac39b861709c625ec98789ac80d30cc419a8069205a10c47ac406986620c5400882b7055e002c04080690222020e3a187ac80d3570c03440118022020c06e833108623bba06ec0830022034c354860d0d360374070946525ce0bac2d58efb0a920b0c70840e18022037477f808304c239ec01e805f1e060abc06984050d521a6c77b85ad0e7215ec02789a713524b7445792e1264e10fc7838213085a2a440718b8d1dd6394409e827b033238441a88ea081bb020c005808101a30d2c0094083802239ec01e805f1e060abc0058081080a183475f832d057e0af477d8e112bea3bdc3a0826f11c6220c0278eff0f3e020c2b892d08107101475f8e7b007a1d0413788e1261e183427893270a4a0414783404f8f1e15ec3d84011855e017c0058081080a1834070803d01a2013c0bd8a850ece03748168011057a063440f95f5088e06fc4c2808311c239b47bf92e1016e04cc2bd80de837f10147bd8421086a1d047a38d151f1d020e30695f5080a1cec4c2878f11c6220c3d8857b01063ddc232855327ca3ad20c6ce2f086a212c71a40118ece037481682af150a3b7c7268133070a004448283c881bb0974308860f01b9004609980b7007a0974308860f25c24c3c0c68ed300224c9c06f8ee1205a1d2c3cf872a802315c42bd8edb0f3e0d3c008418d913e4b841c28133016e0974308860f0c1a57d43a38e0d0e5601843cf8107205a16d406f8ed50ae214220bdc0d1009e05ec15f84db1d6d05ee26d8e9c809f0344070805f00160204202818d02f61c343b382f9042606fc01e82af0d56195412b922f2caa0dc442e804f1c9a04cc5d18a90809f195c157922f0d5a595411d86110c260afc7328f6715220bc44498e092596013c13787411ef10be676582bf1ea5095e22382f908a63b1c12b8ece85f3111c15f84531e8a3d9c12bc47907e106fe0df82bf057a38aa0dfce0d05863b5a0bdc2af1c0a03440c686ad01a60384157805f001602041dc86ab0caa195c1d3885d04761184155806f04ae05ec1788213037e3b2a0bdc6110c260bf40bd954085e32e1c5cb84d116cd095e76782bd1c4506fe15e8e1e82f70974308860f060231cc1b740d181c20abc005808104ba034c354860d0d3606fc15180d102f6146417c82ff10924b3c3a985ad08623d647b18f51066a337a0bdc0d1001602040df82a3055e10e40bd8e1f1c5e38d41a38335259e1674712417b81a210e40058081037e0a8c07082af058610c401e80d31eb23d8c7a98423150a0bac79d8e5d1ea2095c0bd80b700c2138c30b886f127a26b2068c00b010206fc07082af05e210e419882a304ba034442482f906bb38bc4288e3485f3183c309804d2c490bc615182af058610e41098331007a034c4268f8908462a141758f4b1ce23e0412b817b016e018454884e325b10bae354860d0d36519497385470b550a8e12e86110c1e1e7c3a7872a837f0384157800b010218343b381bf058610e42188f891ea60cc4109825506964b3c5c786171ef109567a982551f1106fe07082af001602040df80690662084c21c8e3505460d2c4288e2e854718349678b8f0c2e38920dfc2af00160204386804d050e183c309825d00de00c418182ff08c221e2070c2af0016020420280e1037e1c343b38e8d0586381c21c8431009a3a5c742828706960a8a0dfc40500160204070805f055e0974308860f037e381c1618e8d087210c43a48e971d0a1cac3cf82a390a23a420dfc25d01a61ab435586a90c1e184c32a86570d36013428c806f00620e9c18382ff1092217411d8e87259e1d3c748819b0b5a0cd46658c050996338a070c2af04ba1844307860d00b639dc19682bf057a3a347038a850ece57d47258e8b016e04cc3a0826f11c24b8406f819b01bb1e7c9db405f8016020402f80dd1cee038415782b1057a39ec703876d07525962070c00b0102017c02d80dd1cee0cb40708e4b01a61014355865504ce236c48082f11cf61db41d482a305d612ec7cf8fc881c3017c06e8e77065a016c20281bf1cf60ac413388db12020b2474340dd80be016c005808104ba0ee4069840501ba391c4f7831509760dbc89681bf01c23bbc765811104ce236c480825d0772391c06989ef09760dbc8968eef02220c547a682c986f60f12070c00b0102097402f80dd1c8e27bc25d83b901a60dbc0df912d08ee0c541d5805b0c1a084c070811105920dec3208b748593017c005808104ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca40549095070e45847e082b5026229f2017c4b509be00bc14882a30956456c21f8c230a32131cbbe8d00805f137c2ce8291054612ac01783f7087f458c425916687ef0fac41f884110864f641b6831313420d1c48f402f89be16741ed83150a1612d4420884307ee0d5414882a3095620fc421802f0ab21fec1f58291054612ac10186cb107e1a7c23a881510264d243a2867d0162126c93b84531faa3ab4757913122223f048b09125212a1e54160875d167900be1f58291054612ac34f85f305220a8c255883f108615641f5847505220a8c255869f2186101c30f819124ee009c00c802f01e610fc319862b0a02165472096af22bd10fe21f8af28be7511495b80b1035e187c52e85aba00a212c80044d18b7e13422cec4df096a0fac14882a30026167457b884310820c342558b1d05da131c8fa459d908621041868291054612ac41f869f0b3a456c24d804522c6131cb2e87b9218656ec440459d85220a8c41f88431846064425590c30ab3597424d4519a56e2052285c4df08ce210c42083d9061a0a4415184ab107e0ff424d45098ab21e2225ac6b309b212d426f9260896b137c25a44d1964632ec6af44b5908620fc1fe8291054612ac42086b3046e58e424dcc8f22a1066e260819a892b51dc00a9566831b06347fb8b3110da2cb2240c80b197511fe23f84072afa10fc4f08b2b13f910fe218843e88ff278c50989fb198a282a23ed10321d211fc87c4479826e3df2232c015286d10fe21a952b098e2c7c4368b1a886b2b8c5ab4431837220c47ba8f36885303fc58a4421a73a200c36581910cf2270c9e993a5118a19144888981106a107c20e82c107c2117c23382a917ea2fcc03c92a68813064429c43f18406271c11343eb85460fac1f8869f0bde1acc78b846907d90fc61f586b31e2e0a8c1f883f390da31521f8cff708d21c721f7c20310da35a41a78df487db37e438e8ae5189d0fae34f85ef2f050fa64648f7086bb3fdc38e405f80be3f721a8c2c122210d3e3348e28868f005ca0f42a390860a8c6d9830190da36e2151c84305460a4434f8e990bde30dc59b8c2b1b710a8e4218d3c8523210c15182911782210c17fc86d17890bae7fb8b7085232e9c17582a31fee0a445dc886d17690a46234829085e321b45ef42eb8d660a4478b82a316da21b45b8429185220a8c165cae710da2baa151c2910d3e17bc5744291974e147c1488e9917bd0a4614882998a3e2f7a148c29117ca2dbc0dc955c85232f945b7869f107e061c0c58679276a22d495981b910860a44111820517850a4634f883f030e062c33c93b5116a4acc0ff884301fa2f0ca458a6919ca2f5445c87db1735095641582552bc909be41586b31376073c12a823b022649da133c6b30d3e08d40e486512ae9095e3a38745269d037626180dd092909560e7845f0476119c514422b8cf61abc355869f24f616b49ea81ab004205fca4741e98e1a1aac34f9575269e00840bf84fd291d06fe34f940319f2216c41f881326ba55d43b5817f0d4906d65f0819116b5066e9ed81b50901017e02f91d683334e340fc418d95f221b457a41878cf64d220bdc69f0de104461b29511002504163a7929e81c70d9c79c801281c35b843de40dd8f0e249a034cfed0576484a02fc2c12301016e2f48569285e4fa2027c73b17621ec201ec3a72ef5004663684d117d5002e01e804f0772034c06e8a3b01ba1014008803d00b6013c034826711b6240402f800b1d2a4ba4743400b880a004401e805b009e01a413388db1202237c496805f001611dc96b8f5f25d23d32005c40500160204008804f007a016c034826711b6240414892af2c9200f402d84050022013c034826711c24b8446d890100be39b497481e881bb013c3e840d18a92503a041c385078d01a61dc803d009e01a43e880d3147501a601e805f1cee013c008800b01020384765821308123b7c355865510ba2e0c42c8ece809f00f40058081062a40b4041800b010200f4816805f065a39dc18a80110812013c7698edf0f3e097435586110c1e183432a885d1d9e01a4395874b1dc2185c42c8cac80d31e7c38687b8809f1e7c76f825d0d5a1aac35486110c1e194c32a86570e9a1cac3b98e790b9e39341c2804f05422174767823b00d216d476a85930f7d01a66408ca709a22fc2027ce791c9a18344c68c652e0616d42c98ed4807b10c401e80110016020435686ab0c1a192402780d1062a0cc403492cf1d0a3d4c3a782a31ea20a1c00b804d0d16387c1158535092e325c30b829881a3013c21880110016020462d834b01a23d64748821316fd0346008804f086210e4068884f1ec503463068fac809f10c4138804f002601a619883351eb1013e01e805f00160204329865505460b1c3b9403d8862034c01e82eb0022017c0348331009e066c1098b7f04e22e4a027c05f002200f4034833101a61a6c35482eb0b5a0344027821301ba381a034c0d30d361aa417585ad1eb23d44034857b05c63282027cc11062a0b8c02680d30d3600f435482eb0b5a004402f80d104263a547488e8b1ce61ce40278041134e26a496e92e109e214940c38a8301be055405b8e4a81bb0cc4069869b007a1aa417585ad0022017c06882131d2a3a4406e8e8b0e72013a06ec035027a268c4d4888325ca4b84483914701be0f1c73d80b706e2) (ReplayFast.packedGroup 6 0x210c1b484bf12390016255834704aa03ec22f81cb0066012c02885b3000909561e784d909be5d8c24d40058d5e1a7c2d68347134a001425f976312d100162fd831506de136c0bb81251b8a42647dd9117000a40ec09893f682ff06bc3958813054255d40bf845e831303ec0cd802f107e21040c48380845f55d40d74189907e55fc3d5882b02360fac14882a30956080c36586e108ce06240c581af03d2199c33e8219039f061c0df83eb05220a8c25582030d9620dc46288cb26c6275c42983f710062d7c9e9808d276a30fa0c4c7ab030e06fc1f58291054612ac36588370d3e56ec0c488cb13ae214c4058803239210c45aa4189830e06fc1f582a3052212ac1018fcd138610d208dc02f0d66046c4318663046a0a4415183eb037e061caaf819b01f60fc426d86b310c620fcaf2864f0956080c365869f2b664d2445d818b043223144888189245a1fec13341898d9612ac1018219118a244411782671096491a08dc6b3005e557c07d8187037e066c1f58291054612ac10186cb107e1a7c97c811b031255fc0e795bb0c3e190456a8b5508120fbc65441cf907e0624abf802f039e0e941d6819b01f64be442d86b32abe0fac42186e12cba06bc0f482550cfa11d45878104845f12ac10186cb07c10626017883f033603ec97c86b32abe061c0df83eb05220a8c25582030d96062411783e1843223144888267100637e46f685dd15b9099e20e8feb07c2095438e422f8ba206440cb8b550456281a0c4c291054612ac1f581870d6600bcaaf883f033603ec97c81cf074a046c270822f0802210c4f781bf0d5e1a7c13385ff09f216b406994dd118a2444aaf80e301f609843a98053245a519c0d781890c3e0f845aa81910835099e41f82668803210c4f7885b107e180497d86a50d0e08ac6e28267a48e48448fc831d1096004c92593d906cd08ae357869f2bed046e42181cf13de00bc1d2811b107e066c07d92f9097e08ac26d826687ef214c2a188031961099e0cd83eb107e1acc34f823504ce36746b793d90e964d24028836884570fac35984db24c256ca0e7c02f0d66557c11b926f0476073c26d8651108620fc200819b005e03ec97c8187037e0fac14882a309561abc34f95b32692095c45d9575035618a402580510b6616b43008dc5244a0f8c38e41879d3206fc01783eb05220a8c25582030d961a7c115844f0fb652d445c95e5139a03f40c3818b0432230446292b326c6108440183f688431084a76822314f2302461f442195f23fdc5984187907e1a7c0c3842087ef12ac10186cb043223144888feb0e3908ae14882a309561b2c1fb818b04060fac0d792b7043200bc0cd80fb07e207fc996847d0ff618a441f93d9118a244434f867b1176095c421965d037e3fac115871d1056579414f84671e9e16cc22f84df2afa0ea41b384a084570a8c0df82910d960fdc0c584ab04060fac0d78219118a2444017819b01f60fc40ff932d08fa1fec7f586290d3e19ec45d870d0dc217f4115882b0e3911f676c96b309fa17f21fbc3f71d3206fc1f58291107e1a7c0c38b55189630ac6fa43f7837e0fac14882a30956080c1fb4421905656ca1fbc80b273a32ec5af426f832614e20dfc29105460fac0df826e87e320fc4208381a5f22c82137c4ab040613420dfc02f05460a4441f869f2a9606fc13786791ac63a640c38c2303165b8a137c4ab0d9620fc421869f1aca3a640c381ff184a062c5598fe527b656bc4608d39256620ac67294b51ab106fe1f58b22833728441f5970705220a8c0df819b05220a8c1f59707037e09bc15183eb2e0e0a440df95b304ba1c5412f883f0d3e0644409818708fa200c52241bf84b2097c41f86b30d3e20acb7882550ca206dc9a48815080e55f40df89fd13d20dd66158a44837f2cac4f6402f87d60a4415184ab107e1acc34f802f04be0964b8381bf10565bc412a8651036e4d2440a847e84df27944f48e991fee27820cdc59d13d900be017819b05220fbc151402f87d6066c0d783f705460a4401786cb04de26fc61584c7274623144b58f011a4d09be40a8b1d16aa131ca95402f87d600bc5ac8e9915ed00be1f5819b035e0fdc01782911082210c0c8826f1d3246a440a910321ea305c1c08375211e58e4874426f85220fdc0c881bf03360a8c25582030d961acc2408c4904aa0f849d188c5122215646f941bf87d656cc0cdc26f033606fc1f58af6837f06fc0cd83eb05220a8c25586cb107e1a7c58e8b5903fe061c52f818b07e106fe285819b84de0fdc1518291033621b462a8a971a5d066e0cd826f07ee0a8c14881bf137e30ac2638d2e837f20ac1f58291054612ac101883f0d3e313c33d95e518aa061c0df86790e1a4e940db842083370a441fb819104de0a8c38e83e30c12066c60b426f87ee0a4415184ab040620dc74c851904de1674694871d07c606ec2609387104237e22ced00f0e3909be0c88e9909561b2c359882b04aa26ec0e795e507c209bc9d194f5118a24442ac8df9197e5cb456e45599006107228cce9907d62d64285c3eb096b21b45af43f7af0a0fac14882a30956080c41f869f19fe308c26386cb1ad25df42688b23030e062c7f2402f89b212d4285859d07b600bc1ab834506b6137c1f58291054612ac41f884322b6444424d9131206a0ff493b84532bca008400c8fd5224a)) (q (ReplayFast.packedGroup 6 0x187e30f90d28dfb0df48e146fba4c60a0c02681708c13064430446f9832e4ebc949970e8dbf008400a81b2821f065c362810f275d047608e8d348db3034c27f4691808a1a94348914a8d4b011489c4691862e446a27fc69109fe446c196903e8d234434b7d9030854340bc1504687a3e2419c19a92048cd30c748464647976e4d3a322c4cb12851886024848a85430a84310833b231d1886824832320b9187e184831d21b51846013801901e11156b67928d08a9183e00b91e68c0b030c13245f38636434222fc753295d0fee026828286430ff41fd871f004e0c4218fc32321e50c2687390e3065e434217ac4db256d0bce386941c819b12e400940a1819a0282086c783137217ca066c4b909c20f6408640a1802603348b780a11dba0284066916f062a44cc0c19037064a456ca1a927d096e56aa0c1c7a908da20f2050d113014244cc18b831f0305028688980cd22de02840ef9037065a0cdc0c1d14309b2456a066c315014201140669113067640dcaef927c819b02840669143008a0c5426c915b067a40dc02980c3061e1c3ca57815188da0a1a066c045062a0cbc19a8333222640dc8ad80c3096e0c3c38794ae814305448a180a105e603348b7832f066a01141999113206e456c0298c0b109645ca066c0a105e60c540a891430f7a03348898edd22660c6418d915b206e12dc41e40cd9d66210c370832b062e0cb48ad9133206e123431240a182a2450c2fd8371108611dc1578605224e096c17a916d0f121e0c1db8ee70a4a1d243a3874522de444c066916922e60cbc18482bd177e44cc7e190c5060e207c2aa806f0142060c01842f5855e17ec0a891430c0a449c1618fc300de23a415542f382a2450c1b8847705ea44cc17992fe85eb0bf400942f386e24b9497182f32e7a0bd400490970dfe1e4c14a9171075a449a066d11302a2450c2fd837108ee03348998317061245b415f873518b612e41b2915b06ce4d1ca7e893104d245a48b984050b425812184c3170f121e0c1db87470a4a1cb48b791691322011c47a92cb25ba3cfc2788fc30aea598c8b540cd82a2450c2fd82fd061203348b683b7141e45ba066ceb310861b8415f8cd918b640dc195832f22b645bc51b80cd0c4905461e9810da86a49f408683cf0faa0e7c1d180132266449c022916f0f7a5654768911322da0c8415a903707c2168cb28410da86a20a432f88e924fa210c6d5810d2266117c00983df008a45bc3cc90c102a256548894151863e0c848ad9037197a166c0a885910b91117e47488430972456c2498499109a08349889172821b50d432f927d224e1e94950860f021a12e41a2845f22b504361ef8f1327de04343c485f102de16cc1f0460f86823b741ef916f1396212c3a991728c0b0ac415c911322da1d243c145fb8fb217ce41488648b6744a415a82bb1f7115ae60396568ab301ac094812704123c5c4e0454ba02226e43f190111fe114e695b81b28a5b1c6499c44a189264ff424c449b8d6208344ce85ac88f7015cb2e84358e220a2216ecbd9191e126c23d912e830f11fc95b84a1086a13641e783db07b20b74ad9818707ee32da28ccc7d17f630ac58642dd88d2347c2f78d7b0d3e00447cf88611052209c28582dd17f2321c2668c6a8a1755cc9cb92a107fe497c2f68021003202b4a3644f991d211d2268cbf5099a320a250c3d907c210d495b88150b7e45ca0c3c187276112069e78b0888ff0f641f0445f909e45ba008c9750022317221ac3d907c20f642378b0908c21c740dd8cb5256e32ac9b88b7e88631c3438b8b208843101423781d90161107e67e949087ef219c65a43e18a8632ba16ec3f705ba0f821fbc3f718f110064338c7c87ef0fdc5f78b7703fa30ac2588b0304964adc9ce8c8c87ef1c744018ae507c62d944b7820317e64adc1258aed07df19e4b9743e187c231da16ec86d05b90f86641959d17e90e06368856a85bb2fe463d8c931fee321a151c84309390a86817919f23de0c84839429f861e033c186820f0d690a4650d8a1884cf44248898449221d09861868d8b061d0956065823a843b0eac03585c102b2073a0f4c739008213c20e7c0c9024d06fe39a82c124b906d637086df0fc5066e0a89566831b1b449cf41898e920b743c1417f81f61f84a9487dc82370c7409b8377017653841e3404b8956397a017c80f26a90016148802f037e061c0028691009621b40bf83eb009621b40c38b58809700bc00287db037e0fac14882a300962d7caf2859c809700bc002869107d6061c3ed81bf05220a8c5ad81b518a21824af28d8c800b061c0df83eb05460a4408d8005031a16741f640058d3e20fc1f5818708ce0014025811b037e0a440e58c5510622d7a0bfcc2b189d012e33393491e6e14b4334866f16b500161f581af108620fcb2e818b031220ac08d80fb033600bc14882a3000a1944333867d0c42188c22f878905424d743ab826100964f6c42581ce809706fc14882a30956080c3658913083d00161f581af108620fcb2e882b01f6066c01788410d3e1b840bf81e927b2210c151829109560fac0178187023620fcb2e83470d3e06bc420819b01f620ac0bf825704aa1b840f487510e5a0a7c0c58189037e080c36580050096034c10e88c526c6072c62a8b5f1b0237e20e5c86d189e30ac5ac404b8312012c2a595e48097) (q (ReplayFast.packedGroup 6 0x110431543978cf25b8a093c5b5072e411a089c3470226393c093498588724c1a4c0d31d19d5040e6908c190206311a0d1c115127a068a0d4c1a90a050da644a8172847b4f54a2783688333070c11e900d03310fc627484eb115d0f561f8937e846f04541ea82370d42068a4bdd13f229e103c8864977834a140a4bac27900620c0c151496f8926524c24c4113822649ba4b4c60d11764c524a3c5c901f513f627e8630927b096c12e83ae926334cc67d828f18e124be98987b8921f1b14487456389da158a36bc6d728dd158e2b185a4925b07f41018c38925715ec8e94929867640d202dc6cf00b5206e2f4881a924f082ca74491f832e2e12487ce271f0521d600288748f671ed43d949058a2a174c7b248f9a86a49f441492a091eb1d342ad40a381460ba246fc6c526ee3ebc30d48d3861e005c14348c9a186457430b916690f7218442096388fa71d8493889b88ef3429c9ab91e88d7b218c43086630d791cc6a1a8663284516ce2d991248ddf162c2cc86b48dcf0d9cb3a836a8da70d9c39846618542424a2efd5eb01c5142e3ed80fb25f104a63e98128883b065c405841c81971b4c0654219837207f40c986c525da086227cc2b1235d076e0ed8bda899f0a3c8f041db83b62412113d54f06cd076e27c82270cc211bc43d84cf2ca2190442182271f3e49f441388291a3e076c2ef850b09c20e7cab945df91ea376c56a84cf097232f42ef41db844e347c26795450be21b9c0ed92a12ae51b9e3208789099e23d46ed84b9197a37ac6e48df5102a16fcb3e8caa8cc3092c43d45df9bd62e2a27cc905099e4e6c43d43eb88de0faa267c4cf11be21ea267c8c910f636bc41d84ab044e312c6fb84cf11661c742379412899f092c34186f10d3e4ec47cf8c4d1b12207423781bd09861de46b04227844e2f6a217c42306cd085e00a8216844f089c43d88f51bb610bc74c82451c6e2c4493481cd09f22b5406b8b551bee1c7437386610bbe349426790372b0656247e1969301123722373cddb0f7a03dc46945df8bbe1f8cab390408cc312e412292690cc219440e48b111c6e082ca998f3105fa0f3c34f84930942190437784230bfa0d941b38ec92b065e4a2efcdf7121e379a217cb55044e21ec47a8ddb09f22b542ef8c4b1b9210bc3408de70a3617b4b4f89cd0dea1a7434f86a111f2172479884b90dce4cbc7e98b052c060c0c1ec836b2d1a57e2489c5ed0de9177e47a8ddb09f22b5406b85df122602246258d2501fe0514a024913844e13e456a88f51bb6312c2178de72b0e241247cc8f51bb62b5406b82270f7a03dc47c8deb096e06bc6af8191204d13e643d822711ea24141268ddb286a13e432783db0dea004c3de816901b6234e6f5903e89f3138425b864109f1051646988a70289243e3e38d24921b128c560422790f6089c46fce991209232642a890491571a7ca9c42279b5e12ac48688f51bb622ac56a8f7111824acc46488f51bb612ac48688ab15aa3dc446092b3120a20ec364882b2bca1f0c46f8de7296a089a46fc5d71ca522ae4828b5510f623d46ed824d2a8a22cc6e488ab1bea09346258de70e3a17c4227945f0dea1a7c46788d10c9e2174461936329ba36b430580d3002601f41ed967691571b242b286d7107619dc28a890f189a237c6c488cf09863ac4455490f9076312c38e81b91042130c7588976921b07f41018c3291f323d46ed8ad501ae1ef407b92951bd612cc84046b18d5e1ac424b48f7800a4ec247ac8f5180621ea47ac8f510f6241474c88f691eb21ec1228c4b16aa21ec47c8905049a2b54a1a864f11e924169df8df491f337d443d824d15aa091493d8b551b5e2f6c6258dc911f2118438e88c924e654d247ad27b1b923c7c47a487b90f637c247ccb551856357a2afc5090abd23de93d86cf0de654dc2f48ad516aa312c6e488f58ce2379a113cc4b044e349246fcd8928be3132464c71d28be312a45fc203198122f60dd8f68916720ac7cf8461000922c62608d84915f173c07d489f8e561ed4b48489989a63f9244ac0e72785223e2ca836e897712ec17e933c911b09044ed4881a73e1f8243ec0d5042921ee4368df4890720ec2414877832214a241fc849107d216e42d887723620cf4828487786720cec83f486f8f5e37046f1485ba11646ec19b924c90a30dbc1b288bb2c7921269758442907f513c812950d2e0920de4c78d7883d700b400d81eb035520d673585952659208e1ff8406900f097c12c84068ff7408c87f832921c91fae3f587fb06560cb484247fbabc648623f5d1b723420cc482a47dda27a447418b914e8fa3106490545f3a03a17cc86947ada096417a209c37d08251e560b3911088274ccc2094787802a007c07c478580c61d74aa6477fa3fe0e1485247739fce47fc3b5d14723851cfe7ce9083228e416239bd11122620c5c8a045c789d213ac2e380fa8e63004c396cf390e5a1cc418c833323251cc68cf832723151cb679c9515067248aa38fc2e11c2d1c0638080128e132d4c5a38b5b169e4fb459f44d198ce134438443f587ea4b5238cc0c306211c266548bf516fa2a3458347078d823f6a289c1fd03724bb428947058e0a0ae415b8fa08e0b3e64161905a8e073e6c82b82bb20e11c0681c87010e060c6c81e47038e0247f419890648e030ccc19a831d20c11bfe013801901f1) (ReplayFast.packedGroup 6 0xa340419253249246d439d814300724fda041c31517d6020c12191b3236246bc39781430a6e58ac4bf89070799090e18a8243248e493429b8735037e5424b154243862a030c39d89f711c625fc58f83a700e62ec45f38243055a1c5c3b7886506252c7e8eb91d50a6e58aa3bdc3a72d810a363e48315112e01f43bd828d05d22dfa44bca4d2332485490b92130e7627dc42588e3243225fcb1585250a6a0784907477b862a1f245268b1f010642d409b916502ce29a2041c77b236642cc9268083112e06fa3bdc78f16f246c484e872f0eb60e14041890311fe21c44be877b10ce1f2a5bcc73b13ee238c46d897f1202020c8588b852c56149429a81e121592c7e18a87c9149a2c7c92791b51d922dfc9208535132a18543204b1f862a1f245268b79163e493439a875b037e238c4bf962b0526149429a925503c248fa5bcc0e323020e9c5db8b9a963f29340a983150e7627dc47188db12fe24049748b7f08e62c7c292962b24691f260718a4d01862de45c687c9182248446029214982329345bc8b8d0f92004c0318bad228e23b44458c1105df491c8d9814300720244292853105de48fa608c37f00261e3c605c56117351f260318a4d062a301c9089199242a485c01c89f70f1e1cec3af88d911c2238c425897d261e222c44192191376306c3a2920f00aa0bbc95f8525265a02442f085d70f92219c6fc4c0780c62fac9299249236a050c01c89f711c24c3c44589bb0122490429282ee97d7451c1bf88e725ca236c47f83c7028646bc4fb9246971b29345bc80e301862e349089199242a47145f58315180b03e45e780550aea483a5f5c039242227dc470930f111626ec90782ef0a4a2fbc8538061027202425c6cb8d00262fcc5c94b8d862a2fac5c68bf385aa2dfa5f8c143026e42ba5f7c2d515092fae5268b7916fe0b548ea814314d22efe0a791249763219c5f24bada4a60cbc8da4b7996f22efc5d68ba08ac31d7c1b8963b0ac246e21acc85906b1211612e88452ec52eb65d68013065e2ec25ecc01317b2494c8a3837f11de24e43e7885923712f6619791b513b31e3c4ec4bbf80c6139418a8bbf2332485c01c8fc511b24b94686839524192efe18a8bbf236a451c1bf930c977f0c5401c8fc511b2236c9728901228e0b26164923896f32dfc5bc801305aa2e4e5c9918096f32de45bf4bbd926648625bccb7905aa46025dbc38323552de618a84e500723f1446d890105aa47145bc91da97631e5407b4bad81ee2eae0b391629747059c8a04ba198ea45025ccd0a7065e42ca5cbc15301ed2e4e8e2832f23b12e3e01c8fc511c6220c5c98137241e48545c79216972742b485a90b3171f1d0460d4b8da38a46048ec91db213e27dc44b8082971709ac44b92e8971348545c3c84b24312e16859884b216d2deeaa780e296f34ba48e84b778f320d141cf9553053e210c80887b893e70d041cf83de874b05bc1d285c10ab1066e0b08049074a01ac33a89192c0627cc0cd854d1e2e15a435085a496eb0e7c3d28b6496cf1d0402382b300c614c4bb48d0c96cb0d0ca5f49098eda1e9448483a91d120ab447487de96af0ac4197873b18360dfc4d189a725ca4b2c686800114492d4e0f695d8969f01bc16b89f2968f2a64a2e962a8e67250454c419f8e6a1d740cf899913364b9446d8295000249722a2c03b0e6642a4948962a828f01b405685450aa2051a4f9c04902c627ca5a2c57514591e7601d960113751df61b9875d0efa25fc3ce49d9a28e5bdc4ec4083826e020a59fc74f06ae342259dc42309252cb63a69450965716d45ea48f58f6e4b4447a4b2181b22f3a58fca69178e0224574453b8cd614ea55fc04d03592a8e2e0947092271a044894a7f957e023453f4a7d9546023453e4b1b97261ebc5e74af395e633ba58cc7af1bc9187e85f90b9065e432218fc71119450c2630f8309062e0c7a354c89d0b52169435495a88d2f18444b145638c0e186c2b18696961f06acba4964a960f01148b14afd8d624b1a494d1631252444257ac0491bb92bce3d78dde95db064c8614ae790ce29e2571c315097d2a5e18a8a96893303c406180c109312b563d789ac95831ebc5a44a97a09a544445d92da95231ebc9ff49c7938e5012541c3bf195d2636306898c950312e459d4a758326076a4f0c84513c129761ed84b92a0d28ee3e38d56946f0bf40e74a23907220ec6de4881848a138211ed57f0479095694d88810dc6095250dc0051f3d286628981da86d315a42f5936106d1285e7f692110a62483a509d1fb246a0e1c8eb4a1181fe04046f44a0f9fda04c48534a0b8d424d32503c79300c61d7c1c589fb852a5bdc3e549ed81ee1b4483449e581f6045c11c49e384ae1e0a364c6c50d92376a487c193121d2786a72849893b702240458b02894b130c25249d98ebe3a3a2b7c6a90add275e3978c1a939b00ec7de46578e663e9222cc65708b1181615d976c88f70d34302442b885611ea0dfc039037d07a62bd81e8939705345d5442d885a56f230dc6c50c3526ee01d8d4c92ef19fc4bb44e580aa13924dbc3a502ba4e424a6c5711299242e2e9890a935b15c45c54951808635c2252c83b094915be34e856e91af254446b49a184ba490a4cec75b284d265e3658cf09323536c8d1813715f9263e366867b06de0d9c06196ba931b0314b5d4441aad6)))) (q (q (ReplayFast.packedGroup 6 0x1942b88083033e1cec60d89a3134e4b949658a25000213cc169909f027647520cfd247027642ca041ca4d002603b45bf80490ae20b4c173808323b249341bf819f22c614946bb943a81071cec60d89a3134e220c97292cb120e2894974800109e64742032c5711fa2400480184950e76306c441890709a9000e01e80e3149a000c18a8499092a057c888832f22c5000e019803d149a038c00191b3236a46bc7e8878f2906053484e8b7f024e0b4c8c040038066293400184e300ca494c92490b50106057c8b2408382762a1c5678575248257a49278f7d05a6476a032c0330006138c27a812f179e2dfc0538bc705a60b9c1368083078e240c47f931f12fa01948ec962721650196136878f00ca174c3e644f5949a041e0248b7a80cb1cec13691d5215e01949a3826b144a48ec02195e9020d138eac18a4c88e314940cf4107a48a475487e8d3706a620cc9254003806600f47fe9001200611c47d58385027616d41e3890311fe4b2c44d8a250002000c0834471807a2934238814f1f8111c601e80331ffa400480182431fba29340718bef1ffe0944ac48ffa84a314bc5a242438e761e3c128875f06fe2d5c9a38575144a09a47fd8001000e010c6868fb311ce0d4c4bc87fd200900ce01e8a4d006615c42ca824324a646d45d69003248209ac516883711b2238c292861525ca220c37b884b24ae11c485a975323b60b4c5bf4471949a058c024943b0cea11c440a4243949a00f40718243062a138c51c8fd089c70c5452680e3065e28e48004243949a00cc2ca85710a8a00cc52685950ae200f42718b7f05a6090c91f826b11b6240497492368487090c4d189a725ca4b2c1358a2523a60004279c37f1a19138e8008ffb1536090a019c03d01c6293406180332006135e024816301e500ce01e8a4d0066059c0b18fc0806700f40718a4d0186126418a80f30066012402a8fd11f8a236c48084d5a5d23fe224cc0132a36012424acfd1065e4002189c939120d09b61bf8385213d020e3ad875f23ad01868e98b8b23a100f65268083007a0184908921704da45040a7828da14e5c6c595426d8ae2466490a921724221e3c1468315149a09b41899477092a0154ab8920f0a622f1a189d2150f1e038c1d38561238909b690b9211214e04e41364061807a020c526806124922eb40a1801301da29a2030c03d01062934071806100260c4c24c91b30f1e2dfc16a918106fe302a24cc0e3149a020c01e806100260c4c2b88039065e491c0a1849901d62dfc16a91d900c6451c1bf8b6711da2e6c91f888b2e3a02445ea85250bb235549968bde893300f4526808300c2004c1979247028629a2136cb992e360772030c571062a03b45348143235e491c3c7828c807b020c2b88a4d0b2a01848cc9215242e483c39d803d242614d45a3403d80c22934041858b0b32485c2b89199242a1e3c146803d214e165490784e30e7600e41288499238a1d7cb14826d11ce101449f897909ea1fa43ff8615257a486224cc061149a2e8c0718a4d0106162c2cc80610ae2466490a92170f1e0a3418a8767007a0b242ca920f0e7600e40618611285643b424c88e1261e13d4993861524321d1442291b910c221643208b8289335bfc4398405081a486490384532bf5112e4238861173d0b2627488ae807b0c5490a878f1e563cb40718a4d0186054c01e91c50ac2211c70c86b50932082c997428d8e7658244fb4061810629342cc858b0b2a15c403082c90026112c5d684d5236246b4146909c89ab0cbc5cc924d051a48fa164ca4d0b2a15c418a84f3249e46d492081958a6a28b2030c083149a16642c585950ae20b240098bad0896018484e8137070a2fcc8c0808fa666451a030c013149a16542b88039065e2e6491f8061026e1d0426a91d9228e09b447388ed080a24fc44584f5011e18540e98195035e43fa26aca4d00260cbc5d581370e69112e0098bad1c4217440718a4d0186054c2258ecb236600f43c791810ac22f642d884948897004c5d68e2101c629340618039065e3d647ad8f57247e1d0401e91d9228e2f6447385b1127e13c42958533092a451c475893706fe03f40098a4d018615848dc878d0ace1f14188941108ee257c26b84d5037a112c443403d807a58443bd820b266d0b260418a4d0b2a15c418a80ed09e6494c8da89f711b6240416491db0e2e2e3c39ac2d514c91c5e5f780e289e70c542798545a36646b43c787390f62220c48392e9235513ce18a80391f8a238c46d888312024ba491b82438e76306a041ca4d01c61f2404180130486171c18992112332485490b92130a6e00e439d962b1336267c49f888b1376483c02a951b025e1e140488b9300c213cc85343138b8e2eb418991b3236246bc3c7872f0eb614dcb15899913364b944be893f228e26ec5c991ad00aa13cc84e83850b6a1f32279c25d007a58444da807304f21e9c2298496862700e41979247249a050c29b87352c561e144cd899f1726236c44587c1215210145cc9611136a114c913960f081e4952121ca4d1742004c0718a4d175a090c8d88b97213a0a348d680550f2a546a121c013149a038c197924d048642cc146923f00aa2eaca8d428d8a6a1512121c735065e00e40a9951b00a2015487f923f0a6a58ac4cd8951127e018c2798b930c2a190473c40838f9229340718315112e) (q (ReplayFast.packedGroup 6 0xdac5bf8a69077e041c5cd83a706f10b8e1e482e2812300d40484415a1060dfc82c42e3815629a45f2810701fa21b44338bdf17ce3a64af2927d16de1c745e18b6b03b107a6055800103d257a45e782e30e921e245f28555181e599c7718631082907a600080ab0e9211c45e78b7f0f121e0c5f285250ece07a424c82f083d307a415b905912564762005c00b1c8509b613691db06fa42d21acc107027a2a14841908120b21e3c1bf91470ebe23bc1ac9078893351942a3932c83d33e74800900305f23fec0f4878f0af61ce44a0447185c2000222dcf9d200215ec7fd44599f3a0504006444b827a420c84089d920b1041e0838f9d02663eaa1b5c36b0e010be69ef8f9c820f04dc09e90188157000417c8107029a3c34055438597622f9a17cc00100a6041c17c83c916fe5d741c285ab058649421e4c64103fe0a621e3cfe7063a40021c2c5ab10960b0c92642f98002014c1708b7f05f20004170874911b90de61898fff05723f72189c2c3056e475a038c07102490be615782f92eba16aa17cc2af056e476416bd75d051b212c8ee42699a5221b4697425195b22b744358ade83c337ec71d41cf95b221b456e41639fce400c7ee8373078a240c47f931f25c61e6a083c00100a65a9c07980bf015700cc1d98b9a815304dc7e0404fa15604dc7fc403d9fce400405d8faa80671dfc1bc8377216900c68fd8fff249a046c858400180020abc018803d009e00cc05491c52b9a484c39e80ab24224bcc5348bdf0bc617745e3957117a902ae2a980ab016100ce01e803100662932054c03d00de2934024803100020abc05480ab83e24502027c03d006229340198a4d020e00f601892172332000415780e3149a030c7f682b3058247149098a85241a429c42c839902c6013c18a803d08964504b8e81671656484201ec001006246640278315242e038c7f682b3238a0b04909920d10b20abc796876708b22a147958a4d018600f405580f0809f058c2b88031242e038c8cc80011fda0acc8e282c12426483442c82af150a00e490a878f0e762934009804f0f6203b420289a7007a4b742ca920f09e2022c536819f800a21820b1c0311fda00c490b80e32332000415991c50582484c9068859055e2a148538a4d02c645040b3921117ce16d445c8bd482c700c490b80e32332000415991c50582484c9068859055e3cb43b38459150a3cac52680c3007a03cc055c0151cce116caf2950314da022c5e5403da14e485c90881390b6a2b7c45c8ad2806300c401e8315149a038c0558620824f0cbc92640ab949a057c270403d800200c41dd8bad062a0abc0718a4d0186125400182bd1cf242748dc8859007a02ac225971d018e2cac8d740c782ce1382055c03100020f04534403d80622eb407180010006125415e82af062a39e484e91b3149a030c55c911102ce46bc4e69407235900c65268001002600c407680ef007a031c0558a69077e0ed45cd40c7855e01bc05481f109c102ae01e8013149a00c407780ed00020abc07180c300d619d4b01957101f6073c09281f1134100c6009800101c62934061803d006246cc05591812b9a46c4af491ad09ae049c8d740ab802600f401891b51d963b34526804900020abc03780ab235e560c84e85b50276031c0a3c15f222100c600080e3149a030c15f82b10062475c8ec95e923a6135c8ea81278aea2f3a018ca4d0002560c15f8049055e01bc018924f21620be47aa924d015649142da8bcf17aa15d42e685cb250648f4326869d28d62d4c9fc40c7815a4a0c56940ab80de01240b18146806301bc526804900020abc07180c304ba57a45a7881f0ece171cb2c803105fa49bcaf28bcf17ce2f0c5b784cb230d00f6000803d236a0af4801403d8002000c0328767055e038c542803d015646cc8d78fd1213a27348d687470f0502ae1578a85057a3eac7fe8385027616d47fc88590f9e020e18983c880cb01947e882c32361019615f82bd1ffd00f60008003055e00f48d98fd1058646c43b3884b126646da01ec013007a000407182bd1f560e147fc885917362f9c17e86bd2bca2f0c5b7804389861c7201ec0010006038c5268153074e29a41df8b9a80072f3415e82b11fb9000601e8001242e3fb400183150086019490880830519019618a8a4d1472038a021ca4d0092038ca8d803382be4502001c001242a485c8cc873b0f1e00f47f68a4d0006171c90880330ae21ec44d392cb04d62894134920f008610142c7859f21da0a3452680491e563cb4071825d00d6031c90686b510b200145f34033a42a485c3c79199149a560c8538127238a00cc90995e905ae483c2ba8ca08067485490b873b0eb60944907803313360a4cb1592190a4a0782019d21511b628945c4804306a643b2001ca4d007a00047f68049242a485c3c7919901c6030c0b180f30e7615c42ca87b11536483a000c03d0066000c0328001175a02ac8d780832e362cac84e40ab80022eb401e803300060194197924701065c6c5958b9881070c544e58a4c8003293401e8033000601940248571002603b45bf8a69000246cc8da91af0276444484e806b05ce07c48d880ab0a4a2672000c0330006293400980ed14d22dfc01e806500920004924813b22ca42d4035923905a60b9c0f891db249e02ac1bd8470800300cc0018a4d002603b45348b7f007a) (ReplayFast.packedGroup 6 0xacc89248e19a0e036c470491991c2341c06b825091db23b40094907850a0a0c38794f291db137c49446398d3e4c0a15dc69f28810ace8b082bb1f81066e0cd80c30686237431c816502c20f5c5b2870f1c1e0accb23463983360d0c06188dd2c8e066c951804901860d0ca6588968337066c2a9c16507b6154a0cdc8ed06aa0f3c4838049123a19d4ac186392c062464ab8823f030e066c15a491d91da0f3c1c482689213137c15a490791da0d5444b88ef89be061a476c7e9002523ae14691d89117222c009433b903e391c19d48e38eda3c9447182a891cf0a5caf2965491c7007c47487e487272cbc009433b87260cea470cddf10d2379246ecb750f2923665af886d16b11e5693e879485931c94275850b059115aeaf2856a8f471e8c3d0c76d14522a7c154882b00f23e7c35787a12bad211e69688472c8d22be3d381e09137058402493ea8f471d843f187df20221e8ca0b92b8912f137c159d1251f820acc888488b89be3332332c5692c1514be29786648f933f9c3e49002864746d419191fe910f1c341544847908e493c8588399246921ce4aa8a7d14b11f363e690028ef71dec91f483f8a5e48f4332c5371ff50e2643983888477156c11d86650a5e20fc922452f8a5e14c47ff483f801a0aec8ea4393872620fa43dd245235e0b047fe42b5a222449415a916090e721cc84f8387214921ce1c9838d238521ae7e8900106463f9a1c4d0ab23a20e248fa47c1a3ea46ac19192368f1b0a9c152870d002a0a1a22dd08320b20e2c830423b8f82116c11d91d88af315e4923878d2101219691f907b065247da22dc7c108b60aec926857b20fd211e42382c120063eac1cc8ff8908f46d484e839923551f1643c82a5054e0c14432870d2b89017e3e2805e908b49f443d433ba166406419d909c907f46ac91b833b20f1207e93e974d10c11dfe3bf91d88863579421882aa8fff46c419191fa8f8b1f1415a82bb1fa11fa626f8b068f9f427419190a48f9b3f9c9a18faa87233f9c80183911f551f261c58fdc8f8b46c47ff82b323ad1f0691e8ffb0576474a3cdc7c10f36476c1c391fe8f8347d491c838b23a11e9e13b86e12bca218c32796568f370e541c791c28f2b5d8c430478d8aee48fa3bfd059067646021b6c36d123915e6b4d85790aea41ea3bec86d14411dee8d6832323ed135e8fc8323235d013e0298f0d01ee03cc8f48315017e1e4459e90a6800300040279215109648643a989f908e20e1421c80052c1e2eca000c2990ef649ec027921500021df49098bc7070a2f949568c0301d22ba43ed84d68efb49ec3b0926b170d1dee02792150ef6484c14c8b1b01c600045f2877d145e07fc32092ac8efb293406180f3131e00540248641121226945bf477b80021d841c280e30f4a013c90a84710ef603ec3f083d50e8a2e1a3bdc0010ec2013c90a87db109603a45de475f8cf620fa3adcbd110ce2f4a3a0cc0f170d1cf61598fec8e6b283c83547178272429a332cdbf10da370a0f1c1f303c61992238c25904ba038a11dc57b20b1013e000823b009e163c5bf8be5070a0a642388a69049a07fca9b954517b64b9c5e78bc7255a13bc91e447184b20f041df801317361f643ed87d509c205fc1258716809f11c411d82590532013c2368641130209d44fc83d50709013e14c823b00020e145cd8e9908ce0b7c320932d14d21c745b79391099a013a38bc27d0c9b23dc23a445994da219c535425589e6116211dc00101c62934061838504762dfc12a83a909c21764001878902be01240798be524f60bc212aca4d01c6030c3d285df286a23a42708769153e4a84001815f0c9a176400180f30f1207c4b01928484770e14370800101c61e9412e8a4d01d21f643ed83ab08da05fc27080050e2219042398f9f0c9e198c11d824d053108ee30689ed04aa08ec127932d0d9a5c4c4c7425593da0c543509349131a5d1cba440e9949a038c06187a50bbe577ca1a884309c211b4327865f0ed2209c3208473254209540b380e9029e2c3c2e4869d2691095632782551e3e263a12ac7690caa198c42186e1049e55ec7d482551fb21b44af04701970221b45be46fd8da2095a326c01500920aa400146219702219c5c145d98bb20ac415c91b08bb3460415f91d68b9747542ba91d28b6b23a44f74599ac8e34b41df82508b1f1d244dc4567a47a42b47be91d28ac341ec09990ac8aa72c1c0094545a2c20ae48924533af221a1423a437786ee42941b9909e8a5742c485290b3213e1e44397877c8a3f04cc1be905886ef0ddc37e44f59f560ddc7f344f3828604f483e442d97e23ff409d8faa815302a484a40ab809a38b2000c0ab242a00045f2884b10ce48645f3842d2bca49f4903871d17860f8c21c8ba689c7378c4368dde89331d7c4fd40ab81562f944368bdf24f6300c5e38ae90932135e5ea84e1049a091453484d58ce22dba24cc81b0c9a3c7a092c2df03c2073c08380c905c501c6092807125810b8e12c927d10c2562c13a976283d32aac4368aa68157000405582e3179e07a45348c0f0a3e2f7c0ff824d28ca076caa28ee3178e212c277923e83d307a400080ab05c612645bf836b07820efc0098b9b05fa2f0c607851f17be22045b78be52b1a04cc58a843f03e22ba224cc00105be0b8e17184718a3e2f7c1bcc24d09c10b8e17181e90156))) (q (ReplayFast.packedGroup 6 0x16c4090844b108a24647ce409188ce1c740ec846d08e6000415781471c8e27bc139920d0892481c2488b0f21da064446c408f872a001c526804705be00dc0e74063806e29347f6921320d608ec853875d006a4c7405b831501be224c438888905262fb490c819107f243b2018c2af006e11b4031804125d64c742928315079a240c43888890062024480c8f7d20fd018e90a8fed242641ac11d872f006a4bac292878480730e540038530806f041c39a4007800e00361ca807d0002011c23981d90013034c29388d8800f0e5400480c7008e0e5401c846d0c820ba4004800701da1b44a57845f263a07841159539269d001e0238395007207641748009025e0abc7868063062a09d400694510a4a001c1e6890310e200c40f18478806340047ff872f0339001e12992151fda484c90891e90e5e1d7430287910f0a266400380370e1643b43fe8353243100361ca8039008e0ba403183151e1a002409782af04760f344808983001a13840a782b30061018e7868053072a502c159804f875e09a201cc009072a031c02382e1001204bc1ca8471008e038c320847308ce11b40ec803901da1b440f0800517fa04ac2d284eb019e4b1c7d194350c9e1bf201cc471055e013c18a82ef09ce1d1ca2885250072090c0f083d501d100e690a91991fda00e44fb80630ff1013e07180c3055e004c37f935b01f212542d4805500c615e41be8bad06fe023a004c395008e0abc0cf82e9009e014c17c864108e611b42b8854d062a0024072859509e103962b881b109ee146c14a837323f603948fc451ba42a484c90891e90e5e18143c89424836315c40ae82950362073a0cfc04705c20e5402382af01c61904239846708da07643068575062a172c36880ef0a36162c0cf81e10dc2001407486b50fb65d24ab745e5a33220dc907419f833e078228dc6d101c617943b0812b0a3616942b49471085a073a095c4f70255179636885e50b4a499c095876303c2001442e45e58d5e21840f045cb81c615d418a80c301e6006402a80510b52172c30185ff2d7219f434f863103c204b442e940101d1172e0288055055e146c2bc82428b531c443a288228af31d843c08f2f2d72078432f951c8487301c80190011ffa090c7e84575818603dc078942b0da20154b5c947f0c6515360298611035636421bed2152422483c50b879c85f3030c1a494ca8363050c0d8404f9e1a014c07b80f3062a02fc02741e3829e13820d8c37323f101060f182f90ace0f3402089031202222444881b1012214d49269757216106c67ff81b11f550be617c833501b64934859923f06fa3e520f1d07f21023e740f1907a882b10549998f9d228e420a298c0470a570b84526400da0023f9c7fd800d0f221ce42ba87b085df146c1e6890325964b74444837700c60bbc4fb91af137646b21bbc3771fa1146e90a91991fda48449078531168913c60ae829506f60dcc8fa429580c60f144818901263e260c4c982950dee49320aed21523d2484c907872f0f221cca027c05300120acc0189215214e47a4909804f0e5e26cc3c8932880630574018404f809e485223cc03108f214aa027c04f0eba484a1e3c3c71fd900267f690011fce0dcc1e2890311fe240498f92e3130600f469880bf001203cc14a85710ded126638b9210815302a48a04495892a3fb21cac047072a126416c83d911d912661ec80c311ba07821d2c35529950e5602382d907b2222a1c9cf9d06523f9a0b2c16522c50e0e3b085c125410dde1358ffa867740d4098909485670ddc549419b9e5a3cac0cd423ba42a3fb4909920f03c71cbc29a803b0f0905769868992810747148ec8b93010646020a3d2151fda485c0318146808f011c1f04147a41a1e3c42c83950931020e01c93f2808f05740418147238a011c2ec8c0f11d5011e0a391d9010605743c496630a9a172c8e9823b23b21ce43c485251726460402384f1261e26a460d91db10961d8449991dc828f020c0ae814705660ae40f185d88567485490987412b99051e0ae833b0106057452680e31f16030c15982b1028e598c8d787890aaa3b2c02480f300da540449981cf236e18ac09d85bf2222427423781ac856729348cc921505662e1a1acc31501e10ace3c485250a9a483c90a873b008e598c908857509e24b744b2930f1352155479580490e8a24cc4dc9501242e01b460d812f029a17945cc408382ba0e4c8e28fdd00060c4c159836b23a2476482c83350e923f742c7878323b61d643c7835910b20e0c04187ca85670acc8ec439382ba05bc19d806980d20ae415b8ffe86771d24238858f05af3b9c15ad58b03c10ace02982d6851b478c9c6423b981e0a320f1d24d181e212c928419b83c645020b7c0030e7a4662048c063012105761f0819b056a0cec1ed92cf02ba05bc2d4857909c5057615a833b07b64b3c00983d703c2137c0cd826902ba207c483858f08720acc475415d90ca0e243cd815d0b1e16a411d433b856a0cec26f819b039e0a643bf804d09be0e4c1e7826907121e6c1d2806b2c0615642c780ad08de07dc28d887f0aad0cee15a84df0336073c14c833b0eff0d0466980128677137c19d82690f36163c48e433b89be0f3c1c942b583c2066c1b682b507ae0f6c009877f067609a215ac8970336137c0e78299056a40d4b31878901ae15342d484e2923b) (q (ReplayFast.packedGroup 6 0xe6006800100720dac52681e1008e0b1c03cc07724fa579443c40478002003401c836b149a011c0e740778752238a023c3a7006e138403783c28073000401c82c703c2011c01c800d0002038c1d480e8806700cc3bc404780720784020c86108da001201cc00d000200e43b68a2901722a7c0da82a900f201dc0208ce9105641dc270824f0c920792020c00100721db405c82a9042e02fc2ca8571000e0c540209659145200340238599012902e6000803914521db4006825b0752038c27080b703c21f543ed817f039e02e42348ce9049d02e63aa858f00a628a405a89f1000e085c18a827d0ae214cc04a8601085900e600088af00720be4006800103c2579443183b30ede5b9a01cc00d0002038c05d8039018e02e4048c06f01224f9a063d27d2bca1f1470c4039817600e400040bb801a038c00083a709c2024c0f040b980ca591a05bc1f12979019603291991fda0b0490940938d7a024c430409582ba3fb2049c3eb049d023eb2382511a5a0efc90b90a707324832041c42d09323fb201ecfed09ea3fb4244803c80c316d410f401586763f02006c00d059a0002006c001001a0e6c00a80418eda00c647188f0802b0004006839b115d003600a83db00820004018829720020034840836d058a28a48598131074647f4554838d246d00c600a83db00820004006836d23fa005401890810172493418a925300c2020c80082c5011d020e7ac8f5d058a5954b2c83db009a01bc05581c7015901863c9837105ee318491b4015800200341b682c5002a004c006800106da0b1402091fd24a601843c695e51a5a0e3cae44061808247f492987930062004c006800106da0b149678865249a420405c83712b9226f44d889af25ba4bdc17d847723e611744d5842b10c649543fd835f11c101060008041001a0db4162876d07462a7c1548061004a096c0f0949b10563e7c13e800480c30004006836d058a010400ac3a30eda0aa400a8093153d010602083db000200341b682c500c20f5c020c001001a0db4162804101060f3c047c08f006b00d472c408f800200341b682c5012a1e9c128408380820004006836d058a020c1e780628107010418a8031000200341b682c51ffe3e7404780b71cb257940418d2c816f400c3e6839111f62aa45cd8883016d023e1b883a1011d02de06b89d680830004006836d058a004c020839307be0e840e7809589be0cea030c78d00c20aa400a809388c20a0a030c36d0e1a11841424041858a096c0378ebb017500c6006836d00021d9c0c4400d801a059400082cd001a01041aa91b3062a0004018876d052e0e8c1549001042e01842b880bf249a16541608195247d00c6006804106aa46cc0008031249a11fc1e782c1200238c4048c4692ca900c602083cf00610106000800700821db41d182ad08ce0f7a020c001059a0004003825b07be0e841f880ba801b0004006876d074601041ee816907b60aa405f87868083000400683a300820b141aa80948083000400683a30eda010405b83d90552085c2b8800107b228a418a809311de137c04840bf8eda0aa43d086650fc502de000800d074602da006c5530002096c00682c5074a007c01580bb88620782031c8e703c100360008041001a0f3c1ec88ae801b096c00980f7064600344358e3100de0b3c44d89cb2ae20fc43e797750862018a006c0130ffe003405bc2cd07bd003600983230f1e03dc2b8837107421f0400689bd031e26c43bd92dd153102561d28e0f003e221a049c2971fce3f447d587910e761ec44d192e32c663fe2041cfe70106400a048c35122c1023e7f38fff0f9a400c7fc879118c1020e1c78ff880830004030804080c7024c3e0406185a24d041d18a9f2c9e074403c87a302d2085c023854f20ed011e80887e3250a4ae2020c00105a21fa400983cf0073348c01ad5e503c100c600082d1115d003619187cf09ae5c6c09c81dc800f00546c94001872a011c0068a4d05be001c0238395001a14ac8eb91d9238a416419a8a4d00020abc7ee813d0c8211cc0ec83cd1206240496e888911225d048e98031213e23ac31490df0322449452f809502b614dc8ea4031806a04f419a975521521494018400d801a001c8ec8395238a011c1578fdd00c20ba48eb864108da185401c806306922efc020406388be23aa01cc03923aa050c0e74061800e0e5402382e11fba47648e282af01c646040418b9313ee04dc0a188db213e47544808ec9078a01841b8838323b501068e291c3063a427c1599301017500e6397805305f2470c18e87910236427c05f8ec901e6474c2b8803b1282195a018c5710af64bac8e94007872a001c526804705be023c1ca80310072056c2704039808e0e540038031007207642368473149a0dac00080410756391c4f7827303c22364134884303220dec58790fa80830e54023800700620dac0648a4d0b8e0b8c0f04039949a02441b54031808e0e54003808f00720764236812f149a0dac0008471055e05cc01885710bd6018c07d80410eaa4c7418a83cd12064c7c05b87a502fe1d64ba98fab21560dec14a40b7876a562c1368d2c811f0e540038a4d008e0b7c0478395000e29341b580470c8211b404880b7039e1b4412a972703c204940028f9f10522a8a05bc047072a001c1b58a4d011e11cc04884e1049e073c12a85ff290a) (ReplayFast.packedGroup 6 0x1f82035c111017e27bc72380c900d6210c51b8b0509c208b49cf40c780021e643a787b906c20b7c05f40958f32025423686410c1a1b44063825d03be033c27080e50f6a0982072ca1b02aa046c9bd40cf8da20ba40b9876102564d4ca3840c7856604440a680ed1da20ba204ac79904b21d3c3dc827108e6190450d864f19f24dea01fc00100061e6401f8f290f6e0f843a78038807f00fc05181070002000c3cc87b704d2073c3a6810509c6029cac18095019e0392053c2b303be031a04fc2b3018e07a201fc003000200fc79480f9026900fe09780a3020e000400182af022603e4174809f014e525c3de8269062a384c15981df007d044e00080030f324b42051c1070002000c0a380a309c20f8401c806900f207c455f40f982b60002051c1390002000c0f08107028e1e6415780a30ae2164c2cd85970c82185430680f905d2044410e8269039e098418a85e50ac2147c41b909c81f31904239846d05be3b7407c85c12722044cab740799dba01e2051c1390002000c08381470f32180ca42846d08e6190433e814105d2028c2a487b72b4209a4abf88bb056618c434f8347161e1f920a0c2df028504e60008003020e051c09c81350272000c0008107028e3b7413482b302b201a41f0413983c2000c0008799020e04e42f587e10ed211b450d41398002000c08387990282000400181e1020e051c3eb8165027200040ad800282cb056cae782e882b71e643a787b6828f1e643b096870fc2170494292d082871eecaf3883d01f1050695d87e0820f078400080030fb61f640ae810707a60f3c768890907c1041e000800303c21f6c3ec815d09c2050c0a3813908ce11b423981d90c820ba438e88d900fa041c3688141039e056c06981638a4e0a620adc1110756031a0a0c7db0fb205743cc8141000a24f47cf96e502fd041e3ec813905d201f423988d903b20dc43cc87bd0f6e581427183150e9a056c0e781070c164d8c4c5865d1bd2175ca3d415b807204bc0a0815f007d051e27087db01f61d0c1ea8f2908da0764b3c81eb100d050e0f084e10002000c3ed87d902ba051c0a1859702da180409c855102b505763cc82590e9e05fa0adc0fb08da190445d922d2cf20f520a1c001000607843ed814301f601a41f0810529be0f520a3c001000607840a184e10fb61e643db85ff0e9e05b401c810507c1050e3ed80fb0f321d0c76892d107aa166c2c341418756053408840dfad0e171433e958e807f00fc06f413fa3aa47e41c39232824b46c4135923c81cb41641bd9078807f00fc1e6856712064b2c13591812362104c84e40c781ca031c092413b807201a40268288824305542a2914081bf41ac82c80df20fd025604a906a823713a4275894681cb039480c40038002000c3cf81e1024249f4a6b834b10c6218432788290d3e04e423684730c8233e445d811a82730f841db8038826b00e41f04125a14e04d4908412183c20004001879f068a4d44090874f24fa0c4418683d307ae21841f0805f07d62702090c54107e2046e12e958a820f37e45af86bb0bc24d92072d06b027641f2071c4df0029037e2099018807f466404a90a7241e00fc135951f2ea9031e0a08133215d02fe05f80c7242213cc7fe40c7827e05047f640bfa0d613cc7ce406980d2041c8e24095a41e15dc90840778a6a4912001c0c7012a000c1d882690566037c03b4003812a000c16f80be819f035c14c40bf818e0ec413481cf00ee2a0c1df8542812b031c00180010242025442a80e5020e038c0978183017e033a071c121018e025442a80e5020e000c00083b1024a11b441e80e3023609a2092c0c7012a048442a80e5020e0f82072d1c523d2485c7f68069140d033e08380e5019d041e03481068243000c04a812105c20f82090c0010e9e09641578ee72b15046e3e4813d039d041e1898fdc81f30acc01b81e881cb0f340b18903263e03948ed91ff249e0dcc4c94095818e0252074d02320f6185c84240e58cb61daa05fc0bf0796240c98f873f06361dca04ac3b10129038e841905920c2281c7ce40df82aa27aa05fc07708b60c6c05f40cfa0d6105482c40c780060b64000800306ae1d3c12c8287003a0ad203cc2b304d1000e001804100f102fe8e1837f23fd01e604a83b100f21e6c13440958f3634b203cc3d30007000c1f0404789be02e2001c0950222000c03c80950222000c024800100da0ec401c80031f1659c41db9663017e1d9402390631cba3cac7af85cd082d02fe1db87890aaa540205ccc2d2069025648480010e8659c416b407982be102c8884077a38a47a41c59216808f484427c91d4807317648e295cd2425000e0b780032389003603781e708d207dc4794001808e00040f0800d058e00e201ec7ed27b100e6370825b00f201dcaf283a7012a09dc1f88863000a562c327866304fa23cc00f8794801b011c00082c7008e00341b581e1007204bc000825b07c21384123815f029e059c46c80b90eda1e842c787d50fb605fc3aa855b017602341e3803c8177373c4368dca81730ecc3d340b5953e00ca023c00d149a038c01c800103c2011c239846708da0764002809501d2038c002809524fa21742ef97390ede209c38782ad08ca204c203409587522182023c25b00f201dcaf283a707c213844318861016a0fc40af81670c9e1dbc9ae850900c9))))) (q (q (q (ReplayFast.packedGroup 6 0x127c25b892d172223149b180911b8e311c0dc8c088123127c25b892d1722230495995fd18a9023e17a806f00e6076c74c86cf093e136cb288079a726012c0fe8c3680e701cc03c8dec80c707f40dc806280f301cc037927b00f22b7495b8245011e12dc25e892d0d96004c06a8fe91b9e4ac4451894e811f373c62a88771ad101e60398add00de076c0c9807324f601e440a81af006a09142df90cc806b064c24f803480f3076c0c9849f097a004c06a82151182231c95988a700f24ac4a028c5480f3373c4a780fd00f100d601a8f0112e2232c5c8821503fa24b406a84b9181901ce037807300ef219c6f74073aaae01dc338807303b64adc122808390ce315a039c5db0112145424f819300e623144af8b91042a1a4c10180d50b7203f403c80cd0ce230da03cc245202501de93d955880e7064c9e3406f95d201bc1c28a6917aa3a6426a406fa4f62f1a036c86716e5002e361800a80d71ebc621406994be2d243cb8b5080c719bc5c8819303ad01860c990c910ae40fa026c0ef0a09011e337819303ae4f6a020cc9f22b21064887403f9f7e4524160910c806f00dc57c403b83920472012c49f0882076c36280248073064c6704025804a4e9a01bcb6309962ce201acab3184a35242948d5880671f1c5a84025918a232c4b58562801b27fc6a8400b8d8e376a004c009010e022c5a14009959a0234530400399362c2a000c003001200041d0803300020b34001400180060024000800d004a00d4631870d1cb228a403984e102aa3d3cae5800b012211a422981110ab202c4b0992af2ae2125c9cb86ab2629002e3b787710e1a1ea40268aa1015658fc9f5806d03e6066c085800b105900d60128003001200341d3807309c205541e180b7022100960018009001a28a40398001006a00943d481e107c257947338064806b000c004800d006728a401a4025800600240068a2904b600041d381110e9e0784af283d50e365b9a006c00305a60094001800900e6003401995670002119c1568771043e5c5495d4033801200940a78153025e003400081df00720abc001807305aa119c32082ad0c2a1dc451587370076240c1e69199142e265490740258072003400480030002044495781e100c249f2006c003053a0a6c00483ad04b6000423684730c8218340f086e110c6218432786630cbe1a7c35786b319f222ec3f94009804a000c0068009059e018a004c003004a003401996590eda595400495e5011d00ce00182d3004b00340128003115e00940068009000200cc0e783df06b600fa019cf29039e01041f0402580060b340068009000200dc0ef8025006607a4696809301510096000803700121e640e780830b3600943db92d10e9a510c33e8640806f00dc00481ce807f038c01b400d80d200fc00483cf07a601ac0238003113638c4342800101ee16842cd85570ca619640064047800601a40358001167e0f3c009839b008d01ae03483d3079e00fc00087bd00d61ea42d0859b0ab60f8443d883f017501ae034800901c6073a034c06b0012000c0f0806909c202dc049806f075227c40888469015501ae00182d300d3002400081cf03c2020c01b859b128a17fa020c0370f52019201fc001007e3054001403f85aa000a012c59b0c0500260008003004a00fc004816100d24d2c3d4804100d6211a034c3d70013000401f800903be01a4019826880d300240008025007e1ea4001876d2cb201a403283e080130004012803f03c2002493e8e44801300043d4800909c20f840af806480d31db41db403f807e0094001800100d20784035c2770dc20f6c1eb95e50ad60a9c34f86b30e1a24ba034c03f004a000c457803f07e20094001825b00020784af283d50e1a1d3c3a183e1055601bc032403f80060004012803f00831db43cc83a30fbe43041ed87a10bd61ef201fc003004a00c4088876d000200fc270815d250a091c2f58ec502e500c63b683a9006100fe000815b0221009600182cd004900ee96592dd06ee04940df91ad0076195a012c1e10082000c00081e105a60b1c16a876d0f32096c236847303b2119c01f87e1055a008401283692b4258141ff8465080d00fe000879900060ea401f811109c21d3406981670ab602ec14c88d9107e149c03b923a807f1db412d87db02fd00e6163800280131e6496880ed1da1000e0008003020e002401c803f16ea0d6cae385a107be3b442cd826905ca284c09f855b0a5e02ea01fc0390012041c0018001007e0f7c1ab83e11e52242201fc009020e078400080030f320f643de87b90e1a43042b48269007e0384368864080bf130438e403f8dc217042cb838916ee569432a943480730024083800100061e641ee83db007200fc3de8ed10f721c34860856900d203840b0805f07c101a600483db00021ef400181070f321ee438690c10ad23b4401f81e100720f7434f83e11f3e017c32f81570b9100fe00483db020e000400187990f7a1ee42f5969480730f6c3cc93188013000c0008009007200fc00480a3020e000c000874f0f523b74794809f039e02fc1f0804d0a2e04ea01fc03f0012000c000803987c23ca401c403f8012041c00080031e5201e41f0812100d1002601f80a3020e0784001800104d202540e780a7018e11cc0ec86410c1a1b4403585a101920ba403e8009053103263cc876101be) (ReplayFast.packedGroup 6 0x1a40ff81db049a00d425e80df006e11bc00987af0026036c3de806116bd00de06f84bd096e018c03480350016127c23781ff03b61b245178e99002620043d78037162630dc05f8c3c806f200459b80371681037e031806903fe076c0058e99006a127c06f8c45043211bc5a540df88de018c03481ff03b6002c74c8035093e310c048ccc5169101a6005806908d2024406f80e309723a6462a8d6906ba36e206fc0df00d23bd4048800b08d2018c0ed80350d923a6407184b901de2ac438e8ac315ca29da077c4b90cda002c74c8063093e035c38e80ef01f3308caaa8c3681df07f42dd821b296634f2071c0df0122018c0348ef5049600d407b801301b620542df904281bf00d46f18091001601a40318ef503b63a6401a866d1a9e16ec621409188de01a203ccc3d100202da034c2f50016024403181db00163a6401a849f096e12f406f806901de01e407140ef806a018c07b87bd0026036c56080ed89b640fa03cc6c90192064c06380fd11724a1c3ed8acb01fe01e468c406980163a640348af701c7018c25b81db00163a6462a804b186d01a603181fd01be00d425e80f7093e038c07692952d9e231c4ab806881db1ef400980db158240fa071c06303b6127c10c40df896e018c0ed803500163a6424f8b4900f2378a067d3231dd9023e57881d30c2a56ca006cddb10020032031c08f00c6002c01a81ff03b628bc00293b11d3202a45ff8bcf178e2dbc38e8be50b7e2f5441081bd0ba902a60ff8090811f002c04780a9019e018c00293b11d322ea45b88bc51fee2ee2067c4b9172902a6031800b000a4ec474c80a90e3a20840678bc3094a2dba067c063174d033677a81da81530334047c31500c612fc0678035062a03dc534800b24fa1f0c01a8315163632f4031800527623a6406c908716de1c7404784cd2b0e2e6a047c08f17aa0404054408f8bae2f52031c4db01c6551495b80df019e002c01a849f096e12f40ed8b1b00c6113c2f8869f2a721bd2031c06310022f1c5ea8bc309de15942e9883b011d039645586f281c700d425e84db019e2c6c3de80f70026038c81f406380c62f1204fc6db17ba2bac5eb8bc90c0e1b0433781b909de027a071c0d914d1038632f864f0abd018e5e4806317ad037e5b78e990015033e01a8bce819307f448740c783fa271a053c83b014d02a63cb928f1839029e1018948813f159428a85d312e6254c2be409792b61602047c6c712b215f2005c097070a002c0ff81db0c0e00d43648a2f011e029c0548b5f04922ffc2e885bf1b9e1c1c4b380b7002612e404f40b781b62a42054c0a7011e11bc5af40a7812e0e1400581ff03b6181c01a86c9011e127c0e980a90b7e15fc589896718aa08cc053809f944637b404f8db88153025c01a8385001607fc36481db145e023c24f84b7097a004c06d8193016e13bc0548f830d2625b44ab87af0b0902de0c986071ba6366c41c82030c8a24ec61f88c10466031a04bc035011e378a005c08f00162b72047c035016e28bc0ff81db10ce023c5ff8077100237946e880970eee11cc65b408f90ce2d841c280b703fe076c24f8035145e219c6f286c901923e9c4b589d312da255c4b3895d09de20041268193011e004c25e83db102a06bc882946b281e05dc48585f100ed023e3d7808f015103265178dd0817f080c05440b78016555a055c19119b902a627781930c364a4c49d40a7848a4adc58895b280c7159430c4037907653c47d3400b85ea00d424f80a7001602a40ed8607006e092c03180bf102a02dc25c8a23019202ac1b1946b1af624b42df917922ea3dc475e8573281102ae06480a7015202fc03180d7006e092c0ed8035102a02ac4259042819302a424f8063006e092c05389131af631544068dec816f02a40318037049600d405b40c78dae371a031c0a7006a378a01bc0a903b600d405380bf035e2054063803700c62d7c0c990cd2036212c1b190c880c702dc0634037815200d405380bf018e035c40a81af03b604bc24f824509ba018c07b84b9125a3dc4462896b01922c9401b952a819324b42908f011b621a243228d6c80c720540d78063164a202c0cb902880c720540c982152052408446086892566018c09b9404818f20540d781db169635444ff81930cde16ec8668245188902fe0548035014e12f46f184db016f04bc07b80130f7a1ebc9ba40ab902a410c81f880b2d4a52346a440a997ca029e05381db0cda0e1405488671af6315c2dd8d6a815311bc053c0a7025e00d424f83850d92076c06b8867100202540548b27102a06bc48f810f2052080c54080f68153127c06b8095100212dc25e80130f5e4e1441d820310a60fa44ea40a7814e00d46ed812f093e219c5a6804b012a369456880cc814f00d43ad40a383fa107a04fc2030dad02560c995ed272900d660186990069024e5d496ad16e101ce0398b5e8107020c62a408f8d2a214a037c1bb007100d601a86cf0bd2136c3794035806a2d7c037803514bd01be17a808f00de024600293b12b6501be0478e9900de076c36280350d9e49ec25b84bd10025abc04986f10c9e004c57b899701222302049d295166e2bdc4e788bf0e3a230441580918b7a2d42047c03500e7219c5b0403580de127c0398e99011e00d453c82f50432076a01ac2f5011e01cc74c806f24f6076c01a819324f6)) (q (ReplayFast.packedGroup 6 0x5ca0cfc4b92d6e0f644218861286a193c414882719f225bc17e830525421cac13a815b033b1b340ff8f1f1176263a0cdc4b905fa3cc4249820d2621066686691670426410a0c4d57725aa55d2095d6bb10a10156095850700aa054a095c0f302561d340a941798cfe21fc16d8631272e069421a925e80b319fc0bc82fd2ae6124c02c81a70fe257ec9ec86e70c5a08341b285a112d10166ab9867f05b64d5443f805927760d940c48366832b5ddc6b4418f801a0bf4b5e96ab084e109421193550c660d9c1b2867d01bd063668e84cd1afd06262d0922880eb01d44f1855c82df5adc86a40618cfa11b4006810d0e1a095c6a1810d126601820a9c36506de0c143db411981f604640b741259aa23fdc6be40dd90da054c09280ef2a960c0462a883b08d2037438e4153824a054a0c1c00d113d019e03381db01de0fcc0fe834e80cf019caa541739576402c555416f8e260b2209dcabd20162ab2033c13b03b605bc237800d0dca000435f806711d21c7446c8193109a4f72033c0ef07e61afc6ff8b61032606e4230871d00ce20147da416f8dca21540f04165801a0fd20a3c86d0b6d04ee1808111024a00149d881db01de1c7409d8c232aaa315209dd54b0e3a065c25194f6809b1ed4a18804c8257089c1b740ef825603bc7788300825703bc0958f17040e04ec77886b31f3e209c201823f038608e443089ef043e1ab437186e505ba0034bc2847309b20f8438e83e3227e448c15882b9221e051c8aa4117847e070c11c8f170d66218410f8f9f1052367410482071de233b408b847313ca56641f087d30e1e1c8c9c681992cce04541ed89a4825703bc778812b10da1b94077823f1de211bc101813b03864ee409c83e31e2e1a3435084c1098a34b452b8a55069e050401d4161941600ea095c6e5025505665628867158d055e6b988671ae9051e3c48685271d05069a681da822b038c08e40ef822a03bc37284b5022200140ab81590322073c9d881470282004c0aec4b902b712c4000415981de552a0abc0ef02a7044400284b52762053c436859d1b71053e00293b12b61053632788272691051e33988c526c63db438e4143860612820a0c4ad10f904fe306818c822b03bc08880050482072409d94491f3e170c6ce88611052045408b87e12c1e55d4ad9413b81de21d4088412baa3204aa09cc86d2ab504de51d8cfe816b02d4159413581aa12cc10a412b90d236f2090cd1318be22f468240ef822200342028121024a082c7d4933d01de0764213812b09765e1a095c71d1086082c37292650002150c134885f109a0efc14784df2399048609286e5024229740e74125801a1b94000886d095636e2090c00d0dca04762878000822712ac00041118dca0782053c6cb014d043e28680d0806b0d0c01a410b8d9a1d7a083c00d15c50416005888081f31a8c2b740ef801a529a076c00d0889038e00684be81bf168459640cf801a41ba05fc00b129902ee350849a816f003437d40a98962107204ac7050e05024623e922c811f1b2c7f4408d89660002034c00b1a0d018e2cf83e6801b003402fc00b03c10036237800c808f43cc90e86172441011606793da806f0cb488e4025a966265a006c00d17ca21b40058bde801b12f4009800d096a002c5ac400d801a009443684bd096e00dc6dc883b1a5e0bb46cf8c550482261c185805f226500de25b8db9008a19cc25e849f0406293c6f684551bc611b4230803711ae53b401c81da808b04644a24025896e002c6d98025001a080c06d800b093e5b3c4608df9093e02540ed883b097a002c26d846100d25e3a012c4b7001636cc006800b00c637840058a45149220ec26d802503b600dc6958d9f011e314201bc09108660112012c4db1076080c005849f1722230449080251a56367c458803718a1009625e800b004a11b446b8c50804b002c522809103721b6c41d8203093e2e440238943118a01f4261896b1b1a186c41584ed1f3e1a7c0128dcd011a118c1f040258bea00943a1855a811f55446ce81a880c7023c0314091ae4a03ec1ea408f8406127c9c981db088220ec25e800b0176136c230871d00d222d4305808d00f311b46574069947e2904959892128be22c46278d2911ae367411b40638016377a006c4bd002612f400685710f7a036c07b87af01d9018633e84fc808b1b44b664037930e3632006c4bd0026136c006800b11b2002c0e780d5097a12dc24f86cb006e21b46dc84a7117e17742f188c71bda373c47e95712e2234bcad182ed077a011419f40378d96002c25b8db31bf2012c45f81db1182231422092b326c6372ca9a871d130e57946278a11280900d606188dc801b138c005c06300d207fc0ed8a2f00163a6401a849f006e00149d8800d00f201845ff80050c0e31546b485bf1b9e1c746f686db032e19ac38381bd0a2a179c4b3932112e501e60348061049217440058bff093e00d40318037001a00149d881ff03b628bc1268e990e3a01e400983db097203e441081bd1b3214ec6ab8ae51b5101e640080b700f2351c0fe86f880c3002c03480370151003600293b103fe076c30386c9145e3a640068d51188a370c6be89ff032e19ac0de8b130c3a2d2c4b38bff1bae4df440e8f9e801b00149d881ff03b628bc74c806108e63704364800d1a9e1c740cb868e80c30244047403780c6) (q (ReplayFast.packedGroup 6 0x83c4b440d78b26223a04ac1930cde29dc0fe93b5116a4acc0b9813b29223e3203dc10d002a50d4414864f0972210c00f8861009a092c01e847509be04dc78f807b161202540ed86cd025622a4085409597ee18547d6939880f750d432784751086218441481371e3e209c32f866302ca007c6d596b702464e442f680b10f1201ec4d28437084609ec4ba80f3140a02544ef83bf01ae43c46e08a32821b00f45bf84b9002a137c026824b007a11d44218861286a20a409b8dab15d22da45348827103a197c327801f17ca3da444289c9021a048c374969f01621e2409889a51092076a09bd2a10fc2124c3cc842e82634ab479a4123ad6e1bb46c1869d0d424e5cab989e108464a842e48b050a122692086d27b1e3e02c43c492a116762692068cb0b10ce2c32010c62101062a340394015809a00f425c802108de558c0c392b703b604340688425087657449cb8493288a5944379830306860d14a918015010601cc08fd3990237213410c401581620052086c4230682124a068c0d1009a558c95b81db030e0084237803d0972043454f8d2324fa046c03981931f6242e416090c682374adc15382f300e611640438fc1109a3f2a086c0d1009a558c95b81db030e0084237810d070a01cc0c98e6f21750436068804d2ac6061c010803d0972210cb28943510c2059436793972ae6193c41493112cd61bd455192a1250e1e2408685b2802b1e245348015021b213442791c124b60b0480a40d1809a558c95b81db004211bc25c96b7007a108493d8913288a1a0407d869f272e55cc37a81652622108c182966b2cc603443ab80270fc6020c03981b9070a237c0c98513151a4324865857b10b20632013d37b2869008602686dd007a12e423a86830042009cab181871dea17bc60181db0d361a749cb95732cae0d0c1a0810d03da1b7c0918083023620542df8fcb208604c484d410d902a347c341813f1fc607e40e281c102460ffc4f3852d1cfa173c041811b023e2e9c09b810c827f034440a811f174e23244268198823f521c1c2411b902a3fbcaab8abb00c22aaa013c20f004d04366ad8c271802354a013c027028502b638883fe80431a0c01e84b910865944a1a84e110c2347c34e93972ae6198c4148fd9020626dc0fc802100324a8494080ac82071fd4b2640cb877e2b62050c18709c1027ebc78d8c80c31334267404d809a078202cd6551fbd013601e84b91086016400f88e9013e3bc41058fa9124e054c0b78a5d24ca11d42138425084601340308102809b50d404f820b10861cc432a88610dc2032c42188e9007a027c778847502ca12e47d48423084a082c49392650e62297402c816f286a198c9348153267a20a432f86550c9e218447c8aa3023e4e7c026810d1349027ea1a88271052207432f864f1086218447484b9003e0164b5b803d01420bf41e787db0faa142c4b784e101f6398c13e846f018e060c069815d07a2076c0b387ab2d1a046c5b8809f17a1046e0338c510a262d6a050d435104e20a432f864f1086218447484b92d6e00f46d5813f01420f6c270824708ea01840ad817f02aa057c0b6836506de046c95087b30b921a74428415b886e10e4211939726a90286a1a881d11d2016401e815b08de093c050818903362f820c4c03d00b223a40ad846f049e0284a1a881d031e09a438e8aa507e5056e01e83e109720164474815b286a20740c4415b97c2056c6b2418984d206240e7413f91d200f4a1a881d00b204fc5f28067033731446c68aa51a55063e5dc8a6b16e223545ce41898e3a23541f9416f996203bc5c0413f9962019c5c0401f8056007c00b802702dd02865fc8c6b0142321a02cc13f041650d432a884310c2016437087310196217c414865f0c9e297425c8fa91b0e00f47788475084610940b2892724ca054c99e88f91546047c9cf804d021a05fe4d283e0821b10840bf81ac809b210c25c8ee7021a01340b7417f89f6155a09fc05903b612e4b5b8843027e0bf41e785fb1e62124c1068861286a500427087c30faa209c7ec80fb02fe11bc21181831cc6093c1b380d302ce057c47a886d05e25e2c28988010e1105e601f82bf057a3f1a0aec21713e25a3a09fc059007a04fc02c81db0cda00f40ae886d18ee2fd42dd8b7c82bb23a40ae413f88de118409f815da86a2074178978f04d22a94bc5413f90da134206fc24709c1016625c8843007a01647788fa91b0e11d40b28427084a108c06f8153286a193c318933d0606210c493820b11f204fc02a415389be217a081c4b9134a108433e96df00aa18c206fc4b9267a0c1442189272d6e09041ed888d24d2277407d87e10ca20734386862f2556054a02cc8e9108600f425c810308de057417e83cf00b2066cab9805d02f20b6c1b280df06cd057601e83e105e25e3cbc5853d04d1040e01e847507c20bc4a1a881d2f1e5e2c5528269018f0f3c0c7406180c21e22050c4cd014100f60818641018e11cc23684670972560424982fd060a00f41c241038532031e06383d908e6076423684670c8212e4270815d2b02091424982fd060a020c01ec67b19f21b3425c96b707b2210c0c48861286a51f43f0803d033a4dea063c1fd044211cc0ec846d08ce190425c819f03c201cc0ff95810322124c35882fd0d9612c441889c31856031c33b88c101fa373c95992810206) (ReplayFast.packedGroup 6 0x54ea085c4ab040611bc005801115c22af45318a7b27260114a2f8e3d01e7076c0c588cf260e230c49184390905028e365800b055e11d412580f3021612ac6018ef5020a076c40a810d10ce028c6178c250d12482422681970c7a5482051c4ab22ce049440580a329c50436255800b22ce202c6b5410b98063bd408281db01ff055c07f88671a7e30e46d184b1014503fe6de8d412aca30ea079c24b001605642558ef5102a3fbc8b34095812a29ea063c021018e3502054d38500e202a40fe810d018f219c69f40a990ce30e2038cdbd1a8230ac61d40439666219c5984039802a22cc01c82af00161384125864d1d3200ec00886cb008630dc10184ab00e202a404393d3031629d4005867b0d9a4cb466a9307005e139c21c83d501ae00a409540a9801613841258af680e33a6453b40438076005445982af00161384125864d008601c438e80918956130ca2f920d119e230c49194dd090604f4099827b1ff206b4855407191661c74021803b09560054157800b09c2092c32684c328be031c46781db1186248c9ed804b8906062c4c24043802200544598039055e002c270824b0c9a00ec5618043023e076c33d932d19aa139c0258a2707aa09f4407819d0121012e04381fd0cf249e4b6b853f1b51010e00584e104962cda01cc071002a00ec008846f1d32002c05484ab0086012c90680ff0072076a025c46f008612ac10186cb1d32002c36e82af01e600e40ed860d0cf64cb466a965715ee021c9e9818b260e10e4b8b85490a8e019201ccaf7009653b401c40f394e613045384043895611bc0058043241a03fc0ed894301e6031a07fc00b1e9a1b74157867b265a3354b2b91d1056e3fe42a48420818f250c52f40b380161382054ce99186e07f40548ac30e3a0abc11288d126c6246c059812114de18ec22840b396723e1c58b40a983fa02a40598d051ae62ca407f8679010e5b5a059c4cd1a2102a6ad68ab681271c7405481fd012602cc59c8da7162d02a661c937315dd024e26681bd1a264dc458b4071855e0054038847480ab307c69f893119f62abc40080ff214500ee00a80110076137c1e78385256e076c0058e99178601545358b9d16e2131c6148aeb08de11a45d487f72a622ee202ac055055e11bc2348005102a36ac9e08b9b0e3a01845b7403b80760e12038c00b0496138201dc01500160abc0088e9909c2092c326846117862f945348ae90e3a00ec5b7405594d22ba45b78429173500ee0de9446802b004400a84d900aa046c5ef401580220154063801508c211a4459825100e2080c56b810d1ac500560638055002a0abc008810b007600340898070807711d402684db00e2048c8d38d651b1a29245228dfd278a20942268925094a06dc4888c51046a02a4049803a824732cc6c788671496359c572955518a6076c0e181611e2d042e06380550022042c006811b800212ac6d9410b802a031c02a8011007a027c00084db00220abc23a8df9019700147cf8663280203ecbbe8db3147e0fb4aaa803b28920502063c05517bd0276427901480ab004402a40938d42050200ac011002a11842348093013a031c26d88f704a234b40388203077e450c2648d67021a2d72063c09308c2013204ec011002a024c2308be111ee2f8a049c0dd00f722cc68340719b6e219c6da40158022015400a82af03c209a404f828f00e2205c8e34071813e09a42608db280ab037414c404d807a000201fcb6d176a2f045d28ae517c100f6258956c803f00fc0bc8fb90586446200ac0cb1a51004600a8011079e0134082801f0972004417e8493079e013401e805500f611849e8845708a60ebc07e809d00e2076c06380730cde024c0108193184a4ed49399404818f219c6b5802117cd01ee02a801f0972004417e8493079e00f423a80c70846076c1b280d300f601cc62a851317c901ee00880c7079e12e417e849308460d9406981db10ce01cc041851317cd01c636e860d0cf64cb42e0807080ab12e400882fd2ae617bc026401f802212e417e9573079e5adc026803d1d32210c2fd9401273617bca1a8861003e11d407d88270faa142c0c1815d1cc50046008804d048a12e40508011009a091493481cd036e194471b803d1d323bc425c805507b64adc37886f5272e55cc0c28345146e17b4058807300f600244a5407b83b6219c40093bd17cd0156008804d048a558a008c011002b12e402683db06f10046026803d00221184234939b00aa0344310801500f6100463d407b985626fc65c84d318d50156008805500f6042c08d804d2736020a08dc04d03fa021c9cd8461021a046c0fe810d08c2219c6b4411b9a0635b407f86792dad043636584b10811042e03d8055002229dc230804d273602540858a9d18562aaa085c4d3137e2ac204acab518562b8203dc055002201349cd846108b201ec5b9886716e101ee03d81db265a17444b081b9010e0efc07f814911422294959936304523da45f4407b83723dd45d34055809a0044234939b00e500860ed81af291100565fc886717f5004603d804d002a092c01e847500aa076c04a80110041025600a804d049600f423a805503b601ec04a83850216021c0c981d5116e4a642bf811b0105042e026824b00e503ce1df8b1c812b297c04a845880ab137c02686dd097219ec366932d19aa056c06b8055131e)))) (q (q (ReplayFast.packedGroup 6 0x1adc2e88d5f1a9e1ebc41c860701b626b42c18ab117fe355a04ad54b1ac60254558801100262e9c0a7824b18061ef456a8d4e812b552c6b1800b0022004c0ff824d145e357ca9b8d471a9e13bc3de88150b7e07643d79259032a1e24a3592e710b502463869270810b1a7c44e402b88e60a92010c57101b21ebc3de80f721010076528886d14822394048801d005628c43ba882f1d320082015c7750e421c4c01580110f723a6a01fc69901e100ae51a8a32803b1c4c2b887210f6e1dd40058725102203ec00e84eb09d200ac00880131406495401f830f240a0c641929221211a574c07a403f8e2615c439087b70eea1ca401f81191d7100fe00885710eea002c389801d0422021401f409199ea2942010c0fb0e4a1ca4274871310364a942858020810f0c248c68411232902160a8828a80c30184583403f80261c84015836d209a00fc187407fa32e468420890d280f70d34a5f407980f20ce419b903e80f340ac19e911a80e3004c26c8a1e80db0044009806d01ba23a4230846900e212b409c40718d7e03bc0a381392e4601be33980aa80db1b9403d406194a60c64352405d8776466c8c5838722f90156826848b0e590136967844280974c7432340458da222ea021cc2d2b7202e201fc39f073a0fc201ec6d105b500e6954869d008500ce0198b1c805f3c7c5a8402396b203bc574402180463fcc094401583965df2008c015004219040ff8011005e136c12081d908da119c0258038805f0054010864103fe11cc0ec846d08ce0abc1ed8011005e011406e803d03c23674a2485c3000a33e4a0181a3021207244308f9f2aa21f94aba8827047900f601e81910d9600fc026867919ba313a026cd8d0c12314201fc1cb1b6900e601f82ff00720bac5dc404b81ba0132022c01507920082021c5f91fc2152ca3a4021802a00841ed803b849a02ca010c1e107c2008400680110532037408d402191ee0a640108475022e0052010c0110532037400a802108ea027c123800501963e7c6b28db518a22074252402180220a6406e809f000a004414c80dd002a11d402e8dab1f3e00841f68d628043365c69d8c351a1e36d43bb8803099a0a3c8ef812d00c1005601d80150c824cb423981d908da119c025806d002202140ab92b7048a010c0c8802110ce30bc365890c804336541cb8c30802b012c00a807100421184b204021802a00ec036804b00e2008402292b7048a074c1fb851919710116038806d00760054008804b00de12ac01081d303b606bc0c9821900162054880807f0d110086010846f08c22c02010c00b00423bd4068402180aa0084234804510ce3222038c04b11661c72037cc7f1166021a025c03b00961904996847303b211b4223806d00160044ac0808500de080c25183e32446131426192b7048a2bec1f78c5880df4e1403794c910ce2a3c61c406fa99201c2025c06d0076005403c804b012a11bc03781db07ee1b3433d846f00162a2c37884df048a02445fd406f80de034204ac44708ea033404a8c7b03f632e204ad5550801012e01d80151d322fdc04a80a103a601e4036803b001600542618a8d03b64adc26f804b01222a22025c03b014201e4261806d151a076c95b84df012a517c4689363119e248c461800b00963bb2050c015012a11bc58440958076111c005801508ea092c0504087992a219c649407980220054648406d807601e4036847308ce2ee40088641265a11b40428867177501b601d80790c824cb423981d908da119c00580112b022f0c04292b7048a01b4a988b7080db2b9403640858cf61b34a018cf90c1a002c36e8e99000a3e7c430814d068e1b5435a929b01f216249bd858b04ea539a03fc245030e041203cc01516fd015657f846918dd01162348c868077005400883150532037403c80dd005e00ec23381d9013e064401e81bb008a290c5238adb1b6a469c10186cb10764f6cb9793d31182231431b8635010a01fc490817d1222029c2428feb083602f440494d0808b06440228db280770374657403990da00fa017c02f007203745ac403981ba11cc657402f859611cc38040158076005401784df256e076c36283cf0016004401c846f08c2015474c8087040612ac049826f00e5024e56f886715b9021e0ac93850326021c38e81d5037622d49b789171a2627146de40558d8a024c10184ab00aa09bc57b84ab22b6131c58e405594be086453b4039855e005401d802f0072004426f809509564adc0ed800b00aa06bc576807280ab137c95b88150956002c00884691806015421f95a107f9025695b81db0016025423480c6812b0564ad98d7b180603fa01cc4df256e076c1e7800b00223a64002864d116620546d588611a3e1fdc9c880390956015621f834505b900e602a84b11016459a017c0390076005400582af00221b2c017846108d202540518203095602a404393d30316064c0ed932d1cd64c1c43f80d72c0a263a054c46900e5028e2348461020a02a204ac6cb14be0564082809510ce2acc4868a78805f00ec3658039002a002c00880a301e6042c10184ab021a021c9e9818b0326076c33d86cd265a3354983802f0872035c087898f00ca151cb17410d88de01ca085c011007236ec4338db881e7004400a803b0072028c0ac810502162b9c255846f0d96002c0088e3d10ce29845468fe501e6) (q (ReplayFast.packedGroup 6 0x37e43318de9012a007c7828014812b49f43e19435104e193c6fc88430dc20254008801309662b6406a97651be21b44022850113da0534354934f0316497c2e880bb026a0a8c46097872e62313a04dc0110239009e008811500220474051809b189e3bc45ac81bb014a2b64120885f004d02960c88011002604d446293632b0a37e204dc01100265c3454a88cf16b2230c00f899715b1022e008811480f301e4a8b8833064e4882004ca5b1606022c59a40038012000a04bc32723d501e603c8097243d01e618c83332405011e0ed8079008e0cc41998099a112423430b9026808f011c19e8fb6812f0c9c8f64079a37a03a419a90ff247e185c92a40679a0e064405540278066078200ec01d004d017600e958a80b700741ea4057803a3572027c01d1a6900e600e937a806700e40198def10ce37b2019c38503fe076c00f803b07ae00e40278033032628bc1ee80570f8e374465b8dff0eee1a644828de480af345c6978c690eee1a644828d1a806700cc5b0404f870a004400984b300760f5c01c87e3001609348b2403980760f740ff824d009e4cd401c404f849a08cc1c2803b07ae07fc0ed801f0022004c027805718ae2d846e88de50966032202bc0110026007c0ff81db00760e1412683d7009e08cc02b88670d8a2d7c62a84b30326226202bcd1b163a345c1008c16809f3e44808828100b5007e239804f003e150a027c01f16fe11bc02781ff102a076c00893670f7a28bc00582470026025c3c484ad101649544379250809f007c657402b8e2a5b6200fc01f00221ef49b3802a803f007c015c02b009d007e02e802b003e091c0088013049205a402b405d8056007c1eb82af048e0044009805d00a611bcacb8907165d017600882af08de0a0a027c011023a0a62015c4d9003f037c00581e1003a007c23780df0016005c24f800f000a21847cf87990c9e4dec02281db01460a64008801304c6019c48a8df8803f037c005846f03c20014008801301be091c2378469003e00ac051826300160784150801701360abc4308f9f0062209c4d281ed14125d840ed8197053100ae123846f01be007c008800b002e0abc967843d07f60aeca3680bc803f0074157801f014a19d404c80df002e039c07583e5002211bc234800b001e004c07180a304f2098c03c848700560174027401f848e11bc06f8017055e0f9400884690016007c04dc01d001e0abc9b587890d0a02942fa827f02ee026c059889503ea184c0e08c132a021e0c3a380e1010a02f67cf81e0817302e48d88127242502e605c832b0672487a05cd1bb06664672059c3b70fce1e2428e85a10b363a02015c02b13e20eca03cc01d03da0a32037c6b9141a08c4934405780f224a200bc06f001a002c02b8753002e0784053c01d001e583c013401789b601bc02b803f0022003422f801309b20a440088a1d002e0034b07831080af01b402b84db00de0044006931d0016029c32081e1286618c2053c00d001600441fd81e1286a51b4326405789b601bc006800b00224c6c21e871100da078447b8005286a49f492f864f00ae127423d8e4709b20b7c4c88171039d015e02b86a1041a012c0d9406f80de028e006800b2f0501be26d806d00de017c051927d001a23dc008801304c6136401f80a680df002c03781e081575c8c56b406f80160f84055806d00160a6436584d9007e127c008801309b611cc42f86d901662bcc560806f07e502ce03684d9007e0044009903f0d2211ec243861f081a455a055c06d014649f400688f709b200fc26d80a78022004c34884870b5e099a051c00d11ee1c72050c7af1b41027e008801309b2136c348407189b613fa036c01101c500fe00887bc805b136c014c01100e1006e64280d51641003e04a801100261c9c12e825904b61c5412f809f00da003c66387ad0146112420788132a1e4732007c0a1013e00fc393801b00521c542398641102600b400797071591028e12e825904b6097c66387ad089245f48bd831b20890286036803f0022004c12c825b04be280413184db04cd01b601f800b00da1df450a406d807e11a426d800b0022038c036900713d227d41ba89fc805b0044009825d04b200b400d825f231a465420881ab0611027e26c803f8e4e0964016801b0e2a097c04a809f007e137c95b85391032101a04fc011002602542578000807f0044009872304ba096400d80290e2a5444396803f0f7d025604a8c232a96358c12292b72a96358c04a8c23048a00440098097812e2c8caa58d6300162e9c0d7911f0966430a04bc0951846552c6bd8d62812b02546b5954b1ac62e9c0fe809f164606e40508ab101461b3404b8d472d3e49ec6ab863f1a9d025e051954b1ac6029c0c593071cd61d442768ba7265a174433d86cd0022012c00981fd013e2c8c0508ab101aa06e400585250cee02240548d571e3e353c07b810f017e2a5c7cb83b90672025c0a540a982020514afe40a7aa96358c051867b174e07f404f8b2301422ac405393a11a9e49ec78f8d470ce2355a053c1b92a96358c46088c525664d8c111949d181203f46ab92871a8d028e5d38011002607f404f8b2301422ac406a85131abd02865d380110026552c6b181ff049a28bc6af911f2a6e351c3378d4f09de036c4e8409f83fa004400980951ad6552c6b1824b0bde347c77a8c030f7a) (ReplayFast.packedGroup 6 0x5d24288960f102a1834008809b01ce136c26c806d01a603343488e0b091e1bbc00983ab02ea01f4051800b093e058c0004013a4fa006a003c43b102a189ca3e83f92c1e036c00781ed0342069403680cd0026004426c80068027002c00b801f08e60e0403a971e800f007c234847301ea001c059830705560eba004d27d1f3e1e6401c40038022000c004804d0c82004c26f80ff0032163c08980110026137c07f802b001600d401187a5165d00d6004804d0022190406b81db1166004c26f80ff0032000ca3280ad00563a64005807313e61f6cae485fd0d02511434f95731f3e197c2ae80a9084600d48f98a67013100d6050871d098601aa011c009009a004432080190026137c07f83d70be20244077802b0016004c26f810c8033004c26f80e480270044004804d0c82035c0019465015a00ac0058047000600ea004c0030056002c004803b1499002601580110016137c07f92b70c8200d41b68115073e193c41486f5254217c4039400380563a6400c80090046010c0018012808700640048023006b00ac008800b09be00d466640138d32006400480230056004400580128007034c93d8c030022002c075804900a2041c41a81db0c821e2400180b9255a1e2c28980008047014c0414019a4f61b3c01580110016008c526836b009a4b9c32085ad057603ec9d884230031008e367802b0022002c26f80ff256e1bc4b2880c50c82193c1b68f9f01260aea004c0430bee1b3c01580110016008c26f80352ca23334601927b256e19040588011001602b402a809d08460b74004402380861c3c38686cf0056004400586e100ba008cb28810b00c1008e02686410022014c03b84610bee300c93d80b101c602b42ca85e90d9e002c375800706b20be405985230556030404e802301020ebc08c887327ea02d4850807880bb010c2fb870f24f6300c015801100161b84369810b01861384421927d01761bac07981010c82041cb8b848080871b3c015801100164bcc37986490c9e137ca1a8f9f0d66021431c8755018e1b4a015c011001600fc60186cf24f6017407c8043049a137c01588b30e9a1d3cb5995b30c82108403292f30c9e50d47cf86af0b4e037c201896301d901960088089007e166c07887eb109a019465a4043807e0044367800b0de25944379864f0b36045c3a7886309c20314021405d8e9600ae008802b0212017208cc55d0006027208bd33b0212210442e4115a86a00440628862822705a455c4009801229fc4ed972a822300fc55c866081e303c4008408ba08640ac207903281070044045846d0105043e87a831721d104163a5957f0fde1894082410d965e0042072c0e50de903fe43188610c9e05ea01dc01100762ae2078c7eb10665772026c0110cf61b34078846d009902b60088439021a03c4320408981fe5a1a00cc07701120064056404d809a012a07dc0fb0021033606680108207115c08140818102043c18c83271e65043e795831d1eb102762d5884d0139041e0878111020e3f3a088c32f06663f42087cff51fae0cac800410786723fb2053c00d0ea6041c053801a80cf028c005806681d30b7c07440dd804e2ae2068c48f01a1036e311881480ff01fc04bc09721d6103c87a4097881a1f42020c0410ada4332047ce9f1cea1034755405b801a121c06e4033a312433c208917e805f3a7c753832d1c71009601c8f9e8047008c012921b06324802012c333012d008e91b91f5063a4832010c68724420ca483a400180022bdc0878b611d32008a000c00114be004457484b311b2002c0ff824d2a6e28bc5aa8b4900b62b045a080db09de4204a35923e8003043c5b0812f096a00040058011004a1c7441588e92bca2cdc3e1820509522ba4010808f169233dc460927b163a4acc4ae94b516a25abc3214025837a043c5b084b5000200440058ae903fa00cc04780251692230459b92b3286a5274327802e821f215400dc111003500ce18a8032804f0c54013410d862a11aa085c3150e31008618a802082130c541404105862a22b2015c3150055015618a95b4809b0c54026404b862a012a009c31500a90046008801280c70c540314101862a2bd207fc3152309001e18a800681f70c5457e40f9862a0c7a07bc3152de903d618a942a81e70c544f640f1862a2602077c31511a503a618a83fa81cf0c5437f40e3862a1c7a05bc315016d038618a829e81bf0c5430840dd862a0c8206cc3150d15035e18a8d4481ab0c5498e40d1862a5d8a066c3151269032e18a952c81930c54b3040c7862a56fa062c3152b4902fe18a8e4681770c54a6340b3862a51da054c3151e11029618a959681370c5477e4095862a0992049c315259d022e18a828a81130c541424083862a0a1a03bc315050501ce18a83de80b70c543de4033825e016c009401b800200560198011002a03dc0058013003601cc3de90810f5e2c644338de280e7004400984b30709016e2598020802b300c03983850022004c00a80d500b607f450c927b0cf64cb478f85d100ee373c6f68089015101de03b86712ab1016e0088013070a005406a8c030066002c0418245256e076c0c984b321861a5c81a40158066024a000c0150e3a004400981e111d236cc25480e30001009ea1580cf0c1e1b44062401597be111c013808b0136003400b81e11a5228fca1a927d00b6))) (q (ReplayFast.packedGroup 5 0x193c4138037007e0024abf8299008a010c0118030806f00340028f9f104e193c47b84d9006a1b8400980a30cc200dc06f80f31fb220540434037801a007c00b95792b6500d6009800d000a13647cf806d0c9e209c08182a30d42083401a801f045e1444abf8660806b004c006800509b6136437080dd143d00ce009801f022100c608790dc805f00fc4c48640804b401c0364015801a405c0824013802213640098e1d007e005406181df0b22168c2d0803301a2413c0178025000218b2012c013007e00542c885a31c3a030c0688033005e405c35a800d107a028c01284db011d00be01f85910b46413c2d0800d107a4d3c0268025806a03d200ac013001a028c26d8015019200943078033102a008c4bd803701150096009800d002a032426d802f002600fc368860d002a00f470e879f001616340708001269e193c05e401589b6004c01e801508e6119c320805b008200c40124041802600fc00680a713125cea01ec48f00d900c604780a2804b1e7c01f86d12b76009430684db1c3a028c005858d0c5a194433382351a0e007441880aa804b003400780050049005626d8013001a003c05180a500da121c2478015006200243a580408063002cb23401580da005400940198146098c88680a304c6002c1e08251003e019c85c4015890e0034052879f0146002c6528015003200c4023401d828e2eba009c06d003a004c0538070803b004c053800d2c1e205424780c300f6136c000801d06b22ae44bb85030c9e187ca1a8066803b003400b86d1003a05347cf401d803e019c30f4013803a02fc009401d807a01c401e84870146012c061801d091e12340068051012a033c07a801f08ca06bc368862b09b601240ba86ef09ca597a024c2e7015d007626d804f007a13fc246848f007a01243d2800d001e002c0618095019e0784370801d00c61d5a027c03d090e0136051804b89b6010201ec011002602fc26d84d9001a0044074804b016e00f2025c04b001a004406a86410c661b4400b404b89b61364006801101d2123c24680f702d6190401e8049017e05c40ba847b0dde192c00d40498016011a01ec01100160be401e8991017e011e93e81e0807b002c0e740158e961e7c99d40038006005201dc0b3009d00e61a3803d0c1d00ce24380d8803301fc00c8033057200e200cc097057e0ac401d4007800e0062021c19703b500ee87091cf0822479201cd1bf21b210448d24035803e06ba015c01f0a21008e051880b03b5006e368804a8033106451e4007865a0c5c20c901e800310ecb0780cd0002004426d84d9014e13fa000c0070876144400080df0021000621d800700a2) (q (ReplayFast.packedGroup 4 0x13640008011014e005c009800500da50d4327801b0045002600680010022005c1f2806d0c8250d4327801a800f029401780ca800b1a1c010831b0cd1000626d801300221364348803f09b60004002800d00d2001c00481d3004a00a4ad9859b0b46164456496b100de01b2004c03f000a002c24f8007005a16842d1800903b6086400e400981460004002800b0c5a199c418801c800f136400884db0002001400580ab08e60064b23400189b600240088007000a003400584d9007e009c0148051019e16840078359068e00e4239846903de000400a964700b2304a007c009007e00a42cd80d309b2003c0c58007000a05d407e801f0016127c683801d015608544669404804f002401f84d90022004c50f81810d661a9c006802b004d003e26d800f0053004c014400f80220034007805109b6015c01d40098026027a003c00703da00b4069807d000a028c005849f001100b6009802c800f1364009801109b600c426d801100261a4426d80110026287c0068007102a1b4403e80050146002c24f80d30b42336c004c0ab0a4e341a003c4d9002200240028023000e019c0fb862f0065001e26c80110026028c184803f0da22b2400385f2806300fc348400989b6004c00884d90fb9001600884d9006a004c006800f0146002c002806d1f3e) (ReplayFast.packedGroup 0 0xc0088299011a017c0008011014e00340038009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38333 : (runProg 6 (evenMask 217) (s38333,get4 s38333 0) p38333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z2958 62),Z6852,(R u1 Z3 1)⟩,⟨(R u45 Z627 45),(R (R Z4298 u56 56) u120 120),(R Z7608 u95 95),(R u45 Z627 45)⟩,⟨Z1305,Z5211,Z1305,Z1305⟩,⟨(R Z2100 u120 120),Z5956,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z148,Z3327,Z7005,Z148⟩,⟨Z929,Z4790,Z929,Z929⟩,⟨Z1489,Z5356,Z1489,Z1489⟩,⟨(R u107 Z2273 107),Z6188,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z309,Z3546,Z7263,Z309⟩,⟨Z1072,Z4940,Z1072,Z1072⟩,⟨Z1774,(R Z5518 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z6388,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,Z7402,(R u65 Z437 65)⟩,⟨Z1156,(R (R Z5085 u78 78) u124 124),Z1156,Z1156⟩,⟨Z1966,(R (R Z5689 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),Z6646,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u43 Z3009 43),Z6905,(R u65 Z25 65)⟩,⟨Z724,(R Z4502 u124 124),Z7683,Z724⟩,⟨(R u92 Z1334 92),Z5241,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2196,Z5996,Z2196,Z2196⟩⟩,⟨⟨Z180,Z3392,Z7092,Z180⟩,⟨Z980,Z4815,Z980,Z980⟩,⟨Z1524,(R (R Z5393 u56 56) u120 120),Z1524,Z1524⟩,⟨(R u109 Z2317 109),(R Z6238 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z346,Z3589,(R Z7308 u16 16),Z346⟩,⟨Z1101,Z4986,Z1101,Z1101⟩,⟨(R u107 Z1828 107),(R Z5569 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z489,Z3800,Z7432,Z489⟩,⟨Z1180,(R Z5116 u78 78),Z1180,Z1180⟩,⟨Z1988,(R (R Z5728 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2718 113),Z6726,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3145 109),(R Z6929 u16 16),(R u1 Z42 1)⟩,⟨(R u96 Z811 96),(R (R Z4696 u56 56) u120 120),Z7779,(R u96 Z811 96)⟩,⟨Z1352,Z5287,Z1352,Z1352⟩,⟨(R u43 Z2222 43),Z6056,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,(R Z7177 u16 16),(R u65 Z225 65)⟩,⟨Z1005,Z4851,Z1005,Z1005⟩,⟨Z1583,Z5438,Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6296,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z369,Z3635,(R Z7334 u16 16),Z369⟩,⟨Z1122,(R (R Z5025 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1866,Z5607,Z1866,Z1866⟩,⟨(R u49 Z2532 49),Z6506,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3859,Z7484,(R u107 Z542 107)⟩,⟨Z1213,(R Z5143 u78 78),Z1213,Z1213⟩,⟨Z2032,(R (R Z5792 u56 56) u120 120),Z2032,Z2032⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6770 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3261 u95 95) u128 128),Z6962,(R u1 Z89 1)⟩,⟨Z883,(R Z4748 u124 124),Z883,Z883⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5331,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u107 Z2239 107),(R Z6138 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z272,Z3495,Z7210,Z272⟩,⟨(R u92 Z1030 92),(R Z4902 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R Z5484 u56 56) u120 120),(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6342,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z391,Z3684,(R Z7365 u16 16),Z391⟩,⟨Z1140,(R (R Z5053 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1889,(R Z5640 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u92 Z594 92),Z4054,(R Z7544 u95 95),(R u92 Z594 92)⟩,⟨Z1254,(R (R Z5184 u78 78) u124 124),Z1254,Z1254⟩,⟨Z2064,(R Z5829 u124 124),Z2064,Z2064⟩,⟨(R Z2836 u120 120),Z6801,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u62 Z2964 62),Z6863,(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z4440,Z7639,(R u109 Z659 109)⟩,⟨Z1313,Z5216,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5964,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z159,Z3353,Z7018,Z159⟩,⟨Z933,(R Z4796 u124 124),Z933,Z933⟩,⟨Z1498,Z5362,Z1498,Z1498⟩,⟨(R u45 Z2297 45),(R Z6204 u95 95),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z328,Z3553,(R Z7293 u16 16),Z328⟩,⟨Z1083,(R (R Z4948 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1778,(R (R Z5528 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2502 49),Z6396,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z455,Z3759,Z7409,Z455⟩,⟨Z1160,(R Z5091 u78 78),Z1160,Z1160⟩,⟨Z1972,(R Z5695 u124 124),Z1972,Z1972⟩,⟨(R (R Z2679 u120 120) u124 124),Z6682,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z3042 107),Z6915,(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z4552,Z7703,(R Z749 u16 16)⟩,⟨Z1338,Z5247,Z1338,Z1338⟩,⟨Z2201,Z6008,Z2201,Z2201⟩⟩,⟨⟨Z188,Z3399,(R Z7110 u95 95),Z188⟩,⟨Z985,(R (R Z4822 u56 56) u120 120),Z985,Z985⟩,⟨(R u62 Z1528 62),Z5403,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2322 109),(R Z6250 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z350,Z3598,(R Z7315 u16 16),Z350⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z1840,(R (R Z5577 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2520 113),Z6452,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z505,Z3816,Z7442,Z505⟩,⟨Z1187,(R (R Z5124 u78 78) u124 124),Z1187,Z1187⟩,⟨Z1992,(R (R Z5734 u56 56) u120 120),Z1992,Z1992⟩,⟨(R u113 Z2726 113),Z6736,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3153 u126 126),Z6934,(R u65 Z62 65)⟩,⟨Z821,(R Z4700 u124 124),Z7784,Z821⟩,⟨Z1371,Z5298,Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6096,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,(R Z7184 u16 16),(R u65 Z232 65)⟩,⟨Z1018,Z4870,Z1018,Z1018⟩,⟨Z1587,Z5455,Z1587,Z1587⟩,⟨(R u45 Z2338 45),Z6308,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3649,(R Z7338 u16 16),(R Z378 u16 16)⟩,⟨Z1127,(R (R Z5032 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1876,(R Z5622 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z6522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3864,Z7506,(R u107 Z551 107)⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R Z5162 u78 78) u124 124),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2044,(R (R Z5803 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2808 u56 56),(R Z6775 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨Z113,(R u64 (R u62 Z3267 62) 64),Z6971,Z113⟩,⟨Z905,(R (R (R Z4764 u56 56) u78 78) u120 120),Z905,Z905⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R Z5336 u56 56) u120 120),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u43 Z2243 43),Z6154,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z285,Z3501,Z7225,Z285⟩,⟨Z1038,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5495 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,Z6356,Z2476,Z2476⟩⟩,⟨⟨Z395,Z3708,(R (R Z7370 u16 16) u95 95),Z395⟩,⟨Z1144,(R Z5061 u78 78),Z1144,Z1144⟩,⟨(R u109 Z1918 109),(R (R (R Z5647 u56 56) u120 120) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R Z6612 u95 95),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z602,Z4102,Z7569,Z602⟩,⟨Z1275,(R (R Z5191 u78 78) u124 124),Z1275,Z1275⟩,⟨Z2077,(R (R Z5843 u56 56) u120 120),Z2077,Z2077⟩,⟨Z2893,(R Z6810 u95 95),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2993 u124 124) u126 126),Z6872,(R u1 Z16 1)⟩,⟨(R Z665 u78 78),(R (R Z4454 u56 56) u120 120),Z7654,(R Z665 u78 78)⟩,⟨Z1317,Z5223,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5974,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z164,Z3373,(R Z7053 u16 16),Z164⟩,⟨Z957,Z4805,Z957,Z957⟩,⟨Z1510,(R (R Z5369 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2305 45),Z6218,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z332,Z3566,(R Z7298 u16 16),Z332⟩,⟨Z1093,Z4961,Z1093,Z1093⟩,⟨Z1782,(R (R Z5538 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3765,(R Z7415 u95 95),Z471⟩,⟨Z1164,(R Z5097 u78 78),Z1164,Z1164⟩,⟨Z1979,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1979,Z1979⟩,⟨(R u49 Z2688 49),Z6696,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3057 64),(R Z6920 u16 16),(R u65 Z34 65)⟩,⟨Z761,(R (R Z4636 u56 56) u120 120),(R Z7769 u95 95),Z761⟩,⟨(R u92 Z1344 92),Z5257,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2205,Z6016,Z2205,Z2205⟩⟩,⟨⟨Z192,Z3417,Z7140,Z192⟩,⟨Z990,(R (R Z4834 u56 56) u120 120),Z990,Z990⟩,⟨(R u62 Z1538 62),(R Z5409 u124 124),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u109 Z2326 109),(R (R Z6261 u16 16) u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z354,Z3606,(R Z7323 u16 16),Z354⟩,⟨Z1109,(R Z4999 u124 124),Z1109,Z1109⟩,⟨Z1850,(R Z5585 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z509,Z3821,Z7456,Z509⟩,⟨(R Z1196 u95 95),(R Z5131 u78 78),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1996,(R Z5740 u124 124),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R Z6748 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z3176 62),Z6941,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4712 u56 56) u120 120) u124 124),Z7789,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1385 u28 28),(R Z5304 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2230 107),Z6114,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z244,Z3463,Z7189,Z244⟩,⟨Z1022,Z4882,Z1022,Z1022⟩,⟨Z1591,Z5459,Z1591,Z1591⟩,⟨(R u109 Z2360 109),(R Z6320 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z382,Z3656,(R Z7344 u16 16),Z382⟩,⟨Z1131,(R (R Z5038 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1881,(R Z5629 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R Z7531 u95 95),(R u107 Z558 107)⟩,⟨Z1230,(R (R Z5169 u78 78) u124 124),Z1230,Z1230⟩,⟨Z2049,(R (R Z5813 u56 56) u120 120),Z2049,Z2049⟩,⟨(R Z2812 u56 56),Z6784,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z6977,(R u65 Z125 65)⟩,⟨Z920,Z4770,Z920,Z920⟩,⟨(R u92 Z1453 92),Z5341,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2248 43),Z6162,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3517,Z7233,(R Z294 u78 78)⟩,⟨Z1057,Z4929,Z1057,Z1057⟩,⟨Z1754,(R Z5500 u124 124),Z1754,Z1754⟩,⟨(R Z2484 u128 128),Z6368,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z400,Z3715,(R (R Z7374 u16 16) u95 95),Z400⟩,⟨Z1148,(R (R Z5070 u78 78) u124 124),Z1148,Z1148⟩,⟨Z1943,(R (R Z5659 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6620 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4160 u78 78),Z7576,(R u92 Z608 92)⟩,⟨Z1280,Z5201,Z1280,Z1280⟩,⟨Z2084,(R (R Z5853 u56 56) u120 120),Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z6823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2997 u126 126),Z6892,(R u65 Z21 65)⟩,⟨(R Z694 u16 16),(R (R Z4497 u56 56) u120 120),Z7658,(R Z694 u16 16)⟩,⟨Z1327,(R Z5232 u124 124),Z1327,Z1327⟩,⟨Z2176,Z5984,Z2176,Z2176⟩⟩,⟨⟨Z172,Z3380,(R Z7062 u16 16),Z172⟩,⟨Z962,(R Z4810 u124 124),Z962,Z962⟩,⟨(R Z1516 u95 95),(R (R Z5386 u56 56) u120 120),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2313 109),Z6227,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z336,Z3574,(R Z7302 u16 16),Z336⟩,⟨Z1097,Z4970,Z1097,Z1097⟩,⟨Z1807,(R Z5556 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2512 113),Z6422,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z480,Z3793,Z7425,Z480⟩,⟨Z1168,(R Z5107 u78 78),Z1168,Z1168⟩,⟨Z1984,(R (R Z5721 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6717,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 (R u45 Z3108 45) 62),(R Z6925 u16 16),(R u1 Z38 1)⟩,⟨(R Z775 u95 95),Z4676,(R Z7773 u95 95),(R Z775 u95 95)⟩,⟨(R u92 Z1348 92),(R Z5265 u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2212 43),(R Z6040 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3434,(R Z7173 u16 16),(R u1 Z200 1)⟩,⟨Z996,(R (R Z4845 u56 56) u120 120),Z996,Z996⟩,⟨(R u96 Z1547 96),(R Z5416 u124 124),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2330 45),(R Z6276 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z360,Z3613,(R Z7328 u16 16),Z360⟩,⟨Z1113,(R Z5009 u124 124),Z1113,Z1113⟩,⟨Z1858,(R Z5595 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3847,(R Z7464 u95 95),(R u43 Z519 43)⟩,⟨Z1201,(R (R Z5135 u78 78) u124 124),Z1201,Z1201⟩,⟨Z2018,(R (R (R Z5747 u56 56) u120 120) u124 124),Z2018,Z2018⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6764 u16 16),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3220 64),Z6950,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4737,Z7828,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1394 92),(R Z5311 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2235 107),Z6124,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z263,Z3488,Z7197,Z263⟩,⟨(R u92 Z1026 92),(R (R Z4894 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z5473,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6332,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z386,Z3677,(R Z7351 u16 16),Z386⟩,⟨Z1136,(R (R Z5047 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1885,(R Z5635 u124 124),Z1885,Z1885⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3881,Z7535,(R (R Z588 u16 16) u28 28)⟩,⟨(R u96 Z1238 96),(R Z5178 u78 78),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2054,Z5823,Z2054,Z2054⟩,⟨Z2831,Z6790,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7001 u95 95),(R u65 Z130 65)⟩,⟨Z925,(R Z4781 u124 124),Z925,Z925⟩,⟨Z1467,(R (R Z5348 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2252 43),Z6176,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z298 u78 78),Z3524,Z7246,(R Z298 u78 78)⟩,⟨Z1067,(R Z4934 u124 124),Z1067,Z1067⟩,⟨Z1769,(R Z5507 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z406,Z3721,(R Z7393 u16 16),Z406⟩,⟨Z1152,(R Z5080 u78 78),Z1152,Z1152⟩,⟨Z1959,Z5682,Z1959,Z1959⟩,⟨(R Z2649 u56 56),Z6634,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z613,(R (R (R Z4176 u56 56) u78 78) u120 120),Z7599,Z613⟩,⟨Z1299,(R Z5205 u124 124),Z1299,Z1299⟩,⟨Z2093,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2093,Z2093⟩,⟨Z2942,(R Z6848 u95 95),Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z2959 62),Z6853,(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R (R Z4356 u56 56) u120 120),Z7623,(R u45 Z628 45)⟩,⟨Z1306,Z5213,Z1306,Z1306⟩,⟨(R Z2101 u120 120),Z5958,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z151,Z3328,Z7006,Z151⟩,⟨Z930,Z4791,Z930,Z930⟩,⟨Z1490,Z5358,Z1490,Z1490⟩,⟨(R u107 Z2275 107),Z6190,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z310,Z3547,(R Z7270 u95 95),Z310⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨Z1775,Z5520,Z1775,Z1775⟩,⟨(R u49 Z2497 49),Z6390,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,Z7405,(R u65 Z440 65)⟩,⟨Z1157,(R Z5087 u78 78),Z1157,Z1157⟩,⟨Z1967,(R Z5690 u124 124),Z1967,Z1967⟩,⟨(R (R Z2676 u120 120) u124 124),Z6648,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u43 Z3015 43),Z6908,(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4536,(R Z7697 u95 95),(R Z746 u16 16)⟩,⟨(R u92 Z1335 92),(R (R Z5243 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2197,(R Z5998 u95 95),Z2197,Z2197⟩⟩,⟨⟨Z183,Z3393,Z7093,Z183⟩,⟨Z981,Z4817,Z981,Z981⟩,⟨Z1525,(R Z5394 u124 124),Z1525,Z1525⟩,⟨(R u109 Z2319 109),(R Z6240 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z347,Z3591,(R Z7309 u16 16),Z347⟩,⟨Z1102,(R (R Z4987 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1833,Z5571,Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z495,Z3810,Z7435,Z495⟩,⟨Z1181,(R Z5119 u78 78),Z1181,Z1181⟩,⟨Z1989,(R Z5729 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2719 113),Z6727,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3147 109),(R Z6930 u16 16),(R u1 Z43 1)⟩,⟨Z812,(R Z4697 u124 124),Z7780,Z812⟩,⟨Z1353,(R (R Z5288 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u43 Z2223 43),Z6066,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,(R Z7179 u16 16),(R u65 Z226 65)⟩,⟨Z1008,(R (R Z4855 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1584,(R (R Z5439 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6298,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z372,Z3637,(R (R Z7335 u16 16) u95 95),Z372⟩,⟨Z1124,(R Z5026 u124 124),Z1124,Z1124⟩,⟨Z1869,Z5617,Z1869,Z1869⟩,⟨(R u113 Z2549 113),Z6510,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3860,Z7492,(R u107 Z545 107)⟩,⟨(R Z1222 u32 32),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2038,(R Z5793 u124 124),Z2038,Z2038⟩,⟨Z2787,(R (R Z6771 u16 16) u95 95),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3262 u95 95) u128 128),(R Z6963 u95 95),(R u1 Z91 1)⟩,⟨Z894,Z4750,Z894,Z894⟩,⟨(R u92 Z1441 92),Z5332,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2240 107),(R Z6140 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z273,Z3496,Z7215,Z273⟩,⟨Z1031,(R Z4904 u78 78),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5487,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6344,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z392,Z3688,(R Z7366 u16 16),Z392⟩,⟨Z1141,(R Z5055 u124 124),Z1141,Z1141⟩,⟨Z1890,(R (R Z5643 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z596,Z4070,Z7558,Z596⟩,⟨Z1255,(R Z5186 u78 78),Z1255,Z1255⟩,⟨Z2067,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2067,Z2067⟩,⟨(R Z2837 u120 120),Z6803,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z2965 62),Z6869,(R u1 Z9 1)⟩,⟨(R u109 Z660 109),Z4446,Z7641,(R u109 Z660 109)⟩,⟨Z1314,(R (R Z5218 u56 56) u120 120),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z160,Z3357,Z7027,Z160⟩,⟨Z934,Z4798,Z934,Z934⟩,⟨Z1499,Z5364,Z1499,Z1499⟩,⟨(R u45 Z2299 45),Z6206,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z329,Z3555,(R Z7294 u16 16),Z329⟩,⟨Z1089,(R Z4949 u124 124),Z1089,Z1089⟩,⟨Z1779,Z5531,Z1779,Z1779⟩,⟨(R u49 Z2505 49),Z6402,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3760,Z7411,Z459⟩,⟨Z1161,(R Z5093 u78 78),Z1161,Z1161⟩,⟨Z1973,(R (R Z5698 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2680 u120 120) u124 124),Z6684,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3044 107),(R Z6917 u16 16),(R u65 Z30 65)⟩,⟨Z750,Z4600,(R Z7708 u95 95),Z750⟩,⟨Z1341,Z5249,Z1341,Z1341⟩,⟨Z2202,Z6010,Z2202,Z2202⟩⟩,⟨⟨Z189,Z3401,(R Z7137 u95 95),Z189⟩,⟨Z986,(R Z4823 u124 124),Z986,Z986⟩,⟨(R u62 Z1529 62),(R (R Z5404 u56 56) u120 120),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u109 Z2323 109),(R Z6252 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z351,Z3601,(R Z7317 u16 16),Z351⟩,⟨Z1106,Z4996,Z1106,Z1106⟩,⟨Z1841,(R Z5578 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2521 113),Z6458,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3817,(R Z7453 u95 95),(R Z506 u78 78)⟩,⟨Z1190,(R Z5126 u78 78),Z1190,Z1190⟩,⟨Z1993,(R Z5735 u124 124),Z1993,Z1993⟩,⟨Z2734,Z6739,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u62 Z3169 62) 64),Z6935,(R u65 Z63 65)⟩,⟨(R u96 Z822 96),Z4706,Z7785,(R u96 Z822 96)⟩,⟨Z1378,(R (R Z5299 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u107 Z2227 107),Z6102,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,(R Z7185 u16 16),(R u65 Z233 65)⟩,⟨Z1019,(R (R Z4872 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1588,Z5456,Z1588,Z1588⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6314,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z379 u16 16),Z3652,(R Z7339 u16 16),(R Z379 u16 16)⟩,⟨Z1128,(R Z5033 u124 124),Z1128,Z1128⟩,⟨Z1877,Z5626,Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z6526,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3866,Z7507,(R u107 Z554 107)⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5164 u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2046,(R (R Z5807 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2809 u56 56),(R Z6777 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3270 64),Z6973,(R u65 Z115 65)⟩,⟨Z906,(R (R Z4765 u78 78) u124 124),Z906,Z906⟩,⟨(R u92 Z1447 92),(R Z5337 u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2244 43),Z6156,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z286,Z3503,Z7227,Z286⟩,⟨Z1042,(R (R Z4918 u78 78) u124 124),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5496 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,Z6358,Z2479,Z2479⟩⟩,⟨⟨Z396,Z3710,(R (R Z7371 u16 16) u95 95),Z396⟩,⟨Z1145,(R Z5067 u78 78),Z1145,Z1145⟩,⟨(R u109 Z1925 109),(R (R Z5649 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R Z6614 u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u92 Z603 92),Z4104,(R Z7570 u95 95),(R u92 Z603 92)⟩,⟨Z1276,Z5194,Z1276,Z1276⟩,⟨Z2079,(R Z5844 u124 124),Z2079,Z2079⟩,⟨(R u49 Z2902 49),Z6812,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2994 u124 124) u126 126),Z6875,(R u1 Z18 1)⟩,⟨Z688,(R Z4458 u124 124),Z7655,Z688⟩,⟨Z1324,Z5224,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5976,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z165,Z3375,(R Z7056 u16 16),Z165⟩,⟨Z958,Z4806,Z958,Z958⟩,⟨(R Z1513 u95 95),(R Z5370 u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2310 45),Z6220,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z333,Z3569,(R (R Z7299 u16 16) u95 95),Z333⟩,⟨Z1094,(R (R Z4962 u56 56) u120 120),Z1094,Z1094⟩,⟨Z1784,(R Z5539 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z472,Z3767,Z7419,Z472⟩,⟨Z1165,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨Z1981,(R (R Z5704 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z6702,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3063 64),(R Z6921 u16 16),Z35⟩,⟨Z772,(R Z4640 u124 124),(R Z7770 u95 95),Z772⟩,⟨(R u92 Z1345 92),Z5262,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2206,Z6018,Z2206,Z2206⟩⟩,⟨⟨Z193,Z3418,Z7141,Z193⟩,⟨Z992,(R Z4835 u124 124),Z992,Z992⟩,⟨(R u62 Z1539 62),Z5411,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u109 Z2327 109),(R (R Z6262 u16 16) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z356,Z3608,(R (R Z7324 u16 16) u95 95),Z356⟩,⟨Z1110,Z5001,Z1110,Z1110⟩,⟨Z1852,Z5587,Z1852,Z1852⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3823,Z7457,(R Z510 u78 78)⟩,⟨(R Z1198 u95 95),(R Z5132 u78 78),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2003,(R (R Z5743 u56 56) u120 120),Z2003,Z2003⟩,⟨Z2770,Z6755,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 Z3183 62),Z6942,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4720 u56 56) u120 120),Z7791,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1388 92),Z5306,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2232 107),Z6116,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z247,Z3464,Z7190,Z247⟩,⟨(R u92 Z1023 92),(R (R Z4885 u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1592,(R (R Z5460 u56 56) u120 120),Z1592,Z1592⟩,⟨(R (R Z2381 u78 78) u126 126),Z6322,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z383,Z3671,(R (R Z7345 u16 16) u95 95),Z383⟩,⟨Z1132,Z5042,Z1132,Z1132⟩,⟨Z1882,Z5631,Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z565,Z3876,Z7532,Z565⟩,⟨(R u96 Z1232 96),(R Z5171 u78 78),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2050,(R Z5815 u124 124),Z2050,Z2050⟩,⟨Z2827,Z6787,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z6978,(R u65 Z126 65)⟩,⟨Z921,Z4772,Z921,Z921⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5344,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u43 Z2249 43),(R Z6170 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3519,Z7234,(R Z295 u78 78)⟩,⟨Z1063,Z4931,Z1063,Z1063⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R Z2485 u128 128),(R Z6370 u95 95),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z402,Z3716,(R (R Z7375 u16 16) u95 95),Z402⟩,⟨Z1149,(R Z5072 u78 78),Z1149,Z1149⟩,⟨Z1949,(R Z5660 u124 124),Z1949,Z1949⟩,⟨Z2626,(R Z6622 u95 95),Z2626,Z2626⟩⟩,⟨⟨Z609,(R Z4168 u78 78),Z7584,Z609⟩,⟨Z1281,Z5202,Z1281,Z1281⟩,⟨Z2086,(R Z5854 u124 124),Z2086,Z2086⟩,⟨(R u113 Z2930 113),Z6824,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2998 u124 124) u126 126),(R Z6901 u16 16),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),(R (R Z4498 u56 56) u120 120),(R Z7663 u95 95),(R Z695 u16 16)⟩,⟨(R Z1328 u28 28),Z5234,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2177,Z5986,Z2177,Z2177⟩⟩,⟨⟨Z176,Z3382,(R Z7066 u16 16),Z176⟩,⟨Z967,Z4812,Z967,Z967⟩,⟨Z1517,(R Z5387 u124 124),Z1517,Z1517⟩,⟨(R u109 Z2314 109),Z6228,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z340,Z3575,(R Z7303 u16 16),Z340⟩,⟨Z1098,Z4974,Z1098,Z1098⟩,⟨(R u107 Z1815 107),(R (R Z5562 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z483,Z3794,(R Z7426 u95 95),Z483⟩,⟨Z1175,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1175,Z1175⟩,⟨Z1985,(R Z5722 u124 124),Z1985,Z1985⟩,⟨(R u113 Z2712 113),Z6719,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u45 Z3115 45) 62),(R Z6926 u16 16),(R u1 Z39 1)⟩,⟨(R Z776 u95 95),(R (R Z4680 u56 56) u120 120),Z7776,(R Z776 u95 95)⟩,⟨(R u92 Z1349 92),Z5267,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2213 43),Z6044,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3436,(R Z7174 u16 16),(R u1 Z206 1)⟩,⟨Z999,(R Z4846 u124 124),Z999,Z999⟩,⟨Z1550,Z5424,Z1550,Z1550⟩,⟨(R u45 Z2331 45),(R Z6280 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z363,Z3620,(R Z7329 u16 16),Z363⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6498,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3848,Z7479,(R u43 Z522 43)⟩,⟨Z1202,(R Z5137 u78 78),Z1202,Z1202⟩,⟨Z2020,(R (R Z5749 u56 56) u120 120),Z2020,Z2020⟩,⟨(R Z2783 u120 120),(R Z6765 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3248,Z6954,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4740,Z7844,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1395 92),(R (R Z5323 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2236 107),Z6126,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z267,Z3489,Z7198,Z267⟩,⟨Z1027,(R Z4895 u124 124),Z1027,Z1027⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (R Z5477 u56 56) u120 120),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6334,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z388,Z3679,(R (R Z7362 u16 16) u95 95),Z388⟩,⟨Z1137,(R Z5048 u124 124),Z1137,Z1137⟩,⟨Z1886,Z5637,Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6587,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z589 u28 28),Z4016,Z7536,(R Z589 u28 28)⟩,⟨(R u96 Z1241 96),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2056,(R (R Z5824 u56 56) u120 120),Z2056,Z2056⟩,⟨Z2833,Z6794,Z2833,Z2833⟩⟩⟩,⟨⟨⟨Z139,Z3324,Z7002,Z139⟩,⟨Z926,Z4783,Z926,Z926⟩,⟨Z1468,(R Z5349 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2269 107),Z6178,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3525,(R Z7257 u95 95),(R Z299 u78 78)⟩,⟨Z1068,Z4936,Z1068,Z1068⟩,⟨Z1770,Z5510,Z1770,Z1770⟩,⟨(R u49 Z2492 49),Z6382,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7398,(R u1 Z414 1)⟩,⟨Z1153,(R Z5082 u78 78),Z1153,Z1153⟩,⟨Z1962,(R (R Z5683 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2650 u56 56),Z6638,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z618,Z4202,Z7600,Z618⟩,⟨Z1301,Z5207,Z1301,Z1301⟩,⟨(R Z2096 u120 120),(R (R Z5865 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2960,Z6854,(R u1 Z5 1)⟩,⟨(R u45 Z634 45),(R (R Z4408 u56 56) u120 120),Z7628,(R u45 Z634 45)⟩,⟨Z1307,Z5214,Z1307,Z1307⟩,⟨Z2102,Z5960,Z2102,Z2102⟩⟩,⟨⟨Z152,Z3339,Z7007,Z152⟩,⟨Z931,Z4793,Z931,Z931⟩,⟨Z1491,(R (R Z5359 u56 56) u120 120),Z1491,Z1491⟩,⟨(R u107 Z2277 107),Z6198,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z320,Z3550,Z7276,Z320⟩,⟨Z1077,Z4946,Z1077,Z1077⟩,⟨Z1776,Z5521,Z1776,Z1776⟩,⟨(R u49 Z2499 49),Z6392,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7406,(R u65 Z446 65)⟩,⟨Z1158,(R Z5089 u78 78),Z1158,Z1158⟩,⟨Z1968,Z5693,Z1968,Z1968⟩,⟨(R Z2677 u120 120),Z6674,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u43 Z3018 43),Z6911,(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R (R Z4540 u56 56) u120 120),Z7699,(R Z747 u16 16)⟩,⟨(R u92 Z1336 92),(R Z5244 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2199,Z6002,Z2199,Z2199⟩⟩,⟨⟨Z185,Z3394,Z7098,Z185⟩,⟨Z983,Z4819,Z983,Z983⟩,⟨(R u62 Z1526 62),(R Z5400 u124 124),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u109 Z2320 109),(R Z6242 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z348,Z3593,(R Z7311 u16 16),Z348⟩,⟨Z1103,(R Z4988 u124 124),Z1103,Z1103⟩,⟨Z1837,(R (R Z5573 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z3811,Z7439,Z500⟩,⟨Z1184,(R Z5122 u78 78),Z1184,Z1184⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R Z6732 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3150 109),Z6932,(R u1 Z44 1)⟩,⟨(R u96 Z813 96),(R Z4698 u124 124),Z7782,(R u96 Z813 96)⟩,⟨Z1358,(R Z5289 u124 124),Z1358,Z1358⟩,⟨(R u43 Z2224 43),Z6084,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3454,(R (R Z7180 u16 16) u95 95),(R u65 Z227 65)⟩,⟨Z1016,(R Z4856 u124 124),Z1016,Z1016⟩,⟨Z1585,(R Z5440 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2336 45),Z6304,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3639,(R Z7336 u16 16),(R Z375 u16 16)⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨Z1870,Z5619,Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3861,Z7503,(R u107 Z547 107)⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5145 u78 78) u124 124),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2041,(R (R Z5798 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2801,(R Z6773 u16 16),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3263 u95 95),Z6967,(R u1 Z100 1)⟩,⟨Z898,(R Z4752 u78 78),Z898,Z898⟩,⟨(R u92 Z1442 92),Z5333,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2241 107),Z6150,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z276,Z3498,Z7218,Z276⟩,⟨(R u92 Z1032 92),(R Z4909 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z6350,Z2435,Z2435⟩⟩,⟨⟨Z393,Z3691,(R Z7367 u16 16),Z393⟩,⟨Z1142,(R Z5057 u78 78),Z1142,Z1142⟩,⟨(R u45 Z1892 45),(R Z5644 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6596,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u92 Z597 92),Z4074,Z7559,(R u92 Z597 92)⟩,⟨Z1261,(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),Z1261,Z1261⟩,⟨(R Z2072 u56 56),(R (R Z5834 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2838 u120 120),Z6806,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2970,Z6870,(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z4448,(R Z7652 u95 95),(R u109 Z663 109)⟩,⟨Z1315,(R Z5219 u124 124),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5970,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z161,Z3359,Z7032,Z161⟩,⟨Z936,Z4799,Z936,Z936⟩,⟨Z1500,Z5367,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6214,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z330,Z3557,(R Z7295 u16 16),Z330⟩,⟨Z1090,Z4951,Z1090,Z1090⟩,⟨Z1780,Z5535,Z1780,Z1780⟩,⟨(R u113 Z2506 113),Z6404,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z460,Z3763,Z7412,Z460⟩,⟨Z1162,(R Z5094 u78 78),Z1162,Z1162⟩,⟨Z1975,(R Z5699 u124 124),Z1975,Z1975⟩,⟨Z2681,Z6692,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3045 107),(R Z6918 u16 16),(R u65 Z31 65)⟩,⟨Z752,Z4604,Z7716,Z752⟩,⟨Z1342,(R (R Z5254 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2203,Z6012,Z2203,Z2203⟩⟩,⟨⟨Z190,Z3412,Z7138,Z190⟩,⟨Z988,Z4825,Z988,Z988⟩,⟨Z1536,Z5407,Z1536,Z1536⟩,⟨(R u109 Z2324 109),(R Z6257 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z352,Z3602,(R Z7320 u16 16),Z352⟩,⟨Z1107,Z4997,Z1107,Z1107⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨Z2522,Z6460,Z2522,Z2522⟩⟩,⟨⟨(R Z507 u78 78),Z3818,Z7454,(R Z507 u78 78)⟩,⟨Z1193,(R Z5127 u78 78),Z1193,Z1193⟩,⟨Z1994,Z5738,Z1994,Z1994⟩,⟨Z2744,(R Z6740 u95 95),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R u62 Z3171 62) 64),Z6937,(R u65 Z64 65)⟩,⟨(R u96 Z823 96),Z4708,Z7787,(R u96 Z823 96)⟩,⟨(R Z1383 u28 28),(R Z5300 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),Z6110,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,(R Z7186 u16 16),(R u65 Z237 65)⟩,⟨(R u92 Z1020 92),(R Z4873 u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1589,Z5457,Z1589,Z1589⟩,⟨(R u109 Z2356 109),Z6316,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z380,Z3653,(R Z7340 u16 16),Z380⟩,⟨Z1129,Z5035,Z1129,Z1129⟩,⟨Z1879,Z5627,Z1879,Z1879⟩,⟨(R u113 Z2554 113),(R Z6570 u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3868,Z7510,(R u107 Z556 107)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5167 u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2047,(R Z5808 u124 124),Z2047,Z2047⟩,⟨(R Z2810 u56 56),Z6779,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R u62 Z3276 62) 64),(R Z6974 u95 95),(R u65 Z116 65)⟩,⟨Z907,(R Z4767 u78 78),Z907,Z907⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5339,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u43 Z2245 43),Z6158,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z289,Z3505,Z7229,Z289⟩,⟨Z1044,Z4921,Z1044,Z1044⟩,⟨Z1731,Z5498,Z1731,Z1731⟩,⟨(R Z2482 u128 128),Z6360,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z397,Z3712,(R (R Z7372 u16 16) u95 95),Z397⟩,⟨Z1146,(R Z5068 u78 78),Z1146,Z1146⟩,⟨(R u109 Z1931 109),(R Z5651 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),(R Z6616 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4106 u56 56) u120 120),Z7573,(R u92 Z605 92)⟩,⟨Z1278,Z5196,Z1278,Z1278⟩,⟨Z2080,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2080,Z2080⟩,⟨(R u113 Z2921 113),Z6820,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2995 u124 124) u126 126),Z6879,(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4494,Z7656,(R Z692 u16 16)⟩,⟨Z1325,Z5230,Z1325,Z1325⟩,⟨Z2155,Z5978,Z2155,Z2155⟩⟩,⟨⟨Z166,Z3376,(R Z7059 u16 16),Z166⟩,⟨Z959,Z4808,Z959,Z959⟩,⟨(R Z1514 u95 95),Z5372,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2311 45),Z6222,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z334,Z3570,(R Z7300 u16 16),Z334⟩,⟨Z1095,(R Z4963 u124 124),Z1095,Z1095⟩,⟨(R u43 Z1789 43),Z5541,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R Z6418 u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z475,Z3769,Z7421,Z475⟩,⟨Z1166,(R (R Z5099 u78 78) u124 124),Z1166,Z1166⟩,⟨Z1982,(R Z5706 u124 124),Z1982,Z1982⟩,⟨(R u49 Z2699 49),(R Z6715 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3076 u28 28),(R Z6923 u16 16),(R u1 Z36 1)⟩,⟨(R Z773 u95 95),Z4648,(R Z7771 u95 95),(R Z773 u95 95)⟩,⟨(R u92 Z1346 92),Z5263,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2210 43),Z6022,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z194,Z3432,Z7142,Z194⟩,⟨Z993,Z4837,Z993,Z993⟩,⟨(R Z1540 u32 32),(R (R (R Z5412 u56 56) u120 120) u124 124),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2328 109),(R Z6266 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z357,Z3609,(R Z7325 u16 16),Z357⟩,⟨Z1111,Z5003,Z1111,Z1111⟩,⟨Z1853,Z5593,Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3825,Z7458,(R Z511 u78 78)⟩,⟨(R Z1199 u95 95),(R Z5133 u78 78),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2006,(R Z5744 u124 124),Z2006,Z2006⟩,⟨Z2779,Z6758,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3211,Z6944,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4726 u124 124),Z7792,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1389 92),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z261,Z3465,Z7191,Z261⟩,⟨(R u92 Z1024 92),(R (R Z4890 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1594 u32 32),(R Z5461 u124 124),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6326,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z384,Z3672,(R Z7348 u16 16),Z384⟩,⟨Z1133,(R (R Z5043 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1883,Z5633,Z1883,Z1883⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3878,Z7533,(R (R Z586 u16 16) u28 28)⟩,⟨Z1233,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1233,Z1233⟩,⟨Z2051,(R (R Z5819 u56 56) u120 120),Z2051,Z2051⟩,⟨Z2828,Z6788,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z6980,(R u65 Z127 65)⟩,⟨Z922,Z4773,Z922,Z922⟩,⟨(R (R u92 Z1463 92) u124 124),Z5346,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2250 43),(R Z6172 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z296,Z3521,Z7236,Z296⟩,⟨Z1064,Z4932,Z1064,Z1064⟩,⟨Z1756,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1756,Z1756⟩,⟨(R Z2486 u128 128),(R Z6372 u95 95),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z404,Z3718,(R Z7381 u16 16),Z404⟩,⟨Z1150,(R Z5074 u78 78),Z1150,Z1150⟩,⟨Z1955,Z5662,Z1955,Z1955⟩,⟨Z2628,(R Z6624 u95 95),Z2628,Z2628⟩⟩,⟨⟨(R u92 Z610 92),(R Z4170 u78 78),(R Z7597 u95 95),(R u92 Z610 92)⟩,⟨Z1286,Z5203,Z1286,Z1286⟩,⟨Z2088,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2088,Z2088⟩,⟨(R u113 Z2934 113),Z6825,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2999,Z6902,(R u65 Z23 65)⟩,⟨Z696,(R (R Z4499 u56 56) u120 120),Z7669,Z696⟩,⟨(R Z1330 u28 28),Z5235,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2178,Z5988,Z2178,Z2178⟩⟩,⟨⟨Z178,Z3384,Z7073,Z178⟩,⟨Z969,Z4813,Z969,Z969⟩,⟨(R Z1518 u95 95),Z5391,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2315 109),(R Z6234 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z343,Z3578,(R Z7305 u16 16),Z343⟩,⟨Z1099,(R (R Z4975 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u107 Z1818 107),Z5565,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z484,Z3795,Z7429,Z484⟩,⟨Z1177,(R (R Z5112 u78 78) u124 124),Z1177,Z1177⟩,⟨Z1986,Z5724,Z1986,Z1986⟩,⟨(R u113 Z2713 113),Z6722,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3121 45),(R Z6927 u16 16),(R u1 Z40 1)⟩,⟨Z808,Z4692,Z7777,Z808⟩,⟨Z1350,(R (R Z5281 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u43 Z2214 43),Z6048,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3437,(R Z7175 u16 16),(R u1 Z213 1)⟩,⟨Z1001,Z4848,Z1001,Z1001⟩,⟨(R u96 Z1556 96),(R (R Z5427 u56 56) u120 120),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6287 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z365,Z3632,(R Z7330 u16 16),Z365⟩,⟨Z1115,Z5023,Z1115,Z1115⟩,⟨Z1862,(R (R Z5604 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6502 u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3854,Z7480,(R u43 Z531 43)⟩,⟨Z1204,(R Z5140 u78 78),Z1204,Z1204⟩,⟨Z2021,(R Z5751 u124 124),Z2021,Z2021⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6766 u16 16),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z87,(R Z3258 u128 128),Z6959,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4745,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1401,Z5328,Z1401,Z1401⟩,⟨(R u107 Z2237 107),Z6134,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z268,Z3491,Z7200,Z268⟩,⟨Z1028,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1028,Z1028⟩,⟨(R u96 Z1665 96),(R Z5478 u124 124),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6336,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z389,Z3680,(R Z7363 u16 16),Z389⟩,⟨Z1138,Z5050,Z1138,Z1138⟩,⟨Z1887,Z5638,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4032,Z7537,(R (R Z590 u16 16) u28 28)⟩,⟨(R u96 Z1244 96),(R (R Z5180 u78 78) u124 124),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2058,(R Z5825 u124 124),Z2058,Z2058⟩,⟨(R Z2834 u120 120),Z6797,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3325,Z7003,Z141⟩,⟨Z927,Z4785,Z927,Z927⟩,⟨Z1471,Z5351,Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z6180,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z300,Z3531,Z7259,Z300⟩,⟨Z1070,Z4938,Z1070,Z1070⟩,⟨Z1771,Z5515,Z1771,Z1771⟩,⟨(R u49 Z2493 49),Z6384,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z429,Z3735,Z7399,Z429⟩,⟨Z1154,(R Z5083 u78 78),Z1154,Z1154⟩,⟨Z1964,(R Z5684 u124 124),Z1964,Z1964⟩,⟨(R Z2651 u56 56),Z6640,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4234,Z7601,(R u45 Z622 45)⟩,⟨Z1302,Z5209,Z1302,Z1302⟩,⟨(R Z2098 u120 120),(R Z5867 u124 124),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 Z2953 62),Z6850,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2962,(R Z6857 u95 95),(R u1 Z7 1)⟩,⟨(R u109 Z657 109),Z4436,Z7634,(R u109 Z657 109)⟩,⟨Z1312,Z5215,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5962,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z158,Z3345,(R Z7012 u95 95),Z158⟩,⟨Z932,(R (R Z4795 u56 56) u120 120),Z932,Z932⟩,⟨Z1497,(R Z5360 u124 124),Z1497,Z1497⟩,⟨(R Z2294 u124 124),(R Z6202 u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z323,Z3551,Z7285,Z323⟩,⟨Z1082,Z4947,Z1082,Z1082⟩,⟨Z1777,Z5525,Z1777,Z1777⟩,⟨(R u49 Z2500 49),Z6394,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3758,Z7408,(R u65 Z449 65)⟩,⟨Z1159,(R Z5090 u78 78),Z1159,Z1159⟩,⟨Z1969,(R (R Z5694 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2678 u124 124),Z6676,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3037 107),Z6913,(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R Z4542 u124 124),Z7701,(R Z748 u16 16)⟩,⟨(R u92 Z1337 92),Z5246,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2200,Z6006,Z2200,Z2200⟩⟩,⟨⟨Z186,Z3395,Z7109,Z186⟩,⟨Z984,Z4821,Z984,Z984⟩,⟨Z1527,Z5402,Z1527,Z1527⟩,⟨(R u109 Z2321 109),(R Z6248 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z349,Z3595,(R (R Z7312 u16 16) u95 95),Z349⟩,⟨Z1104,Z4990,Z1104,Z1104⟩,⟨Z1838,(R Z5574 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,Z3813,Z7440,Z501⟩,⟨Z1186,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1186,Z1186⟩,⟨Z1991,Z5733,Z1991,Z1991⟩,⟨(R u113 Z2725 113),Z6735,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3151 109),Z6933,(R u1 Z45 1)⟩,⟨(R u96 Z820 96),(R Z4699 u124 124),Z7783,(R u96 Z820 96)⟩,⟨Z1360,(R Z5295 u124 124),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6088,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3455,(R Z7183 u16 16),(R u65 Z231 65)⟩,⟨(R u92 Z1017 92),Z4858,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1586,Z5442,Z1586,Z1586⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6306,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z377 u16 16),Z3641,(R Z7337 u16 16),(R Z377 u16 16)⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨Z1875,(R (R Z5621 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3863,(R Z7504 u95 95),(R u107 Z548 107)⟩,⟨(R Z1224 u56 56),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2043,(R Z5799 u124 124),Z2043,Z2043⟩,⟨Z2807,(R Z6774 u16 16),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 (R u62 Z3265 62) 64),Z6969,(R u1 Z101 1)⟩,⟨Z904,(R Z4757 u78 78),Z904,Z904⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5335,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨Z2242,Z6152,Z2242,Z2242⟩⟩,⟨⟨Z277,Z3500,Z7223,Z277⟩,⟨(R u92 Z1035 92),(R Z4916 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5491 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6352,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z394,Z3707,(R Z7368 u16 16),Z394⟩,⟨Z1143,(R Z5058 u78 78),Z1143,Z1143⟩,⟨(R u45 Z1904 45),Z5646,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),(R Z6610 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u92 Z599 92),Z4088,Z7567,(R u92 Z599 92)⟩,⟨Z1270,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1270,Z1270⟩,⟨Z2076,(R (R Z5839 u56 56) u120 120),Z2076,Z2076⟩,⟨Z2839,Z6809,Z2839,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2992,Z6871,(R u1 Z14 1)⟩,⟨(R u109 Z664 109),Z4452,Z7653,(R u109 Z664 109)⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z162,Z3372,Z7051,Z162⟩,⟨Z941,Z4804,Z941,Z941⟩,⟨Z1501,Z5368,Z1501,Z1501⟩,⟨(R u45 Z2301 45),Z6216,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z331,Z3559,(R Z7296 u16 16),Z331⟩,⟨Z1091,Z4957,Z1091,Z1091⟩,⟨Z1781,Z5537,Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z463,Z3764,Z7414,Z463⟩,⟨Z1163,(R Z5096 u78 78),Z1163,Z1163⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3047 u124 124),(R Z6919 u16 16),(R u65 Z32 65)⟩,⟨Z755,(R (R Z4608 u56 56) u120 120),Z7728,Z755⟩,⟨Z1343,(R Z5255 u124 124),Z1343,Z1343⟩,⟨Z2204,Z6014,Z2204,Z2204⟩⟩,⟨⟨Z191,Z3415,Z7139,Z191⟩,⟨Z989,Z4827,Z989,Z989⟩,⟨(R u62 Z1537 62),(R (R Z5408 u56 56) u120 120),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u109 Z2325 109),(R Z6259 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z353,Z3603,(R Z7321 u16 16),Z353⟩,⟨Z1108,(R (R Z4998 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1849,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z6464 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3820,Z7455,(R Z508 u78 78)⟩,⟨(R Z1195 u95 95),(R Z5130 u78 78),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1995,(R (R Z5739 u56 56) u120 120),Z1995,Z1995⟩,⟨(R u62 Z2754 62),Z6742,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u62 Z3173 62) 64),(R Z6938 u95 95),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4710 u56 56) u120 120) u124 124),Z7788,(R Z825 u78 78)⟩,⟨(R Z1384 u28 28),(R (R Z5303 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2229 107),Z6112,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3462,Z7188,(R u65 Z239 65)⟩,⟨Z1021,(R (R Z4879 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1590,Z5458,Z1590,Z1590⟩,⟨(R u109 Z2357 109),(R Z6318 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z381,Z3654,(R Z7341 u16 16),Z381⟩,⟨Z1130,Z5037,Z1130,Z1130⟩,⟨Z1880,(R (R Z5628 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R Z6572 u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3874,Z7517,(R u107 Z557 107)⟩,⟨(R u96 Z1229 96),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2048,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2048,Z2048⟩,⟨(R Z2811 u56 56),Z6781,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z6975,(R u65 Z117 65)⟩,⟨Z908,Z4769,Z908,Z908⟩,⟨(R u96 (R u92 Z1451 92) 96),Z5340,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u43 Z2246 43),Z6160,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z292,Z3506,Z7232,Z292⟩,⟨Z1045,Z4926,Z1045,Z1045⟩,⟨Z1742,(R (R Z5499 u56 56) u120 120),Z1742,Z1742⟩,⟨Z2483,Z6366,Z2483,Z2483⟩⟩,⟨⟨Z398,Z3713,(R (R Z7373 u16 16) u95 95),Z398⟩,⟨Z1147,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1147,Z1147⟩,⟨Z1939,Z5654,Z1939,Z1939⟩,⟨(R u113 Z2616 113),(R Z6618 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4108 u56 56) u120 120),Z7574,(R u92 Z607 92)⟩,⟨Z1279,Z5197,Z1279,Z1279⟩,⟨Z2082,(R (R Z5849 u56 56) u120 120),Z2082,Z2082⟩,⟨(R u113 Z2924 113),(R Z6821 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2996 u124 124),(R Z6885 u16 16),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4496,Z7657,(R Z693 u16 16)⟩,⟨Z1326,(R (R Z5231 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2175,Z5980,Z2175,Z2175⟩⟩,⟨⟨Z167,Z3378,(R (R Z7060 u16 16) u95 95),Z167⟩,⟨Z960,(R (R Z4809 u56 56) u120 120),Z960,Z960⟩,⟨(R Z1515 u95 95),Z5384,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2312 45),Z6226,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z335,Z3572,(R Z7301 u16 16),Z335⟩,⟨Z1096,Z4968,Z1096,Z1096⟩,⟨(R u43 Z1793 43),(R (R Z5555 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2511 113),(R Z6420 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,Z3773,Z7423,Z478⟩,⟨Z1167,(R Z5101 u78 78),Z1167,Z1167⟩,⟨Z1983,Z5720,Z1983,Z1983⟩,⟨(R u49 Z2700 49),Z6716,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,(R (R Z6924 u16 16) u95 95),(R u1 Z37 1)⟩,⟨(R Z774 u95 95),(R (R Z4660 u56 56) u120 120),(R Z7772 u95 95),(R Z774 u95 95)⟩,⟨(R u92 Z1347 92),(R (R Z5264 u56 56) u120 120),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2211 43),Z6024,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3433,Z7143,(R u1 Z195 1)⟩,⟨Z995,Z4838,Z995,Z995⟩,⟨(R u96 Z1546 96),(R (R Z5414 u56 56) u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R Z6274 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z359,Z3610,(R Z7327 u16 16),Z359⟩,⟨Z1112,(R (R Z5008 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1856,(R (R Z5594 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6484,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z512,Z3830,Z7459,Z512⟩,⟨(R Z1200 u95 95),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨(R (R Z2781 u120 120) u126 126),Z6762,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3213 64),Z6947,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4728 u124 124),Z7794,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1390 92),(R (R Z5309 u56 56) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2234 107),Z6120,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z262,Z3467,Z7193,Z262⟩,⟨Z1025,(R Z4891 u124 124),Z1025,Z1025⟩,⟨(R Z1596 u32 32),Z5463,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6330,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z385,Z3675,(R Z7349 u16 16),Z385⟩,⟨Z1134,(R Z5044 u124 124),Z1134,Z1134⟩,⟨Z1884,(R (R Z5634 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2574,Z6585,Z2574,Z2574⟩⟩,⟨⟨(R Z587 u16 16),Z3879,Z7534,(R Z587 u16 16)⟩,⟨(R u96 Z1235 96),(R (R Z5175 u78 78) u124 124),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2053,(R Z5820 u124 124),Z2053,Z2053⟩,⟨Z2830,Z6789,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z6990,(R u65 Z128 65)⟩,⟨Z923,(R (R Z4780 u56 56) u120 120),Z923,Z923⟩,⟨Z1466,Z5347,Z1466,Z1466⟩,⟨(R u43 Z2251 43),Z6174,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3522,Z7239,(R Z297 u78 78)⟩,⟨Z1065,(R (R Z4933 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1768,(R (R Z5505 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z405,Z3719,(R Z7390 u16 16),Z405⟩,⟨Z1151,(R Z5077 u78 78),Z1151,Z1151⟩,⟨Z1956,(R (R Z5676 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2648,Z6630,Z2648,Z2648⟩⟩,⟨⟨(R u92 Z611 92),(R Z4172 u78 78),Z7598,(R u92 Z611 92)⟩,⟨Z1287,(R (R Z5204 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2090,(R (R Z5859 u56 56) u120 120),Z2090,Z2090⟩,⟨(R u113 Z2937 113),Z6833,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3005 43),Z6904,(R u65 Z24 65)⟩,⟨(R Z697 u16 16),(R (R Z4500 u56 56) u120 120),Z7678,(R Z697 u16 16)⟩,⟨(R Z1333 u28 28),Z5236,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2179,Z5994,Z2179,Z2179⟩⟩,⟨⟨Z179,Z3388,Z7086,Z179⟩,⟨Z979,Z4814,Z979,Z979⟩,⟨Z1519,Z5392,Z1519,Z1519⟩,⟨(R u109 Z2316 109),(R Z6236 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z344,Z3579,(R Z7307 u16 16),Z344⟩,⟨Z1100,(R Z4976 u124 124),Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z5567,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z485,Z3799,Z7430,Z485⟩,⟨Z1178,(R Z5114 u78 78),Z1178,Z1178⟩,⟨Z1987,Z5727,Z1987,Z1987⟩,⟨(R u113 Z2714 113),Z6725,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3143 109),(R Z6928 u16 16),(R u1 Z41 1)⟩,⟨(R u96 Z809 96),(R (R Z4694 u56 56) u120 120),Z7778,(R u96 Z809 96)⟩,⟨Z1351,(R Z5282 u124 124),Z1351,Z1351⟩,⟨(R u43 Z2216 43),Z6050,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3439,(R Z7176 u16 16),(R u65 Z221 65)⟩,⟨Z1002,Z4850,Z1002,Z1002⟩,⟨(R (R Z1570 u78 78) u126 126),Z5435,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2333 45),Z6294,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z366,Z3633,(R Z7332 u16 16),Z366⟩,⟨Z1119,Z5024,Z1119,Z1119⟩,⟨Z1863,(R Z5605 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z6504 u95 95),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3858,Z7481,(R u43 Z532 43)⟩,⟨Z1207,(R Z5141 u78 78),Z1207,Z1207⟩,⟨Z2025,Z5791,Z2025,Z2025⟩,⟨(R Z2785 u126 126),(R Z6767 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3260 u95 95) u128 128),Z6960,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4747 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1412 u95 95),Z5329,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2238 107),Z6136,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z270,Z3493,Z7206,Z270⟩,⟨(R u92 Z1029 92),(R (R Z4900 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u96 (R u92 Z1668 92) 96),Z5482,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6338,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z390,Z3683,(R Z7364 u16 16),Z390⟩,⟨Z1139,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1139,Z1139⟩,⟨Z1888,(R (R Z5639 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4036 u56 56) u120 120),(R Z7541 u95 95),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1250 u120 120),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2062,(R (R Z5828 u56 56) u120 120),Z2062,Z2062⟩,⟨(R Z2835 u120 120),Z6800,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨Z146,Z3326,Z7004,Z146⟩,⟨Z928,Z4788,Z928,Z928⟩,⟨Z1477,Z5352,Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z6182,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z308,Z3545,Z7261,Z308⟩,⟨Z1071,Z4939,Z1071,Z1071⟩,⟨Z1772,(R (R Z5517 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6386,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3737,Z7400,(R u65 Z434 65)⟩,⟨Z1155,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1965,Z5686,Z1965,Z1965⟩,⟨Z2670,Z6642,Z2670,Z2670⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4240 u56 56) u120 120),Z7602,(R u45 Z625 45)⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨(R Z2099 u120 120),(R (R (R Z5870 u56 56) u120 120) u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2956,Z6851,Z2956,Z2956⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38333 ok38333)
