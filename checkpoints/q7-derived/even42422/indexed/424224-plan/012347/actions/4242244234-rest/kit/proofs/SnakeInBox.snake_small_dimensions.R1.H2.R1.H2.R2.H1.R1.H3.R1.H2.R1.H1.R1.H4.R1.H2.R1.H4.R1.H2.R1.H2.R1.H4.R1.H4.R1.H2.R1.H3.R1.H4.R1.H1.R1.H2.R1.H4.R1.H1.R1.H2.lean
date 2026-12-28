import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25388 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 51207214) (lf 3589) (lf 3589)) (node (lf 88621) (lf 7189591663598632) (lf 88621) (lf 88621)) (node (lf 25469513) (lf 8953353282838624) (lf 25469513) (lf 25469513)) (node (lf 32409232049) (lf 17617465669682) (lf 32409232049) (lf 32409232049))) (node (node (lf 73355) (lf 28505339988) (lf 73355) (lf 73355)) (node (lf 29647401) (lf 8458291189422124) (lf 29647401) (lf 29647401)) (node (lf 56994505) (lf 5991119685426184) (lf 56994505) (lf 56994505)) (lf 66975471)) (node (node (lf 41758343) (lf 39909400) (lf 41758343) (lf 41758343)) (node (lf 131773) (lf 25012237366) (lf 131773) (lf 131773)) (node (lf 124579) (lf 8597925140658190) (lf 124579) (lf 124579)) (lf 216393)) (node (node (lf 23532490375) (lf 7470927861274654) (lf 23532490375) (lf 23532490375)) (node (lf 104011) (lf 8950873744513078) (lf 104011) (lf 104011)) (node (lf 62248619) (lf 6626366559638566) (lf 62248619) (lf 62248619)) (lf 215421))) (node (node (node (lf 6836920372497540) (lf 54101582) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 46488229) (lf 7191378370007080) (lf 46488229) (lf 46488229)) (node (lf 16522794080456) (lf 15348108648484) (lf 16522794080456) (lf 16522794080456)) (node (lf 125557) (lf 8317830725410876) (lf 125557) (lf 125557))) (node (node (lf 20733455) (lf 6062590089247768) (lf 20733455) (lf 20733455)) (node (lf 7664848407) (lf 24473267246) (lf 7664848407) (lf 7664848407)) (node (lf 128723) (lf 8174474916549640) (lf 128723) (lf 128723)) (lf 220433)) (node (node (lf 7612489329617032) (lf 12802255254552) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 5840189336935760900) (lf 48820282) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 8315626333429780) (lf 64346853) (lf 64346853)) (lf 213335)) (node (node (lf 7661178377) (lf 30106239006) (lf 7661178377) (lf 7661178377)) (node (lf 11688645605233732) (lf 7895892866672698) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 32408705709) (lf 6486041923969066) (lf 32408705709) (lf 32408705709)) (lf 15419375140888))) (node (node (node (lf 51726981) (lf 16518894641206) (lf 51726981) (lf 51726981)) (node (lf 14910508559) (lf 26888671276) (lf 14910508559) (lf 14910508559)) (node (lf 8600133718083732) (lf 14523744937002) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17487962426550) (lf 8601235755161704) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 41487) (lf 7048439709847576) (lf 41487) (lf 41487)) (node (lf 48590505) (lf 12530331184174) (lf 48590505) (lf 48590505)) (node (lf 113357) (lf 17618528405512) (lf 113357) (lf 113357)) (lf 207141)) (node (node (lf 29577262228) (lf 14176644799512) (lf 29577262228) (lf 29577262228)) (node (lf 54365831) (lf 53540940) (lf 54365831) (lf 54365831)) (node (lf 61197991) (lf 6485628801799204) (lf 61197991) (lf 61197991)) (lf 197987)) (node (node (lf 31317118629) (lf 12803061609502) (lf 31317118629) (lf 31317118629)) (node (lf 14919441935) (lf 16519549476936) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 8597928898754602) (lf 32409243343) (lf 32409243343)) (lf 16518888349726))) (node (node (node (lf 19149321) (lf 14183643782220) (lf 19149321) (lf 19149321)) (node (lf 62742187) (lf 8949360573836332) (lf 62742187) (lf 62742187)) (node (lf 126663) (lf 16247773255728) (lf 126663) (lf 126663)) (lf 65922747)) (node (node (lf 18977856170500) (lf 7189589516114968) (lf 18977856170500) (lf 18977856170500)) (node (lf 16793237037) (lf 14179598638126) (lf 16793237037) (lf 16793237037)) (node (lf 54885) (lf 6204150870201358) (lf 54885) (lf 54885)) (lf 214327)) (node (node (lf 84517) (lf 17475181277208) (lf 84517) (lf 84517)) (node (lf 28104298121) (lf 34150087776) (lf 28104298121) (lf 28104298121)) (node (lf 32407669449) (lf 6627328363884580) (lf 32407669449) (lf 32407669449)) (lf 215409)) (node (node (lf 6486041818646664) (lf 8458839066191902) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 13040393805) (lf 8951426721556558) (lf 13040393805) (lf 13040393805)) (node (lf 15195230801) (lf 8175717235849264) (lf 15195230801) (lf 15195230801)) (lf 13424770706476)))) (node (node (node (node (lf 71301) (lf 16516071088174) (lf 71301) (lf 71301)) (node (lf 8199099941) (lf 25008567336) (lf 8199099941) (lf 8199099941)) (node (lf 30253883085) (lf 32244822128) (lf 30253883085) (lf 30253883085)) (node (lf 34557254353) (lf 8317005554812984) (lf 34557254353) (lf 34557254353))) (node (node (lf 44899979) (lf 30115950688) (lf 44899979) (lf 44899979)) (node (lf 46489257) (lf 14179329154092) (lf 46489257) (lf 46489257)) (node (lf 56988313) (lf 5851894024521736) (lf 56988313) (lf 56988313)) (lf 67501793)) (node (node (lf 6564361) (lf 7260508016634904) (lf 6564361) (lf 6564361)) (node (lf 49640113) (lf 28501911606) (lf 49640113) (lf 49640113)) (node (lf 30724709) (lf 8389842563551246) (lf 30724709) (lf 30724709)) (lf 218445)) (node (node (lf 8104935923207842) (lf 11840988928030) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 61709003) (lf 8458842287417398) (lf 61709003) (lf 61709003)) (node (lf 61707947) (lf 8174891259944998) (lf 61707947) (lf 61707947)) (lf 210303))) (node (node (node (lf 9710085) (lf 58820192) (lf 9710085) (lf 9710085)) (node (lf 62216869) (lf 8950596987555880) (lf 62216869) (lf 62216869)) (node (lf 124627) (lf 15971281588260) (lf 124627) (lf 124627)) (node (lf 64349396) (lf 8390123615475772) (lf 64349396) (lf 64349396))) (node (node (lf 23529856647) (lf 6555171302161432) (lf 23529856647) (lf 23529856647)) (node (lf 10915271776422934) (lf 27694505006) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 8811378329097370) (lf 8315624722817032) (lf 8811378329097370) (lf 8811378329097370)) (lf 214297)) (node (node (lf 81563) (lf 7261744967225368) (lf 81563) (lf 81563)) (node (lf 28641168005) (lf 27701320776) (lf 28641168005) (lf 28641168005)) (node (lf 64342693) (lf 17617457805332) (lf 64342693) (lf 64342693)) (lf 210267)) (node (node (lf 6587435529) (lf 34132786206) (lf 6587435529) (lf 6587435529)) (node (lf 53843653) (lf 8953348182564922) (lf 53843653) (lf 53843653)) (node (lf 16524545464492) (lf 8315629286219818) (lf 16524545464492) (lf 16524545464492)) (lf 17476664491032))) (node (node (node (lf 10235399) (lf 13770116599866) (lf 10235399) (lf 10235399)) (node (lf 46489259) (lf 30109909036) (lf 46489259) (lf 46489259)) (node (lf 36375) (lf 14526160865322) (lf 36375) (lf 36375)) (node (lf 13237654830239800) (lf 17624997095532) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 21258761) (lf 11565305712664) (lf 21258761) (lf 21258761)) (node (lf 24878076056) (lf 7261747920015406) (lf 24878076056) (lf 24878076056)) (node (lf 48671) (lf 17623897135112) (lf 48671) (lf 48671)) (lf 202023)) (node (node (lf 15277104901262) (lf 8458838260885528) (lf 15277104901262) (lf 15277104901262)) (node (lf 14112034313) (lf 32266313806) (lf 14112034313) (lf 14112034313)) (node (lf 8671741968485542) (lf 8315216164049956) (lf 8671741968485542) (lf 8671741968485542)) (lf 207209)) (node (node (lf 31321313959) (lf 13765133242398) (lf 31321313959) (lf 31321313959)) (node (lf 6020685853485730830) (lf 7895482965728332) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8953355324476590) (lf 8319477576945706) (lf 8953355324476590) (lf 8953355324476590)) (lf 17480961031198))) (node (node (node (lf 27017941639) (lf 15420594372684) (lf 27017941639) (lf 27017941639)) (node (lf 32123997839) (lf 8457054238831660) (lf 32123997839) (lf 32123997839)) (node (lf 111193) (lf 15972897443896) (lf 111193) (lf 111193)) (lf 16807942717)) (node (node (lf 55915157) (lf 11977621527576) (lf 55915157) (lf 55915157)) (node (lf 95919) (lf 14591915501614) (lf 95919) (lf 95919)) (node (lf 120549) (lf 6486038165872654) (lf 120549) (lf 120549)) (lf 220475)) (node (node (lf 10280714512909316) (lf 7048440515153950) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 31329718981) (lf 63608) (lf 31329718981) (lf 31329718981)) (node (lf 16524007557288) (lf 7331290688813092) (lf 16524007557288) (lf 16524007557288)) (lf 203659)) (node (node (lf 8175442375035016) (lf 8459663699918878) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 15187877449) (lf 17482429034574) (lf 15187877449) (lf 15187877449)) (node (lf 12955629021876304) (lf 17617465145392) (lf 12955629021876304) (lf 12955629021876304)) (lf 14044990838828)))) (node (node (node (node (lf 71303) (lf 47793718) (lf 71303) (lf 71303)) (node (lf 14642600485) (lf 30108860456) (lf 14642600485) (lf 14642600485)) (node (lf 32405562063) (lf 14522662278152) (lf 32405562063) (lf 32405562063)) (node (lf 9023792654438608) (lf 8600954434801720) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 105099) (lf 32263434352) (lf 105099) (lf 105099)) (node (lf 63267501) (lf 14591647066156) (lf 63267501) (lf 63267501)) (node (lf 63051) (lf 8174062599686152) (lf 63051) (lf 63051)) (lf 207763)) (node (node (lf 5047131659050690568) (lf 12527378394136) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 35395) (lf 47773750) (lf 35395) (lf 35395)) (node (lf 28625445) (lf 8601361114520590) (lf 28625445) (lf 28625445)) (lf 218447)) (node (node (lf 86569) (lf 11978426833950) (lf 86569) (lf 86569)) (node (lf 8247326714725514) (lf 15417621921846) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 15195216429) (lf 6627328632320038) (lf 15195216429) (lf 15195216429)) (lf 217471))) (node (node (node (lf 39129733) (lf 99960) (lf 39129733) (lf 39129733)) (node (lf 6589011471) (lf 8950871865464872) (lf 6589011471) (lf 6589011471)) (node (lf 6128983214411523140) (lf 34415134756) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 126583) (lf 17624984512572) (lf 126583) (lf 126583))) (node (node (lf 14177456166022) (lf 7469964983286808) (lf 14177456166022) (lf 14177456166022)) (node (lf 33200369319) (lf 45674542) (lf 33200369319) (lf 33200369319)) (node (lf 24422989) (lf 8316174478635016) (lf 24422989) (lf 24422989)) (lf 213279)) (node (node (lf 41760403) (lf 13764328984600) (lf 41760403) (lf 41760403)) (node (lf 8036632260609156) (lf 52490312) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577927) (lf 17624974026772) (lf 27577927) (lf 27577927)) (lf 207763)) (node (node (lf 14103628297) (lf 12528182651934) (lf 14103628297) (lf 14103628297)) (node (lf 54893253) (lf 7895344989902920) (lf 54893253) (lf 54893253)) (node (lf 17075330639) (lf 6627329169190954) (lf 17075330639) (lf 17075330639)) (lf 42810398))) (node (node (node (lf 43848327) (lf 14045667956808) (lf 43848327) (lf 43848327)) (node (lf 23802498703) (lf 34136456236) (lf 23802498703) (lf 23802498703)) (node (lf 111303) (lf 16383600024618) (lf 111303) (lf 111303)) (lf 128635)) (node (node (lf 13380115) (lf 7189452077160472) (lf 13380115) (lf 13380115)) (node (lf 7932237339) (lf 8950597792862254) (lf 7932237339) (lf 7932237339)) (node (lf 114335) (lf 8314800894396430) (lf 114335) (lf 114335)) (lf 199979)) (node (node (lf 49689) (lf 8459662894612504) (lf 49689) (lf 49689)) (node (lf 14112033289) (lf 30120394836) (lf 14112033289) (lf 14112033289)) (node (lf 15194165801) (lf 6486041118662692) (lf 15194165801) (lf 15194165801)) (lf 203117)) (node (node (lf 31319216805) (lf 8458289310373918) (lf 31319216805) (lf 31319216805)) (node (lf 32132931215) (lf 15420575760460) (lf 32132931215) (lf 32132931215)) (node (lf 8953285932850350) (lf 17624979793962) (lf 8953285932850350) (lf 8953285932850350)) (lf 14594745608232))) (node (node (node (lf 11565309168772) (lf 27431598156) (lf 11565309168772) (lf 11565309168772)) (node (lf 6589012521) (lf 7472853885685804) (lf 6589012521) (lf 6589012521)) (node (lf 23374361) (lf 34415147068) (lf 23374361) (lf 23374361)) (lf 130687)) (node (node (lf 14430743) (lf 25004373016) (lf 14430743) (lf 14430743)) (node (lf 93855) (lf 15416549228590) (lf 93855) (lf 93855)) (node (lf 120551) (lf 8385994272825358) (lf 120551) (lf 120551)) (lf 200005)) (node (node (lf 15690632610948) (lf 8948396622106654) (lf 15690632610948) (lf 15690632610948)) (node (lf 31327621769) (lf 8457055581008950) (lf 31327621769) (lf 31327621769)) (node (lf 16524007018664) (lf 17620146364452) (lf 16524007018664) (lf 16524007018664)) (lf 215971)) (node (node (lf 5372023466279846922) (lf 16513912332318) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29663823) (lf 16521160089684) (lf 29663823) (lf 29663823)) (node (lf 32409246441) (lf 17623370747952) (lf 32409246441) (lf 32409246441)) (lf 16515802652716)))) (node (node (node (node (lf 75403) (lf 52528712) (lf 75403) (lf 75403)) (node (lf 23801976485) (lf 34135407656) (lf 23801976485) (lf 23801976485)) (node (lf 15421268400328) (lf 15346766466084) (lf 15421268400328) (lf 15421268400328)) (node (lf 9023792384942256) (lf 17623909718072) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 27425576068) (lf 51181688) (lf 27425576068) (lf 27425576068)) (node (lf 16655124874386) (lf 8953346303516716) (lf 16655124874386) (lf 16655124874386)) (node (lf 113355) (lf 8174200038640648) (lf 113355) (lf 113355)) (lf 222127)) (node (node (lf 29173822089) (lf 7260782894543896) (lf 29173822089) (lf 29173822089)) (node (lf 100933) (lf 27697650746) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 8314801699702804) (lf 62247653) (lf 62247653)) (lf 217429)) (node (node (lf 14103629349) (lf 26885001246) (lf 14103629349) (lf 14103629349)) (node (lf 5984586550283113540) (lf 24460193846) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561611424266754092) (lf 17617462523942) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 42807320))) (node (node (node (lf 84613) (lf 66684542) (lf 84613) (lf 84613)) (node (lf 14911036943) (lf 22581145640) (lf 14911036943) (lf 14911036943)) (node (lf 32939281045) (lf 15972892725286) (lf 32939281045) (lf 32939281045)) (node (lf 33353271) (lf 17623379136592) (lf 33353271) (lf 33353271))) (node (node (lf 7689) (lf 10878110940184) (lf 7689) (lf 7689)) (node (lf 16255315497) (lf 7190142224722990) (lf 16255315497) (lf 16255315497)) (node (lf 59095757) (lf 8316449356544008) (lf 59095757) (lf 59095757)) (lf 198949)) (node (node (lf 96923) (lf 14039205845016) (lf 96923) (lf 96923)) (node (lf 54366919) (lf 28507678796) (lf 54366919) (lf 54366919)) (node (lf 27037223) (lf 6626091413294116) (lf 27037223) (lf 27037223)) (lf 217441)) (node (node (lf 14107824649) (lf 7190414955148318) (lf 14107824649) (lf 14107824649)) (node (lf 62233285) (lf 8458432386473032) (lf 62233285) (lf 62233285)) (node (lf 6597710796861000782) (lf 7331291494119466) (lf 6597710796861000782) (lf 6597710796861000782)) (lf 14044987168798))) (node (node (node (lf 52252295) (lf 16519569137736) (lf 52252295) (lf 52252295)) (node (lf 45962919) (lf 7260510700989484) (lf 45962919) (lf 45962919)) (node (lf 126675) (lf 14525088692272) (lf 126675) (lf 126675)) (lf 33355323)) (node (node (lf 7400970914441363) (lf 8948670694709272) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 49108635) (lf 14042159683630) (lf 49108635) (lf 49108635)) (node (lf 15491736383696) (lf 6203875992292366) (lf 15491736383696) (lf 15491736383696)) (lf 216367)) (node (node (lf 84643) (lf 16513107025944) (lf 84643) (lf 84643)) (node (lf 5912387943877872648) (lf 34146942036) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489412817325690920) (lf 8315628480913444) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 205711)) (node (node (lf 24876765833) (lf 7895476791712798) (lf 24876765833) (lf 24876765833)) (node (lf 8389164252632206) (lf 27412983884) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195757105) (lf 8386548592046128) (lf 15195757105) (lf 15195757105)) (lf 26216560680))) (node (node (node (lf 13766483841668) (lf 27700033614) (lf 13766483841668) (lf 13766483841668)) (node (lf 15179472425) (lf 8950597524426796) (lf 15179472425) (lf 15179472425)) (node (lf 31765065) (lf 34421712492) (lf 31765065) (lf 31765065)) (lf 26267916754014)) (node (node (lf 40185479) (lf 28494047256) (lf 40185479) (lf 40185479)) (node (lf 130719) (lf 8953346571952174) (lf 130719) (lf 130719)) (node (lf 124651) (lf 8386544028643342) (lf 124651) (lf 124651)) (lf 209221)) (node (node (lf 5298136284355380230) (lf 6556134180149278) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8177095005538440) (lf 8950598866604086) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28087851) (lf 17623904475172) (lf 28087851) (lf 28087851)) (lf 201607)) (node (node (lf 8245948290520738) (lf 17475986583582) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 15192072781) (lf 17483234340948) (lf 15192072781) (lf 15192072781)) (node (lf 34557255401) (lf 17624176057392) (lf 34557255401) (lf 34557255401)) (lf 26217609260))))) (node (node (node (node (node (lf 5639) (lf 14591925725230) (lf 5639) (lf 5639)) (node (lf 6588487205) (lf 7259960408300584) (lf 6588487205) (lf 6588487205)) (node (lf 29663817) (lf 30097338464) (lf 29663817) (lf 29663817)) (node (lf 34557254377) (lf 8316455798995000) (lf 34557254377) (lf 34557254377))) (node (node (lf 79499) (lf 17483252431956) (lf 79499) (lf 79499)) (node (lf 10703752285149224) (lf 14041890199596) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 56994457) (lf 6624438387743752) (lf 56994457) (lf 56994457)) (lf 9024756340350174)) (node (node (lf 48049799) (lf 34131213336) (lf 48049799) (lf 48049799)) (node (lf 94897) (lf 26891292726) (lf 94897) (lf 94897)) (node (lf 8530729332999330) (lf 17617456232462) (lf 8530729332999330) (lf 8530729332999330)) (lf 211277)) (node (node (lf 24606232199) (lf 7893140329486366) (lf 24606232199) (lf 24606232199)) (node (lf 20748875) (lf 14180672379958) (lf 20748875) (lf 20748875)) (node (lf 65920747) (lf 8315216432485414) (lf 65920747) (lf 65920747)) (lf 217469))) (node (node (node (lf 5509637) (lf 55658068) (lf 5509637) (lf 5509637)) (node (lf 31856089765) (lf 7472853348814888) (lf 31856089765) (lf 31856089765)) (node (lf 43603) (lf 15349182394404) (lf 43603) (lf 43603)) (node (lf 16808995413) (lf 17620152655932) (lf 16808995413) (lf 16808995413))) (node (node (lf 23529856651) (lf 6132958833949720) (lf 23529856651) (lf 23529856651)) (node (lf 15986880039) (lf 25010140206) (lf 15986880039) (lf 15986880039)) (node (lf 108187) (lf 6626774849970184) (lf 108187) (lf 108187)) (lf 205077)) (node (node (lf 14868143221896) (lf 12802256303128) (lf 14868143221896) (lf 14868143221896)) (node (lf 28642218693) (lf 48822330) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 17615847186452) (lf 62245573) (lf 62245573)) (lf 214359)) (node (node (lf 14107824679) (lf 32253730846) (lf 14107824679) (lf 14107824679)) (node (lf 11688645606021700) (lf 8458842824288314) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 16524545476812) (lf 6626779413372970) (lf 16524545476812) (lf 16524545476812)) (lf 16518886776856))) (node (node (node (lf 69127) (lf 24470417462) (lf 69127) (lf 69127)) (node (lf 10633245968061454) (lf 27425544236) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 45639) (lf 14524550246442) (lf 45639) (lf 45639)) (node (lf 16271600233) (lf 17623922301032) (lf 16271600233) (lf 16271600233))) (node (node (lf 21258767) (lf 7470652178059288) (lf 21258767) (lf 21258767)) (node (lf 48590489) (lf 8949360842271790) (lf 48590489) (lf 48590489)) (node (lf 49759) (lf 8319473013542920) (lf 49759) (lf 49759)) (lf 208165)) (node (node (lf 81439) (lf 14176645848088) (lf 81439) (lf 81439)) (node (lf 102985) (lf 34144844876) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 6626366291203108) (lf 62770855) (lf 62770855)) (lf 199017)) (node (node (lf 23800925833) (lf 7191377027829790) (lf 23800925833) (lf 23800925833)) (node (lf 6020685853485732934) (lf 16519550525512) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819919) (lf 17617463572522) (lf 34288819919) (lf 34288819919)) (lf 26213937182))) (node (node (node (lf 19157513) (lf 14595952257100) (lf 19157513) (lf 19157513)) (node (lf 32123999887) (lf 7049679344792620) (lf 32123999887) (lf 32123999887)) (node (lf 102039) (lf 34415140912) (lf 102039) (lf 102039)) (lf 65918651)) (node (node (lf 40184467) (lf 7259958260816920) (lf 40184467) (lf 40184467)) (node (lf 96955) (lf 8951010109725742) (lf 96955) (lf 96955)) (node (lf 54887) (lf 6626363338413070) (lf 54887) (lf 54887)) (lf 205113)) (node (node (lf 10280714513697314) (lf 17475181279256) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 31325523593) (lf 62976112) (lf 31325523593) (lf 31325523593)) (node (lf 31332864681) (lf 8175440747327524) (lf 31332864681) (lf 31332864681)) (lf 216433)) (node (node (lf 8175442375036068) (lf 14589766969374) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 15187877453) (lf 16520354783310) (lf 15187877453) (lf 15187877453)) (node (lf 15195230769) (lf 8316454725253168) (lf 15195230769) (lf 15195230769)) (lf 13767023562796)))) (node (node (node (node (lf 75397) (lf 16518892544046) (lf 75397) (lf 75397)) (node (lf 14641550885) (lf 26887622696) (lf 14641550885) (lf 14641550885)) (node (lf 32401366733) (lf 17486992437360) (lf 32401366733) (lf 32401366733)) (node (lf 34557254321) (lf 8317830188539960) (lf 34557254321) (lf 34557254321))) (node (node (lf 44906123) (lf 30115952736) (lf 44906123) (lf 44906123)) (node (lf 63267503) (lf 14179330202668) (lf 63267503) (lf 63267503)) (node (lf 47691) (lf 6203737748031496) (lf 47691) (lf 47691)) (lf 67494625)) (node (node (lf 14955029) (lf 7471614250740760) (lf 14955029) (lf 14955029)) (node (lf 67467961) (lf 30112530486) (lf 67467961) (lf 67467961)) (node (lf 27576901) (lf 8600948797657102) (lf 27576901) (lf 27576901)) (lf 210255)) (node (node (lf 8104385361822854) (lf 8948671500015646) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 53843595) (lf 14592989243446) (lf 53843595) (lf 53843595)) (node (lf 121453) (lf 8315628749348902) (lf 121453) (lf 121453)) (lf 211867))) (node (node (node (lf 18098693) (lf 62998128) (lf 18098693) (lf 18098693)) (node (lf 8316454742348964) (lf 7262021992618024) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 108179) (lf 15972892200996) (lf 108179) (lf 108179)) (node (lf 32946899156) (lf 8601229849581628) (lf 32946899156) (lf 32946899156))) (node (node (lf 27824823943) (lf 7047752515075096) (lf 27824823943) (lf 27824823943)) (node (lf 24878343847) (lf 28499814446) (lf 24878343847) (lf 24878343847)) (node (lf 25475669) (lf 17615844040712) (lf 25475669) (lf 25475669)) (lf 218393)) (node (node (lf 79507) (lf 7472851201331224) (lf 79507) (lf 79507)) (node (lf 30791801541) (lf 28506630216) (lf 30791801541) (lf 30791801541)) (node (lf 60132005) (lf 17618531551252) (lf 60132005) (lf 60132005)) (lf 212315)) (node (node (lf 14105727525) (lf 7190140077239326) (lf 14105727525) (lf 14105727525)) (node (lf 62233291) (lf 24997064762) (lf 62233291) (lf 62233291)) (node (lf 16317982808236) (lf 8385998030921770) (lf 16317982808236) (lf 16317982808236)) (lf 17480959458328))) (node (node (node (lf 18632199) (lf 15419384053818) (lf 18632199) (lf 18632199)) (node (lf 23802500751) (lf 32257400876) (lf 23802500751) (lf 23802500751)) (node (lf 6165082517612825622) (lf 14527771484202) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13237654830231608) (lf 17624997619822) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 41521) (lf 23125317656) (lf 41521) (lf 41521)) (node (lf 95803) (lf 7472854154121262) (lf 95803) (lf 95803)) (node (lf 115423) (lf 17624970881032) (lf 115423) (lf 115423)) (lf 207143)) (node (node (lf 15897) (lf 14588961663000) (lf 15897) (lf 15897)) (node (lf 14114132549) (lf 54063182) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 8385584908751908) (lf 119401) (lf 119401)) (lf 209257)) (node (node (lf 31317118601) (lf 13765134290974) (lf 31317118601) (lf 31317118601)) (node (lf 6020685853350202382) (lf 8458432923343948) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 8460704723606702) (lf 17623369175082) (lf 8460704723606702) (lf 8460704723606702)) (lf 44123688))) (node (node (node (lf 22722974341) (lf 16520106008652) (lf 22722974341) (lf 22722974341)) (node (lf 62742159) (lf 12804940657708) (lf 62742159) (lf 62742159)) (node (lf 25473621) (lf 16246165788732) (lf 25473621) (lf 25473621)) (lf 13378667733375068)) (node (node (lf 55913093) (lf 11977622576152) (lf 55913093) (lf 55913093)) (node (lf 95903) (lf 8951422426589230) (lf 95903) (lf 95903)) (node (lf 124645) (lf 6626775655276558) (lf 124645) (lf 124645)) (lf 209815)) (node (node (lf 11842341913732) (lf 7892865451577374) (lf 11842341913732) (lf 11842341913732)) (node (lf 31325522569) (lf 66649208) (lf 31325522569) (lf 31325522569)) (node (lf 8460291869348008) (lf 8175715625236516) (lf 8460291869348008) (lf 8460291869348008)) (lf 211321)) (node (node (lf 87595) (lf 15414400696350) (lf 87595) (lf 87595)) (node (lf 21274185) (lf 17482429036622) (lf 21274185) (lf 21274185)) (node (lf 12955629021863984) (lf 17620149510192) (lf 12955629021863984) (lf 12955629021863984)) (lf 14179340426284)))) (node (node (node (node (lf 75399) (lf 48842298) (lf 75399) (lf 75399)) (node (lf 14645748269) (lf 32256352296) (lf 14645748269) (lf 14645748269)) (node (lf 30253882057) (lf 14522663851022) (lf 30253882057) (lf 30253882057)) (node (lf 9023792654438576) (lf 17623372845112) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 88709) (lf 32263436400) (lf 88709) (lf 88709)) (node (lf 63267497) (lf 8459665578967084) (lf 63267497) (lf 63267497)) (node (lf 38427) (lf 8314800089090056) (lf 38427) (lf 38427)) (lf 209815)) (node (node (lf 20574972553) (lf 8949357889481752) (lf 20574972553) (lf 20574972553)) (node (lf 101059) (lf 34139077686) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 17624972453902) (lf 30722629) (lf 30722629)) (lf 211285)) (node (node (lf 6587436581) (lf 11978427882526) (lf 6587436581) (lf 6587436581)) (node (lf 105037) (lf 8952248134058038) (lf 105037) (lf 105037)) (node (lf 16805829165) (lf 8175441015762982) (lf 16805829165) (lf 16805829165)) (lf 219519))) (node (node (node (lf 43324037) (lf 83580) (lf 43324037) (lf 43324037)) (node (lf 14911036971) (lf 7895478133890088) (lf 14911036971) (lf 14911036971)) (node (lf 6128138514200037396) (lf 34418280484) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33354359) (lf 8600956045414468) (lf 33354359) (lf 33354359))) (node (node (lf 14179603649670) (lf 7892177451498520) (lf 14179603649670) (lf 14179603649670)) (node (lf 8668024526163094) (lf 45676590) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32815701) (lf 8597649457442824) (lf 32815701) (lf 32815701)) (lf 217375)) (node (node (lf 41760395) (lf 8950594840072216) (lf 41760395) (lf 41760395)) (node (lf 8036632797480068) (lf 52492360) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577895) (lf 5992772710976548) (lf 27577895) (lf 27577895)) (lf 211297)) (node (node (lf 7663276553) (lf 12528183700510) (lf 7663276553) (lf 7663276553)) (node (lf 58041037) (lf 8458294947518536) (lf 58041037) (lf 58041037)) (node (lf 17075330607) (lf 8316179042037802) (lf 17075330607) (lf 17075330607)) (lf 51199006))) (node (node (node (lf 52236935) (lf 14183106911304) (lf 52236935) (lf 52236935)) (node (lf 32124526247) (lf 6556823253969964) (lf 32124526247) (lf 32124526247)) (node (lf 126681) (lf 16795916888106) (lf 126681) (lf 126681)) (lf 33356411)) (node (node (lf 39660179) (lf 7259820821862424) (lf 39660179) (lf 39660179)) (node (lf 11056284680606746) (lf 7473129032030254) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 115297) (lf 8596275873204238) (lf 115297) (lf 115297)) (lf 203051)) (node (node (lf 18979) (lf 15413595389976) (lf 18979) (lf 18979)) (node (lf 14114132489) (lf 32267886676) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 6626778608066596) (lf 16267907625) (lf 16267907625)) (lf 207213)) (node (node (lf 24874666633) (lf 14040011151390) (lf 24874666633) (lf 24874666633)) (node (lf 32132404879) (lf 8952251086848076) (lf 32132404879) (lf 32132404879)) (node (lf 123505) (lf 6627329974497328) (lf 123505) (lf 123505)) (lf 15419379335208))) (node (node (node (lf 13764332424324) (lf 17482178690124) (lf 13764332424324) (lf 13764332424324)) (node (lf 12869165) (lf 8458016311513132) (lf 12869165) (lf 12869165)) (node (lf 25473609) (lf 34409070140) (lf 25473609) (lf 25473609)) (lf 13449173917031518)) (node (node (lf 14433815) (lf 26883428376) (lf 14433815) (lf 14433815)) (node (lf 130743) (lf 8952247060316206) (lf 130743) (lf 130743)) (node (lf 124647) (lf 8597100506931214) (lf 124647) (lf 124647)) (lf 202053)) (node (node (lf 15691169481860) (lf 6133921711937566) (lf 15691169481860) (lf 15691169481860)) (node (lf 31329718921) (lf 12806282834998) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 8319476771639332) (lf 29153899) (lf 29153899)) (lf 217465)) (node (node (lf 25144679083) (lf 16513913380894) (lf 25144679083) (lf 25144679083)) (node (lf 13040392777) (lf 16521161138260) (lf 13040392777) (lf 13040392777)) (node (lf 34557255405) (lf 8390122004863024) (lf 34557255405) (lf 34557255405)) (lf 16518892019756)))) (node (node (node (node (lf 83595) (lf 53560908) (lf 83595) (lf 83595)) (node (lf 46488235) (lf 7893828866436136) (lf 46488235) (lf 46488235)) (node (lf 16520780028104) (lf 14522669618212) (lf 16520780028104) (lf 16520780028104)) (node (lf 64875251) (lf 8601366751665208) (lf 64875251) (lf 64875251))) (node (node (lf 73231) (lf 34142485624) (lf 73231) (lf 73231)) (node (lf 8527424342803602) (lf 23118016556) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 128733) (lf 8314937528044552) (lf 128733) (lf 128733)) (lf 206089)) (node (node (lf 12664958429320) (lf 7471889128649752) (lf 12664958429320) (lf 12664958429320)) (node (lf 11428729413) (lf 28502960186) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 6204151675507732) (lf 64344805) (lf 64344805)) (lf 218453)) (node (node (lf 7663276583) (lf 27421874206) (lf 7663276583) (lf 7663276583)) (node (lf 11687544482993220) (lf 17479207809078) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6561611630827837484) (lf 8319477040074790) (lf 6561611630827837484) (lf 6561611630827837484)) (lf 13425302336536))) (node (node (node (lf 100997) (lf 13770115551286) (lf 100997) (lf 100997)) (node (lf 6319525391) (lf 17477328760872) (lf 6319525391) (lf 6319525391)) (node (lf 8600134121530564) (lf 16246160021542) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 17623916009552) (lf 66973427) (lf 66973427))) (node (node (lf 12852745) (lf 8947708622027800) (lf 12852745) (lf 12852745)) (node (lf 16255315481) (lf 7260510969424942) (lf 16255315481) (lf 16255315481)) (node (lf 115421) (lf 17617454659592) (lf 115421) (lf 115421)) (lf 199973)) (node (node (lf 96917) (lf 14039206893592) (lf 96917) (lf 96917)) (node (lf 60658375) (lf 30118297676) (lf 60658375) (lf 60658375)) (node (lf 62771943) (lf 8174203796737060) (lf 62771943) (lf 62771943)) (lf 218465)) (node (node (lf 23800925861) (lf 7471889933956126) (lf 23800925861) (lf 23800925861)) (node (lf 62241485) (lf 8951425916250184) (lf 62241485) (lf 62241485)) (node (lf 6597710796861000750) (lf 8175716430542890) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 14594742986782))) (node (node (node (lf 6977933276680327) (lf 26894725192) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23533014671) (lf 7893829403307052) (lf 23533014671) (lf 23533014671)) (node (lf 108183) (lf 15349722413104) (lf 108183) (lf 108183)) (lf 66975475)) (node (node (lf 76309) (lf 23393754136) (lf 76309) (lf 76309)) (node (lf 65894059) (lf 8950872670771246) (lf 65894059) (lf 65894059)) (node (lf 17622443342040) (lf 6626088460504078) (lf 17622443342040) (lf 17622443342040)) (lf 198961)) (node (node (lf 85667) (lf 16513108074520) (lf 85667) (lf 85667)) (node (lf 5912387943877871624) (lf 32271032416) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489413298765205544) (lf 8385997225615396) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 209263)) (node (node (lf 31321318057) (lf 14177450105886) (lf 31321318057) (lf 31321318057)) (node (lf 8389164117101710) (lf 17482160599116) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195755089) (lf 8597654826151984) (lf 15195755089) (lf 15195755089)) (lf 45172268))) (node (node (node (lf 11279883) (lf 15421668114516) (lf 11279883) (lf 11279883)) (node (lf 29647407) (lf 7262022529488940) (lf 29647407) (lf 29647407)) (node (lf 23368217) (lf 34421718636) (lf 23368217) (lf 23368217)) (lf 13449173917031518)) (node (node (lf 48050839) (lf 30104666136) (lf 48050839) (lf 48050839)) (node (lf 17479759387806) (lf 23386452014) (lf 17479759387806) (lf 17479759387806)) (node (lf 120515) (lf 17616919359502) (lf 120515) (lf 120515)) (lf 211273)) (node (node (lf 5299825684777029154) (lf 7048715393062942) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8177644761352328) (lf 7895342573983798) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62773995) (lf 17624172911652) (lf 62773995) (lf 62773995)) (lf 211325)) (node (node (lf 8245123388097674) (lf 17475986585630) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25469517) (lf 17483234342996) (lf 25469517) (lf 25469517)) (node (lf 32409244369) (lf 17624981366832) (lf 32409244369) (lf 32409244369)) (lf 17477875334188))))) (node (node (node (node (node (lf 9735) (lf 14594747181102) (lf 9735) (lf 9735)) (node (lf 8200149547) (lf 8948810281147432) (lf 8200149547) (lf 8200149547)) (node (lf 29672017) (lf 17484844953696) (lf 29672017) (lf 29672017)) (node (lf 32408720081) (lf 8597930777802808) (lf 32408720081) (lf 32408720081))) (node (node (lf 87691) (lf 16522790363232) (lf 87691) (lf 87691)) (node (lf 46489261) (lf 14041891248172) (lf 46489261) (lf 46489261)) (node (lf 59093705) (lf 8594763239398408) (lf 59093705) (lf 59093705)) (lf 34560926433)) (node (node (lf 78361) (lf 7049401782529048) (lf 78361) (lf 78361)) (node (lf 131769) (lf 27428165686) (lf 131769) (lf 131769)) (node (lf 117349) (lf 8599299530203150) (lf 117349) (lf 117349)) (lf 212301)) (node (node (lf 31050256007) (lf 8456090287101982) (lf 31050256007) (lf 31050256007)) (node (lf 20223499) (lf 8951011183467574) (lf 20223499) (lf 20223499)) (node (lf 62772907) (lf 6486041387098150) (lf 62772907) (lf 62772907)) (lf 219517))) (node (node (node (lf 9703941) (lf 55674452) (lf 9703941) (lf 9703941)) (node (lf 62218925) (lf 13766475419688) (lf 62218925) (lf 62218925)) (node (lf 109267) (lf 14525085546532) (lf 109267) (lf 109267)) (node (lf 32946899156) (lf 8319479992864828) (lf 32946899156) (lf 32946899156))) (node (node (lf 27824823947) (lf 21246262296) (lf 27824823947) (lf 27824823947)) (node (lf 7395364375) (lf 26889195566) (lf 7395364375) (lf 7395364375)) (node (lf 128715) (lf 6908249828777992) (lf 128715) (lf 128715)) (lf 206101)) (node (node (lf 14868143220872) (lf 8949632767390744) (lf 14868143220872) (lf 14868143220872)) (node (lf 30789702341) (lf 34140126266) (lf 30789702341) (lf 30789702341)) (node (lf 62245541) (lf 8316176089247764) (lf 62245541) (lf 62245541)) (lf 217431)) (node (node (lf 14103629321) (lf 41480222) (lf 14103629321) (lf 14103629321)) (node (lf 28105348805) (lf 8459667458015290) (lf 28105348805) (lf 28105348805)) (node (lf 16524545476780) (lf 7330466860392490) (lf 16524545476780) (lf 16524545476780)) (lf 26212364312))) (node (node (node (lf 10228231) (lf 26220228662) (lf 10228231) (lf 10228231)) (node (lf 10633245968059406) (lf 27693980716) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 61017) (lf 14525087119402) (lf 61017) (lf 61017)) (node (lf 16271069753) (lf 8601373194116200) (lf 16271069753) (lf 16271069753))) (node (node (lf 25097) (lf 7892864646271000) (lf 25097) (lf 25097)) (node (lf 24878338713) (lf 12805209093166) (lf 24878338713) (lf 24878338713)) (node (lf 48719) (lf 17623360262152) (lf 48719) (lf 48719)) (lf 197927)) (node (node (lf 10069194215795726) (lf 8951007156935704) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 14112034373) (lf 28508203086) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 7330053738222628) (lf 64868007) (lf 64868007)) (lf 201065)) (node (node (lf 31319216807) (lf 7895064474849310) (lf 31319216807) (lf 31319216807)) (node (lf 6020121941324106766) (lf 26876112968) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409231023) (lf 17618537318442) (lf 32409231023) (lf 32409231023)) (lf 21918971934))) (node (node (node (lf 4758337233296296964) (lf 14595960645708) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 45960847) (lf 7190416834196524) (lf 45960847) (lf 45960847)) (node (lf 126615) (lf 34418286640) (lf 126615) (lf 126615)) (lf 17488499299514)) (node (node (lf 55913107) (lf 7471064494922776) (lf 55913107) (lf 55913107)) (node (lf 96941) (lf 8458841213675566) (lf 96941) (lf 96941)) (node (lf 6381115388755739682) (lf 8315213211259918) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 210235)) (node (node (lf 5263725831013024772) (lf 22590017566) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 31327621829) (lf 62978160) (lf 31327621829) (lf 31327621829)) (node (lf 32407655081) (lf 8316178236731428) (lf 32407655081) (lf 32407655081)) (lf 218023)) (node (node (lf 8175441434724488) (lf 14589768017950) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 21274189) (lf 16520355831886) (lf 21274189) (lf 21274189)) (node (lf 15195218481) (lf 8386823469955120) (lf 15195218481) (lf 15195218481)) (lf 13770112929836)))) (node (node (node (node (lf 83589) (lf 17478143769646) (lf 83589) (lf 83589)) (node (lf 14645746219) (lf 27424495656) (lf 14645746219) (lf 14645746219)) (node (lf 30253883081) (lf 17486992439408) (lf 30253883081) (lf 30253883081)) (node (lf 32408707761) (lf 8599305167347768) (lf 32408707761) (lf 32408707761))) (node (node (lf 53302923) (lf 17484854656096) (lf 53302923) (lf 53302923)) (node (lf 46488233) (lf 8951009841290284) (lf 46488233) (lf 46488233)) (node (lf 63069) (lf 6485212726839304) (lf 63069) (lf 63069)) (lf 34560663776)) (node (node (lf 7656974857) (lf 7893826718952472) (lf 7656974857) (lf 7656974857)) (node (lf 67465905) (lf 32260022326) (lf 67465905) (lf 67465905)) (node (lf 27576869) (lf 8390117441460238) (lf 27576869) (lf 27576869)) (lf 215375)) (node (node (lf 8104935117636742) (lf 23395327006) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 61710027) (lf 8951423500331062) (lf 61710027) (lf 61710027)) (node (lf 16806894157) (lf 8385997494050854) (lf 16806894157) (lf 16806894157)) (lf 213375))) (node (node (node (lf 18106885) (lf 63014512) (lf 18106885) (lf 18106885)) (node (lf 89647) (lf 7895340694935592) (lf 89647) (lf 89647)) (node (lf 109141) (lf 16246159497252) (lf 109141) (lf 109141)) (node (lf 32946899156) (lf 17623910766652) (lf 32946899156) (lf 32946899156))) (node (node (lf 27829026447) (lf 7188490004479000) (lf 27829026447) (lf 27829026447)) (node (lf 48590503) (lf 30110433326) (lf 48590503) (lf 48590503)) (node (lf 25475661) (lf 6908799584595976) (lf 25475661) (lf 25475661)) (lf 220441)) (node (node (lf 79499) (lf 7895063669542936) (lf 79499) (lf 79499)) (node (lf 7473132551373956) (lf 30117249096) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151847) (lf 8601224480872468) (lf 29151847) (lf 29151847)) (lf 215387)) (node (node (lf 7661177353) (lf 7471615056047134) (lf 7661177353) (lf 7661177353)) (node (lf 29717011141) (lf 17479744679994) (lf 29717011141) (lf 29717011141)) (node (lf 16524543891628) (lf 8597104265027626) (lf 16524543891628) (lf 16524543891628)) (lf 11841668929566))) (node (node (node (lf 37556871) (lf 16518895689786) (lf 37556871) (lf 37556871)) (node (lf 32124526251) (lf 45150252) (lf 32124526251) (lf 32124526251)) (node (lf 111315) (lf 15971283161130) (lf 111315) (lf 111315)) (lf 13237654827085880)) (node (node (lf 18702447680520) (lf 6415395885439000) (lf 18702447680520) (lf 18702447680520)) (node (lf 8202774059) (lf 8458016579948590) (lf 8202774059) (lf 8202774059)) (node (lf 114383) (lf 5851894829828110) (lf 114383) (lf 114383)) (lf 208167)) (node (node (lf 25443865) (lf 14588962711576) (lf 25443865) (lf 25443865)) (node (lf 10890807817) (lf 54065230) (lf 10890807817) (lf 10890807817)) (node (lf 16270021193) (lf 8596691142857764) (lf 16270021193) (lf 16270021193)) (lf 199021)) (node (node (lf 24876765861) (lf 8950595645378590) (lf 24876765861) (lf 24876765861)) (node (lf 32132931275) (lf 8459669873934412) (lf 32132931275) (lf 32132931275)) (node (lf 8953355324464302) (lf 8601227433662506) (lf 8953355324464302) (lf 8953355324464302)) (lf 13770111881256))) (node (node (node (lf 27017941637) (lf 27423207500) (lf 27017941637) (lf 27017941637)) (node (lf 8385998717799566) (lf 7191378906877996) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 23374409) (lf 16247776401468) (lf 23374409) (lf 23374409)) (lf 13378667733366844)) (node (node (lf 14588969297028) (lf 8948808133663768) (lf 14588969297028) (lf 14588969297028)) (node (lf 130747) (lf 8459665847402542) (lf 130747) (lf 130747)) (node (lf 117443) (lf 8174888038719502) (lf 117443) (lf 117443)) (lf 222127)) (node (node (lf 15691170269858) (lf 8455815409192990) (lf 15691170269858) (lf 15691170269858)) (node (lf 31329723081) (lf 66649212) (lf 31329723081) (lf 31329723081)) (node (lf 16042568028328) (lf 8316453114640420) (lf 16042568028328) (lf 16042568028328)) (lf 213369)) (node (node (lf 7931189803) (lf 15414401744926) (lf 7931189803) (lf 7931189803)) (node (lf 15192072783) (lf 15421648453716) (lf 15192072783) (lf 15192072783)) (node (lf 12955629020815408) (lf 8319478382252080) (lf 12955629020815408) (lf 12955629020815408)) (lf 14182429793324)))) (node (node (node (node (lf 83591) (lf 51213370) (lf 83591) (lf 83591)) (node (lf 14645746213) (lf 44101672) (lf 14645746213) (lf 14645746213)) (node (lf 32405562061) (lf 16246153730062) (lf 32405562061) (lf 32405562061)) (node (lf 9023792654426288) (lf 8390123078604856) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 105093) (lf 17487010528368) (lf 105093) (lf 105093)) (node (lf 16516476655784) (lf 15416279744556) (lf 16516476655784) (lf 16516476655784)) (node (lf 6237280849675981850) (lf 17614233421832) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 218023)) (node (node (lf 24870465161) (lf 7049676660438040) (lf 24870465161) (lf 24870465161)) (node (lf 102083) (lf 26892341306) (lf 102083) (lf 102083)) (node (lf 30722597) (lf 5992633124538388) (lf 30722597) (lf 30722597)) (lf 212309)) (node (node (lf 7661178405) (lf 24469072926) (lf 7661178405) (lf 7661178405)) (node (lf 14649955909) (lf 16517134606390) (lf 14649955909) (lf 14649955909)) (node (lf 6561611630829422636) (lf 8316178505166886) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 221567))) (node (node (node (lf 51712645) (lf 99964) (lf 51712645) (lf 51712645)) (node (lf 6589009423) (lf 8458428091505704) (lf 6589009423) (lf 6589009423)) (node (lf 6128983214411523092) (lf 14522670142502) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31780407) (lf 8601230923323460) (lf 31780407) (lf 31780407))) (node (node (lf 14179607584394) (lf 8455127409114136) (lf 14179607584394) (lf 14179607584394)) (node (lf 94777) (lf 34136980526) (lf 94777) (lf 94777)) (node (lf 32815693) (lf 17616917786632) (lf 32815693) (lf 32815693)) (lf 218399)) (node (node (lf 49102491) (lf 7895338547451928) (lf 49102491) (lf 49102491)) (node (lf 101959) (lf 34143796296) (lf 101959) (lf 101959)) (node (lf 29150759) (lf 6203878945082404) (lf 29150759) (lf 29150759)) (lf 213345)) (node (node (lf 14107828777) (lf 8949358694788126) (lf 14107828777) (lf 14107828777)) (node (lf 62235341) (lf 14045648296008) (lf 62235341) (lf 62235341)) (node (lf 15195741743) (lf 8597654020845610) (lf 15195741743) (lf 15195741743)) (lf 13424767036446))) (node (node (node (lf 43851399) (lf 14595423774792) (lf 43851399) (lf 43851399)) (node (lf 46489231) (lf 7049404466883628) (lf 46489231) (lf 46489231)) (node (lf 111255) (lf 34415137834) (lf 111255) (lf 111255)) (lf 32831035)) (node (node (lf 40708755) (lf 8456089481795608) (lf 40708755) (lf 40708755)) (node (lf 49112747) (lf 7895341500241966) (lf 49112747) (lf 49112747)) (node (lf 12391577405141072) (lf 17614234994702) (lf 12391577405141072) (lf 12391577405141072)) (lf 208171)) (node (node (lf 20003) (lf 15413596438552) (lf 20003) (lf 20003)) (node (lf 5912387943877872708) (lf 55636052) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489413298765219880) (lf 7330466055086116) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 209261)) (node (node (lf 31321313957) (lf 14040012199966) (lf 31321313957) (lf 31321313957)) (node (lf 8389164252632262) (lf 16520086347852) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195757161) (lf 8175442357940272) (lf 15195757161) (lf 15195757161)) (lf 16515265781800))) (node (node (node (lf 13766479907972) (lf 16520374444110) (lf 13766479907972) (lf 13766479907972)) (node (lf 15179472429) (lf 13767012290604) (lf 15179472429) (lf 15179472429)) (node (lf 31769177) (lf 34418292796) (lf 31769177) (lf 31769177)) (lf 26267917806686)) (node (node (lf 40185491) (lf 27420301336) (lf 40185491) (lf 40185491)) (node (lf 89759) (lf 16516059815982) (lf 89759) (lf 89759)) (node (lf 118467) (lf 8386131711779854) (lf 118467) (lf 118467)) (lf 204101)) (node (node (lf 85543) (lf 23126890526) (lf 85543) (lf 85543)) (node (lf 8177645701663940) (lf 7472855227863094) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 17623367602212) (lf 28628523) (lf 28628523)) (lf 219513)) (node (node (lf 25144678027) (lf 8953344424468510) (lf 25144678027) (lf 25144678027)) (node (lf 15187876425) (lf 8953351672225876) (lf 15187876425) (lf 15187876425)) (node (lf 32409246417) (lf 8601228238968880) (lf 32409246417) (lf 32409246417)) (lf 26217607212)))) (node (node (node (node (lf 99979) (lf 53577292) (lf 99979) (lf 99979)) (node (lf 45438629) (lf 12529524829224) (lf 45438629) (lf 45438629)) (node (lf 16522794081484) (lf 15347303339044) (lf 16522794081484) (lf 16522794081484)) (node (lf 65923827) (lf 17624983463992) (lf 65923827) (lf 65923827))) (node (node (lf 12336655) (lf 34142485628) (lf 12336655) (lf 12336655)) (node (lf 93751) (lf 17477865631788) (lf 93751) (lf 93751)) (node (lf 113307) (lf 6204150064894984) (lf 113307) (lf 113307)) (lf 208137)) (node (node (lf 14863981684872) (lf 7894101596861464) (lf 14863981684872) (lf 14863981684872)) (node (lf 5840188786643076100) (lf 30113579066) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 8315214016566292) (lf 61196997) (lf 61196997)) (lf 221525)) (node (node (lf 6587436553) (lf 27690310686) (lf 6587436553) (lf 6587436553)) (node (lf 11688643994620996) (lf 17479207811126) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32408721101) (lf 17624978745382) (lf 32408721101) (lf 32408721101)) (lf 13770107686936))) (node (node (node (lf 43330181) (lf 14044993460278) (lf 43330181) (lf 43330181)) (node (lf 14910510631) (lf 23398997036) (lf 14910510631) (lf 14910510631)) (node (lf 7755433910044820) (lf 14523476500522) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973415) (lf 17624989755472) (lf 66973415) (lf 66973415))) (node (node (lf 21241353) (lf 6133646028722200) (lf 21241353) (lf 21241353)) (node (lf 16255308313) (lf 7471617203530798) (lf 16255308313) (lf 16255308313)) (node (lf 58043085) (lf 8176261622958088) (lf 58043085) (lf 58043085)) (lf 202021)) (node (node (lf 113301) (lf 8950869717981208) (lf 113301) (lf 113301)) (node (lf 52792967) (lf 32265789516) (lf 52792967) (lf 52792967)) (node (lf 64869095) (lf 17614509198372) (lf 64869095) (lf 64869095)) (lf 220075)) (node (node (lf 24874667685) (lf 7894102402167838) (lf 24874667685) (lf 24874667685)) (node (lf 8318658068976836) (lf 8459669337063496) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597218146260130862) (lf 8316453919946794) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 15415081746462))) (node (node (node (lf 70153) (lf 26894727240) (lf 70153) (lf 70153)) (node (lf 32123999911) (lf 8456779360922668) (lf 32123999911) (lf 32123999911)) (node (lf 114375) (lf 15971284734000) (lf 114375) (lf 114375)) (lf 66975467)) (node (node (lf 18969802318852) (lf 6415533324393496) (lf 18969802318852) (lf 18969802318852)) (node (lf 8809037429298330) (lf 7473266470984750) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 17622443342032) (lf 8385307078052878) (lf 17622443342032) (lf 17622443342032)) (lf 210231)) (node (node (lf 87715) (lf 8953343619162136) (lf 87715) (lf 87715)) (node (lf 31325523653) (lf 58781792) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298764681256) (lf 8597103459721252) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 211313)) (node (node (lf 31319216777) (lf 14177451154462) (lf 31319216777) (lf 31319216777)) (node (lf 107089) (lf 17482160601164) (lf 107089) (lf 107089)) (node (lf 15195755057) (lf 17616928272432) (lf 15195755057) (lf 15195755057)) (lf 51206188))) (node (node (node (lf 11286027) (lf 16521179750484) (lf 11286027) (lf 11286027)) (node (lf 12868137) (lf 7473128763594796) (lf 12868137) (lf 12868137)) (node (lf 31765017) (lf 34423760979) (lf 31765017) (lf 31765017)) (lf 67501819)) (node (node (lf 41758355) (lf 32252157976) (lf 41758355) (lf 41758355)) (node (lf 96953) (lf 17478134067246) (lf 96953) (lf 96953)) (node (lf 120483) (lf 8316450161850382) (lf 120483) (lf 120483)) (lf 213321)) (node (node (lf 5299825134215644166) (lf 7189452882466846) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8177645701663880) (lf 14043232376886) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65919723) (lf 6204154091426854) (lf 65919723) (lf 65919723)) (lf 212349)) (node (node (lf 8245948021818506) (lf 23129511976) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29663821) (lf 16522770702432) (lf 29663821) (lf 29663821)) (node (lf 32409244337) (lf 8316180115779634) (lf 32409244337) (lf 32409244337)) (lf 17480964701228))))) (node (node (node (node (node (lf 69253) (lf 15419380908078) (lf 69253) (lf 69253)) (node (lf 14642600491) (lf 24471694376) (lf 14642600491) (lf 14642600491)) (node (lf 28105874121) (lf 17484844955744) (lf 28105874121) (lf 28105874121)) (node (lf 32408720049) (lf 17617467242552) (lf 32408720049) (lf 32408720049))) (node (node (lf 104075) (lf 30107562080) (lf 104075) (lf 104075)) (node (lf 32392961709) (lf 8950872402335788) (lf 32392961709) (lf 32392961709)) (node (lf 59093657) (lf 8313700577454088) (lf 59093657) (lf 59093657)) (lf 67501809)) (node (node (lf 7656975893) (lf 7190139271932952) (lf 7656975893) (lf 7656975893)) (node (lf 131761) (lf 27696602166) (lf 131761) (lf 131761)) (node (lf 28627557) (lf 8319473818849294) (lf 28627557) (lf 28627557)) (lf 216397)) (node (node (lf 6415535501558918) (lf 11840987879454) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 54368971) (lf 7895892329801782) (lf 54368971) (lf 54368971)) (node (lf 65918635) (lf 6626778876502054) (lf 65918635) (lf 65918635)) (lf 221565))) (node (node (node (lf 18092549) (lf 58803808) (lf 18092549) (lf 18092549)) (node (lf 49633957) (lf 13766476468264) (lf 49633957) (lf 49633957)) (node (lf 108227) (lf 15349719267364) (lf 108227) (lf 108227)) (node (lf 64349412) (lf 17623373893692) (lf 64349412) (lf 64349412))) (node (node (lf 27829018251) (lf 6414433812757528) (lf 27829018251) (lf 27829018251)) (node (lf 10915271776429078) (lf 27426068526) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 128667) (lf 8174887233413128) (lf 128667) (lf 128667)) (lf 211225)) (node (node (lf 15482395) (lf 7191376222523416) (lf 15482395) (lf 15482395)) (node (lf 30791799493) (lf 27432884296) (lf 30791799493) (lf 30791799493)) (node (lf 64342725) (lf 8316450967156756) (lf 64342725) (lf 64342725)) (lf 218455)) (node (node (lf 7663276581) (lf 41482270) (lf 7663276581) (lf 7663276581)) (node (lf 54893259) (lf 15418158792762) (lf 54893259) (lf 54893259)) (node (lf 8460567284127916) (lf 8174891796815914) (lf 8460567284127916) (lf 8460567284127916)) (lf 26212366360))) (node (node (node (lf 10231303) (lf 17480967322678) (lf 10231303) (lf 10231303)) (node (lf 23802500775) (lf 28499290156) (lf 23802500775) (lf 23802500775)) (node (lf 60999) (lf 15349720840234) (lf 60999) (lf 60999)) (node (lf 13237654830239832) (lf 17624996046952) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 41481) (lf 11565304664088) (lf 41481) (lf 41481)) (node (lf 48583321) (lf 8949635720180782) (lf 48583321) (lf 48583321)) (node (lf 65119) (lf 8601222870259720) (lf 65119) (lf 65119)) (lf 200999)) (node (node (lf 41760399) (lf 7895888303269912) (lf 41760399) (lf 41760399)) (node (lf 9816541705) (lf 30118821966) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 8174478674646052) (lf 60657319) (lf 60657319)) (lf 202089)) (node (node (lf 24874667657) (lf 8458014432464926) (lf 24874667657) (lf 24874667657)) (node (lf 6020685853485732878) (lf 17481623728200) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8953355324476622) (lf 17620147937322) (lf 8953355324476622) (lf 8953355324476622)) (lf 26213939230))) (node (node (node (lf 22722974343) (lf 15420585984076) (lf 22722974343) (lf 22722974343)) (node (lf 62742183) (lf 7260785578898476) (lf 62742183) (lf 62742183)) (node (lf 8670640303869078) (lf 15971286831160) (lf 8670640303869078) (lf 8670640303869078)) (lf 16809519725)) (node (node (lf 40184453) (lf 8456226920750104) (lf 40184453) (lf 40184453)) (node (lf 95927) (lf 14591914453038) (lf 95927) (lf 95927)) (node (lf 118501) (lf 6274931931766798) (lf 118501) (lf 118501)) (lf 212283)) (node (node (lf 10280713976038404) (lf 6415121812836382) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 28104297097) (lf 34154282096) (lf 28104297097) (lf 28104297097)) (node (lf 16524007557320) (lf 17616925126692) (lf 16524007557320) (lf 16524007557320)) (lf 219505)) (node (node (lf 8175442375036040) (lf 8951420279105566) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 13040393801) (lf 27681419342) (lf 13040393801) (lf 13040393801)) (node (lf 15194169905) (lf 8597929704060976) (lf 15194169905) (lf 15194169905)) (lf 14041901471788)))) (node (node (node (node (lf 99973) (lf 17480965225518) (lf 99973) (lf 99973)) (node (lf 8200149541) (lf 28498241576) (lf 8200149541) (lf 8200149541)) (node (lf 32401366729) (lf 34124396664) (lf 32401366729) (lf 32401366729)) (node (lf 32407659185) (lf 8319479455993912) (lf 32407659185) (lf 32407659185))) (node (node (lf 88715) (lf 17484863044704) (lf 88715) (lf 88715)) (node (lf 32392960681) (lf 8458840945240108) (lf 32392960681) (lf 32392960681)) (node (lf 47643) (lf 6625950216243208) (lf 47643) (lf 47643)) (lf 203659)) (node (node (lf 14955017) (lf 12527377345560) (lf 14955017) (lf 14955017)) (node (lf 34409115824) (lf 47771702) (lf 34409115824) (lf 34409115824)) (node (lf 28625477) (lf 8601223675566094) (lf 28625477) (lf 28625477)) (lf 216399)) (node (node (lf 8104935922943110) (lf 7893277768440862) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 54367883) (lf 8459666921144374) (lf 54367883) (lf 54367883)) (node (lf 16806894125) (lf 17615851905062) (lf 16806894125) (lf 16806894125)) (lf 215423))) (node (node (node (lf 70277) (lf 83576) (lf 70277) (lf 70277)) (node (lf 6589011495) (lf 8458290652551208) (lf 6589011495) (lf 6589011495)) (node (lf 15725791765) (lf 16247770109988) (lf 15725791765) (lf 15725791765)) (node (lf 64342228) (lf 17624179203132) (lf 64342228) (lf 64342228))) (node (node (lf 11978432910470) (lf 7258858749180952) (lf 11978432910470) (lf 11978432910470)) (node (lf 24878337687) (lf 32257925166) (lf 24878337687) (lf 24878337687)) (node (lf 32817757) (lf 8175436989231112) (lf 32817757) (lf 32817757)) (lf 210207)) (node (node (lf 95899) (lf 13764327936024) (lf 95899) (lf 95899)) (node (lf 8036082504795268) (lf 32264740936) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31248999) (lf 17623900280852) (lf 31248999) (lf 31248999)) (lf 218459)) (node (node (lf 14107824677) (lf 7893827524258846) (lf 14107824677) (lf 14107824677)) (node (lf 31864494789) (lf 7262026287585352) (lf 31864494789) (lf 31864494789)) (node (lf 122479) (lf 17615852953642) (lf 122479) (lf 122479)) (lf 13423424854046))) (node (node (node (lf 39654023) (lf 26221277242) (lf 39654023) (lf 39654023)) (node (lf 46489255) (lf 45152300) (lf 46489255) (lf 46489255)) (node (lf 114393) (lf 16246161070122) (lf 114393) (lf 114393)) (lf 13237654558650424)) (node (node (lf 6040083) (lf 6556133374842904) (lf 6040083) (lf 6040083)) (node (lf 8202774043) (lf 13767281774638) (lf 8202774043) (lf 8202774043)) (node (lf 130783) (lf 6203738553337870) (lf 130783) (lf 130783)) (lf 197931)) (node (node (lf 49695) (lf 8951419473799192) (lf 49695) (lf 49695)) (node (lf 14116229701) (lf 34145369166) (lf 14116229701) (lf 14116229701)) (node (lf 16270021161) (lf 17615046071332) (lf 16270021161) (lf 16270021161)) (lf 200045)) (node (node (lf 23800924809) (lf 7895339352758302) (lf 23800924809) (lf 23800924809)) (node (lf 28105873039) (lf 15420574711884) (lf 28105873039) (lf 28105873039)) (node (lf 8953355323415726) (lf 17623906048042) (lf 8953355323415726) (lf 8953355323415726)) (lf 14044989790248))) (node (node (node (lf 27022144137) (lf 27431596108) (lf 27022144137) (lf 27022144137)) (node (lf 90673) (lf 7261747651579948) (lf 90673) (lf 90673)) (node (lf 31765077) (lf 34409063996) (lf 31765077) (lf 31765077)) (lf 13378667731269692)) (node (node (lf 8139287) (lf 24467500056) (lf 8139287) (lf 8139287)) (node (lf 93871) (lf 15416548180014) (lf 93871) (lf 93871)) (node (lf 117411) (lf 8315625528123406) (lf 117411) (lf 117411)) (lf 198981)) (node (node (lf 8033879178167428) (lf 11566109970462) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 29180138121) (lf 7894105623393334) (lf 29180138121) (lf 29180138121)) (node (lf 16524007542952) (lf 17617461999652) (lf 16524007542952) (lf 16524007542952)) (lf 214393)) (node (node (lf 5372024291182269986) (lf 8952244912832542) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25469519) (lf 8952252160589908) (lf 25469519) (lf 25469519)) (node (lf 12955628752379952) (lf 8600953361059888) (lf 12955628752379952) (lf 12955628752379952)) (lf 15419380383788)))) (node (node (node (node (lf 99975) (lf 52512328) (lf 99975) (lf 99975)) (node (lf 10562741395806756) (lf 44103720) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 32405562057) (lf 14522665423892) (lf 32405562057) (lf 32405562057)) (node (lf 9023792653377712) (lf 8601229312710712) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 105133) (lf 42793080) (lf 105133) (lf 105133)) (node (lf 16654588003474) (lf 16515791380524) (lf 16654588003474) (lf 16654588003474)) (node (lf 113363) (lf 6203875186985992) (lf 113363) (lf 113363)) (lf 220075)) (node (node (lf 24870464137) (lf 7190414149841944) (lf 24870464137) (lf 24870464137)) (node (lf 104131) (lf 27429214266) (lf 104131) (lf 104131)) (node (lf 26511909) (lf 6203739358644244) (lf 26511909) (lf 26511909)) (lf 214357)) (node (node (lf 5513169417) (lf 25005945886) (lf 5513169417) (lf 5513169417)) (node (lf 14651005509) (lf 8953347645694006) (lf 14651005509) (lf 14651005509)) (node (lf 6561189211801688108) (lf 17616925650982) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 13421544225816))) (node (node (node (lf 76421) (lf 66668158) (lf 76421) (lf 76421)) (node (lf 14911036967) (lf 7895890450753576) (lf 14911036967) (lf 14911036967)) (node (lf 32941386389) (lf 15349182918694) (lf 32941386389) (lf 32941386389)) (node (lf 31254071) (lf 17624986609732) (lf 31254071) (lf 31254071))) (node (node (lf 14179607584390) (lf 10878109891608) (lf 14179607584390) (lf 14179607584390)) (node (lf 7664849433) (lf 6556823522405422) (lf 7664849433) (lf 7664849433)) (node (lf 59095765) (lf 8175711867140104) (lf 59095765) (lf 59095765)) (lf 220447)) (node (node (lf 79509) (lf 8458288505067544) (lf 79509) (lf 79509)) (node (lf 20746823) (lf 27702369356) (lf 20746823) (lf 20746823)) (node (lf 31247911) (lf 6485353923890212) (lf 31247911) (lf 31247911)) (lf 215393)) (node (node (lf 14105727497) (lf 7049677465744414) (lf 14105727497) (lf 14105727497)) (node (lf 58038981) (lf 14045649344584) (lf 58038981) (lf 58038981)) (node (lf 17074789935) (lf 17616926699562) (lf 17074789935) (lf 17074789935)) (lf 13770109259806))) (node (node (node (lf 43855495) (lf 15420057501768) (lf 43855495) (lf 43855495)) (node (lf 32124526223) (lf 7190141956287532) (lf 32124526223) (lf 32124526223)) (node (lf 108231) (lf 34418283562) (lf 108231) (lf 108231)) (lf 33355379)) (node (node (lf 47000211) (lf 11840182573080) (lf 47000211) (lf 47000211)) (node (lf 65894067) (lf 14042158635054) (lf 65894067) (lf 65894067)) (node (lf 9022690991124688) (lf 5992769758186510) (lf 9022690991124688) (lf 9022690991124688)) (lf 212269)) (node (node (lf 22051) (lf 8952244107526168) (lf 22051) (lf 22051)) (node (lf 5911824443228325896) (lf 55638100) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489131342348980264) (lf 8174890991509540) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 197999)) (node (node (lf 31317117577) (lf 8950870523287582) (lf 31317117577) (lf 31317117577)) (node (lf 7825252091006094) (lf 16520087396428) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195757137) (lf 8316179847344176) (lf 15195757137) (lf 15195757137)) (lf 16518890971176))) (node (node (node (lf 13766483841670) (lf 27700031566) (lf 13766483841670) (lf 13766483841670)) (node (lf 12869161) (lf 13767013339180) (lf 12869161) (lf 12869161)) (node (lf 25473561) (lf 16799258171475) (lf 25473561) (lf 25473561)) (lf 26267917802590)) (node (node (lf 41759383) (lf 27688737816) (lf 41759383) (lf 41759383)) (node (lf 130735) (lf 16516060864558) (lf 130735) (lf 130735)) (node (lf 118435) (lf 8316175283941390) (lf 118435) (lf 118435)) (lf 206149)) (node (node (lf 7394316839) (lf 6415396690745374) (lf 7394316839) (lf 7394316839)) (node (lf 7614145052117128) (lf 13768355516470) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 8601226628356132) (lf 29152811) (lf 29152811)) (lf 199555)) (node (node (lf 6556273527833738) (lf 21238968350) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 21273161) (lf 28486725716) (lf 21273161) (lf 21273161)) (node (lf 32409246385) (lf 17623907620912) (lf 32409246385) (lf 32409246385)) (lf 23128242220)))) (node (node (node (node (lf 99987) (lf 54085198) (lf 99987) (lf 99987)) (node (lf 62216875) (lf 7894103744345128) (lf 62216875) (lf 62216875)) (node (lf 16522794081480) (lf 14523474927652) (lf 16522794081480) (lf 16522794081480)) (node (lf 64349875) (lf 17618542037052) (lf 64349875) (lf 64349875))) (node (node (lf 20725263) (lf 5921852599843864) (lf 20725263) (lf 20725263)) (node (lf 7664854567) (lf 17477865633836) (lf 7664854567) (lf 7664854567)) (node (lf 114331) (lf 6626362533106696) (lf 114331) (lf 114331)) (lf 216337)) (node (node (lf 14868143221908) (lf 8457051554477080) (lf 14868143221908) (lf 14868143221908)) (node (lf 5840189336398889988) (lf 32261070906) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 17615041877012) (lf 61196965) (lf 61196965)) (lf 210263)) (node (node (lf 14105727527) (lf 28495620126) (lf 14105727527) (lf 14105727527)) (node (lf 11688645606021706) (lf 7895343110854714) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32408718029) (lf 6274935689863210) (lf 32408718029) (lf 32408718029)) (lf 14594741413912))) (node (node (node (lf 51718789) (lf 15419383005238) (lf 51718789) (lf 51718789)) (node (lf 14910510607) (lf 7259960945171500) (lf 14910510607) (lf 14910510607)) (node (lf 8600134121530516) (lf 15348110221354) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64868023) (lf 8390129521055848) (lf 64868023) (lf 64868023))) (node (node (lf 25103) (lf 22588444696) (lf 25103) (lf 25103)) (node (lf 21448141328408) (lf 12530330135598) (lf 21448141328408) (lf 21448141328408)) (node (lf 113365) (lf 8598474091169800) (lf 113365) (lf 113365)) (lf 204069)) (node (node (lf 113341) (lf 7473263518194712) (lf 113341) (lf 113341)) (node (lf 60661447) (lf 53538892) (lf 60661447) (lf 60661447)) (node (lf 61198023) (lf 6204153822991396) (lf 61198023) (lf 61198023)) (lf 221537)) (node (node (lf 22726658697) (lf 12803060560926) (lf 22726658697) (lf 22726658697)) (node (lf 106063) (lf 15420037840968) (lf 106063) (lf 106063)) (node (lf 32409245391) (lf 8386822664648746) (lf 32409245391) (lf 32409245391)) (lf 15419376713758))) (node (node (node (lf 10760713) (lf 17481641819208) (lf 10760713) (lf 10760713)) (node (lf 45962895) (lf 12530061700140) (lf 45962895) (lf 45962895)) (node (lf 114327) (lf 16246162642992) (lf 114327) (lf 114327)) (lf 66975419)) (node (node (lf 18977855382532) (lf 6556270813797400) (lf 18977855382532) (lf 18977855382532)) (node (lf 96829) (lf 14179597589550) (lf 96829) (lf 96829)) (node (lf 52837) (lf 17614503431182) (lf 52837) (lf 52837)) (lf 213303)) (node (node (lf 91811) (lf 20433661976) (lf 91811) (lf 91811)) (node (lf 31327621831) (lf 58783840) (lf 31327621831) (lf 31327621831)) (node (lf 31333388969) (lf 17615851380772) (lf 31333388969) (lf 31333388969)) (lf 213361)) (node (node (lf 31321313929) (lf 7895889108576286) (lf 31321313929) (lf 31321313929)) (node (lf 10892384841) (lf 8458845508642894) (lf 10892384841) (lf 10892384841)) (node (lf 15195742769) (lf 7331292299425840) (lf 15195742769) (lf 15195742769)) (lf 12530072972332))) (node (node (node (lf 19682827) (lf 28505337940) (lf 19682827) (lf 19682827)) (node (lf 29647405) (lf 7895341231806508) (lf 29647405) (lf 29647405)) (node (lf 59093717) (lf 34423809652) (lf 59093717) (lf 59093717)) (lf 67501807)) (node (node (lf 48049811) (lf 39907352) (lf 48049811) (lf 48049811)) (node (lf 96945) (lf 17478134069294) (lf 96945) (lf 96945)) (node (lf 124611) (lf 8386818906552334) (lf 124611) (lf 124611)) (lf 214345)) (node (node (lf 5299825683971458054) (lf 7259821627168798) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177645701662856) (lf 14043233425462) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248651) (lf 6485629070234662) (lf 62248651) (lf 62248651)) (lf 213919)) (node (node (lf 8245948290253962) (lf 6415535471877160) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 15192072777) (lf 16522771751008) (lf 15192072777) (lf 15192072777)) (node (lf 34557255377) (lf 8597655094587442) (lf 34557255377) (lf 34557255377)) (lf 45696558))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d8f0937ec66e1cd86ae37e8e097b1c2ee6cc482725c882626c5e7723a9e757b0c57231a8c957afc70e7aec9727adc8121de5e7779d8cd97acceda3235eaf3b88dfd7aacc9a782ced63c4cf162638f1233a5def32c9e09373ddee3735ea715c9ea331a8c99219c8462195e9f26589b57a6c66e1ac5e972f78ede3b0cee23b05b1b0dc992932ec67232e4ee73268b626c68ee538dce7a38d5e93265890e26d4d433768d41385cf163855e8f2638c667a35e1b0ae9e197a3cb662f68cf27a2de123ae487721288752a3c84a2a35b1b2f68ec73b28ec566cdafa66c847e6c65e870bb855136cceca36c5e773258efb79d8ef97a0de6a3255e7f2a686b179ec7022544ce72598ce579dcefe3b64ce73298c6621188de3118ce578ede3a3235e7307481f6241823d79bc846311886938ac7a205a4ce721a8e2a38d8efe39e8eda3c68f0a3238ce62ea8cd579acaba3b65df73199df5749c84a7495e673bf8dcd798c84618d8861797cca67825e5b017813136ecf1636e5e2725d825226881ee2439cea26d86021829e260a05e0f25f9e0d38fde123b54c7b3c58e3e2254c7731d8c7a2815d232129d2126bc99620b890a26b5e5706d8281794cf22387ceca3875e4f23c8a9a3265e2b2639e29792c8e61ff89a9791c8522545e432a08ad578fc10e0105e3b22386b176ec84a76e4d6f3768d6d370cee23704d533b88d5132ecb861ea4cb732e8cb62815e3711f9bc921fc84a21f4877191887578cca322d24e77212887503cce7a39d40ef03b800e03c5e2f2d78bd978acb6633b5e2709181020269e05788c9760a05e1f77b8e29786cb020fd5e173999e133c58f11783c1d20a05e0b2638c7233a5e0707381c60105e033bf8ef938bce2e3368ee23c05dff1ad9dfb38a8dfb3bf8df977dc98e3299de233a9df33be9def3bf8f1977ac1ee08f5cd37348ef935ace7a35a5de739d8e7a3ba5de33298cd92d6c9962d642cb01682c9777c90225f88792a3c97a19188792a2ca8e2a288cd02cc2b62a380b1776c9fa27880a20c55dd728c8ad1774c4022d25dcf2798c4d772c9f23135d8f2c0810a7635db32a09db1771c1162545d1b0429d19770c9f22d25db302a831d368cc0e28c8a820e28ad1362caee11f80f60f849c31288a820e28ea90b1c08e11d82a627082fa26f89c60b19db276f49c30a98d8a3638eee3bc8d7236882c62709dbf03d84760f85dbb25b887d76ac11276a5db7042813176ccd9e35c5daf0af8c3e14b4def3988ded76ac4960fd5da77568d71768c9d627c8b55767c7561dd8951766ca42313467b19e8041765c622217863d764c2a60b15d8f10f83f9762c90223340b302c831921cc07e21c4ed3040815d3a3ced23a35d8728f9d35760c8963258e3e3c58ed575fcda6347977175ec9f22e45d5f12d80aa0fd89e20c74bf329d8bf27575d572c282b204484c67555d773b48ea175cc40274d466718987721994d5b1888a26217864134ccd3235642e30ac8a3e0b85d6f322942975aca4a759c2b20b85d631898665757ccfe2e442d70ac807211382d53aac0aa0c542db0ac82d9349cd263aa5d5b3bb8d89750c2b21009d41364c2b20208a560b84d1f3478d91755c43a0fd43df2ba83dd754cb46753cafa2bf895136dcd8a3bb8db5752c3767525d2b0dd82b21239d4e0b789ce2749d29753c00e004831627883f5752c442751c2b2750c0720b55d3f2949d350b9c2b20b95d3b294844274dc2b201c82e574cc6260208a561974d4b18980822958661348cd223525d2f0ac8a3e0b64d9f3bb8d9d74ac31600883f5749c902748c97e21f5d1f3b48de5746c4920fb5d170ac82d5744c2b20208a560b74d7b3b48d79743cb1204683f9742cb2e5e5cd9e3bb8e992d6c96e23f89b12d4cb522748b595dcc2ae02384760be4d5f3c58d5d05bca762b3416b05a802205b575f5e5975e5d987ca5dc575f1fe87e25d75d070af825609785315e5c8061fb87d65e55cfb73e9c8d740d1fe030966173fc08a29982f973edc922ea9c954e3c89e226825a380c11a2544d5728d8c4934bc1122c083fd2b8cae24b493922a7938d34acee63ba8d2a34b8e0235586b2224822173dceca38052db4cc934a2a693452b8cae24b78a9a4b64ae32a88aa64f84adf2b889ce2b75cf30cf83266485cef26588121c387ad73ac2520a44cc32c383f51bfccc63308a051bcc6fe22886f121cc62621c8a4e1995ce70ac8a560b9515f116813a4574b071c689522c187b5738c912090515f45181424575cdf095825a0105cdb2448245735ce6a2aecefe38a4ab72ae89be2ad5cd33bf8e691cdc7061cd5ccf1c787b5732c2b20ad83c9388cd2e3885cc726686721c3880e1eb5cc3265882625c89ad72fc70e1de4b9f2c283fd2e6cb9e2788b99092c3ee0fd825e2c38b12254423709288aa08d5cbb2ba8b2972dca5a2bb8b7972cc4d20c75caf28d8acd72ac8c222980de1bd5ca723e8576325410f041810e2545ca327e89d201e82e5727c1ae14b5c9b0a982c9) (ReplayFast.packedGroup 6 0x31486061758026057a04681e8c46821d33e820c29647c607f319a02d81edbf605f9a2581dca9a5955ecb18d8865786deca778529b786929981cd27681bc2964ea606b0a5929d7d6cca67d6606703c89a9818cc9677989a9817e052480605b3198c6a48960573198c6a5c960533119e81813e04e45b829e4a9604f0a882964f5604b00483f5811d202810c2964d3603f80591fd80ec2964fc473718d873580dc82226e5e1b0a593c9395c43e786459f5b4856a47f964258796d65aa8caa078898e31c9dee2598f1e3c98dc21538e560a5859e0949349395c976168c2a25ae459f5aa884659091fe0a5934a26885fa18285ea01b81da00c8856254870239585a21679b862c483fd80cc6167a7602f237a02b31189667a05e0b7829ca5809c06e07660235ac88de31189667a0a01f31a962520ac82a26e601b0308221805c2964d260137298e3e77b600f0629bf5777c67220786f9162c0de16281f6736465319481d6777600b3498b2d3c4cf1239960073118c95800c0120395fff13d8b662f64eb30448eb17fec10a0fd5ff72e288161ec5ed70289ed57fcc7f620094d97fbc52e00c801604c5feb18b89517f9cb861ea5fe316f8cd932dccb63415fdf16684857f6cc663255fd71298b957f4c57a2a78c9d7f3c9822545fcb0d49bb97f1c2d27f0cdf23615fbf2439fb57eeca461974267099814a0a45fb725d9e9d7eccef63355f032189f021d1473725887367c088617ebce123c95fab79a8c8d394ccaa3944e4f3938ee97e9c1e67978c72773ce463c74f0f28d9dce72b4dd33748f0d7e8cc3a3135f9f19c87a97e6c1f60915f9703381f208e5f9309387063945f8f01d86593b3c66e72c415325588d61f986363b3414705181520104ddb02a8dd97e2c982737828172fc81672f5f871e481762f65e2f04d817678b87b57e0ca567585f7f07b9ce97dec92e0a05f7723282457dcc1ee0915f6f248873d7dac1f27b95f6718c88657d8c0a20f15f5f18c8c4239d4753212895221e80761d49f2d77fc6362589dfe2195e837a088697d6de0a3255f5701d865d7d4deca3355f277c98f217d3c15673a5f4b04081317d1c90a26c5f4301a80e57cfc09a0395f373298c667cd5f3b3298cf57cdcb6233d5f332488cf57cbc10e04c48972259cf61ac4b7f1c68b7e1ea5f2b2b98a0e2ab8b2e3a08e897c9ce1e1e35f233299f1f3198cf57c6c6b677eddfa2184c7731d8d057c5c05e04c80220395f1332c9f0f3198ce97a8c5767a85e3b2a69e397c2ca422d25f071c4895107fc20607f5cd773588617c0ce0e38c4ecf2198aba39a89a9388ce223b35e7f19b9e7d7bfc1fa0105efb3199ef73298ce97bccb1a2f55eef293865d317c70e1ea4c5331789d63145e7725d89b176fc95631189aa7358869757ca860c75d1b32c8ce973fca3a1975ce77398c8d73ccc467295ce722386a972cc7061e14f1701f865d3bfcb6633c4ef3018806a21e4eef0818ee302988cd07fc1fe0104edf2579e7534ac8f634a424b0ae82493b2cc727a14b072668b053adc0727394cbb2078cb90b2ca2e0b24eb30ae9d5d3abc4367464e9f0aa9dbd3a5c33a73c4e7b0d29cfd0f7c2ae0f742f30aa82f1376c2b672c42fb0aa82f90bdc2aa0bd43e30ab83e118ec62218e463f188863d190c62219042d30a982d11e2c98a1e2486b2118869218c84621849ab26189a933ac98e33a428b264828933bc98e33b4cf72638cf51e5c98a1e5479326287911e1c98a1e1478f262878d0b3c2a60b34dd33768dd1395ce7a3954e4f39e8e4d378cef23784d773bc8d753a0cef23a74e0f3b28e0d34fceca34f4e473b88e45398cee23b74e4b3bf8e49382cefe3824daf3bf8dad394cf163944dcb3c58dc9375cdd63ad4e5f3758e9537ccdd637c4d373988d35371ceb23714d473ac8d45272ceee2724e5b3bb8ead272ce82272492b3968929395ce5e24a4e533948929392ce5624a48973928895391ce462254e4f3938895390ce422255eeb29982ff0aa82fd792c9867924877240897a21d4cf32638cf1729cc6a7295ddf2129ddd356c0563565db30ad9db1362c2ae3625dab0ae9da93aac2b63aa5ceb2689ce934bc2ba34b4cc30ae8cc1733c99a7334b9f0ae8b9d198c62619841b321581b10b7c2b20b7431b0ad83190c7c2b60c743ef0ae83ed26ec99626e49b326589b10c5c2b60c543130ad83110c3c2b60c34883212888121ec84a21e472318b8721196c626196465f189865d1ebc99a1eb43ff0ae83fd0fcc2ba0fc43fb0ae83f90fdc2ba0fd47b326687b11eac99a1ea47b726687b5341c99e34145330af853114dc2be14d452f0af852d727c2be72742932688291209c90a2095d8f0ae9d8d270c2b62705d0f0ae9d0d74ac43274a5cc32429cc17b9c04278181ea08e5ee325d89b7265890a26d5edf25d8996242882e26c467719d88cd7b6c0260765ed701780e17b4c8ca08f5d777998d613b0c6c623348272658825379dd763794dff3b08dfd7b3cf0a384ce7a3845ecb)) (q (ReplayFast.packedGroup 6 0x15a85d633a91e23c68f1e7808e623268a9630c8b1633785c24658b42843616720289a9858c7065a75ddf2b29ddd857e02a0a88221856c95a26a61572778a02313615327689fe313614f25687f226a614b055814a010614720ca14330c87a2309613f4d28c6a4ca613b01e808221e613725f8e7584cc95e256968184be12e2c78b1a521612f5a0a12b2c8949d849e02a0a78221826c97e168602b07788fe25ba0291ccc96a1cc5f5f24887851cccca62c688fe25b8b5a1ee87067cd8f1a3829e021cc9f5e335605f1c18b621cf9fae33d4dbb3138a4e21e4d4f20f883a2a3c9022a3422316391f607785fa3538221354c06e01d8879353c2964d0806e25fa085088c5fa163858258596ba0778222354454f17096bd088d1f60788c6a23e856a0a5934225f85d617a8252182860617c963a55682825b081b60728cb2153818a0888d4e36e9e128178551153d6c247d82964d081e231a9052413854e010811e04294927f7c3da6d7454f32c820273a8136055968e2db8cf63c78f223708db27f7854d354c5fa16391f6160961607896ba31a88fa414904e077856a18286060a5934225f85f217585ea09496c258e955a0a08cb206d81ca82680420809cea055968e2db8cf63c78d52088a1130629bd1826c11e042949213983da6d15e0b01ca099077c68e077a112782a1230a59341782c68e84481de5ae96a216096165af9e0a17c96c1847ccaa336611b0408165782cc4631a8ca678261172078b8630b61130a881dd83fcaae3978d853bac2522608281077cc521a381de163858215a91fe47d91f2477920229f895631a8c463258ed63b68eea7848aba78080f221889aa20291fa149a0fe34392063299dee33591e21cb85a226091e9843c7f647a610b32ca0a5841c8aa23186f5840c29e45460ff0659bf5824c9f2315608b7f08639821c2520a0605f11b8cf5806c7a220e5f931c1878d7bfc2027bf5f032d49c91760c8de23c92555f0c51a2d456035f08b6a5754e4f3938c9920ac97220a4897262866e2254e3b5b38a9a59a4d3332a8b1a337468f077858e15a8d321a38e3a31a96022379f027608d127e48ed68068c957e4de1277b93520a59205760c58e0778d321a38e3a5809d82314897626d87267e3897626da0c281186363119c6d760df022378c6a34c856a7608d12345a0462598c4632a8c963b58eda7849e0277b8cd65b396862c7812e5285d8334c897615a9f92760a01b311a045760c1e6264897626e88de2118c6a34c856a806829647a881247b866e760601b26da0c17e4c9b626e88de2118c6a4d3914a4cc933631181e220a88124b6933a327898a19b8e4d7c0cd3225d85a24cb829647856030778d324cf858e8204e3b16381de34ca03d1a3c1de1a38d3325d825217e82811a3c58e160932a0a591dd168c25e1718281167c96218d9f01077c1de1688582167932a160858e168859e828829a477459f163868e16881b615a859e34ca0925a84d3331a858e15aa02e5af829a480459f4cf96024f682a245c41df16385a2811859e344858e25d85a21a38ce282281b6160856a7a788d226da05e80d882a8218966311886a38e8d327e4914a4cc81de8065f932598c4621a8e2621189920a591e247b91ea32a9f91817e0862598c4621a8aba3b68c9e4b682964798a9a47e60534d19f670a591f9580cc6a80b49870a5937d1a4cb26337468f163a03e168c5f2167e08a16385821a496d247f96aa58789665b5964207888e22118c7226381b615a9dee3c68f1e2ae8d523918866088868e167966224d860a26d85a11a4c986160a08a16381b615a96025ab964680888de21196da58892022639dee0788f1a3c78aba3988d523918c9a088866a2a580ba1a49666209890a5a086f62589f65808cc6a3199739580c98606d858e160856a8088c6680b960281488fa47c605315a81b68088c6680b897658491f277b81e23c78d5208880c2595890a80ac60a7a7560315a81b6319a02e8144987160a08a16381b615a8a7e261960231a964680aa0538229635261c58216381b615a8a7e81496ae5af884626189565888c6a81781e25b68cb277ba0a63c68f1e1ee8aba3988d52391886632682221a486322a580ba1bc9665814c56a06d85821638a7e8088c6683f895e81482a247c60ff319961677b8f1e3988c9683ecc465a85b7b10184221079b7983dc4121059bc57b6c00e7b660f301ea0ef29482e583aca9a7a360e7557963e0f69495838d2ae0a593dd837c01200c81d929fc8ea29f60db01f9d61835ccf2785de1626a4a7f23788fa4a34a7b29f8a7a23360d32e384d9833d29623b97d9832d336831c29647a60c347982964cc60bf4a882964f442af0ab84060b260bb104841e6d760b7255a0b3202a0a582bc2a248160ab0a891fd829cf1226a609b292a099828d21a0a5935d827d37a0a59239826c4520b941df07781e258985f24ca60970a591f5824d1f20a6933d823c9a226785f5822c58e175a03e163860a01b81da00c85d2) (ReplayFast.packedGroup 6 0x311906942fe0663c24e2f23589663118e2e21a50b742d8b1a2c98fe542dd0d62c78fd142acace64c9c81429cf1a41dde023354feb2c68faf1f1a05d3d1c97e866468f27f89da31390763d190be27d89ea25d8fea41a868e2c689b63448b8e344803a0a1802e05890aa3eb90ee44d813e42950ab687817e1839be93fad0763fa90e20a588263d390b6428cd127ef4feb25d803a0a1802e41d81623d189f627a8fea3eb90a220989b64308d1204f90e62e38b626884feb00e828600b81623d190be27d89ea43790ee0a5813e04b8f4a3fa9fbe2c78d1244d8b8e429cb6268650a327689ea2b3803a0a1802e41d81623d190be3eb90a204b90aa04f90a63f68a9a2c79c8142ada1e6858b1e2a68fc9428c03a0a1802e05888365d790c204f9a0941dcf4642f89ea27690762b390c643a90e242a8fae42850eb41d868e41a50c7189862e7ae50a3189a292007803e00e802e25d90ea43190a22378a9a7239c663449f523198ed732390823b550eb189862e7ad50ab189862e7ae90dd1a3d0623eb868d41dc90a2069e753ebc6268a48c46412468f27689ea2b38f462c6896a1c986268a490be2649c927209c6a3448a9a2a79f5242a8f9a329829606d868e3358f3a86f8ef607d9e1279790753d1d122449a28e0a5897643e8f4625988de3119e922438d1226c912a3eb881a20490b243586362188e26420de127be4faf25d82963d19e92344912a24389b244991228a390fa31188de21189da27f8c4a42f89f600e89ea00b89920a1816243a8b8e04f9a1e6888b6e4058fae435882642c866e7e985de4204faf00789da1c98b2620d8fe614299e6062990a1b880de6858fae0d59d66669629323f896e39d628f18989fe27688fe25ba2858a2c62627f89da241a2873138e7542dc9ea27d8b8e00e828600b81622768ace42d50f3332895142fc9da27d8b4a04b8b4542dd132449913a43c90ba2a69a1142ad0aa42c90be33990b58a0cc46657627f2e487b5897c39e0b761030a782963d05a132d8813e68444eb13a9e8d64ce102442592f255a0a53a5d92e8978e9669d835264c627b189862a24486f589de106736627316c895189be26a6d984226d0626b10184166eb61a78698455899c1de149861d898c522187619b241a199897d92e6539aae0cb9b11870c3a274b61bb0b9851a7595f5343990be18d910537fc7d27a68dfe2f75ef386e8b462be8d0576fc8d626a595f2599f5221a59231fe9ef162dd92e65798b66b1836664858b76579aad623c96e21e587f13f8b1e2f5547f04f813a51f584f23a9dbd610c1122c2a1c160ed842613988e1079839613c40a613584362d9842104987d395c10a39585d276358c3003985f0088131611d846617841e10a98c1617d842109985d199c0762918665632d86663a841e63258af62b841263a625b0a89169634d8f663a842a61958730428e5539ec2aa39e586f02880e1615c9e20fd584f101984d611d8da62d842261358336119832615832a61c58330d1835e60c584761b98d20cc9845895c10a0fb625310198c9893c55a892ca820c4624728f83ae01982dd88dc39688d62433019dd588fc6e203a430b27a830a01044db028809a136623b047804188dca82028831988ccaea0f857975e58d8988bcb62570622b2a18311889c0aa0c362232b98b2d887c78272d621b01880e9885c0a20c56213028830d883dda687d620b022a1ed881ca860c542ff02282fd880caee0f860ff2868bba296a0fe76461ff2eea1fb2968aad87dc08e120a1ed87cc0a201061ef29a82f987acbfe2e661e70448b9d878caae877ce5e36661db026816144fe1d64b582a244f61d70a7829646261d32a18ea9873ca9e13c85726ea61cb04484b60fd61c70129c99870c4c60fd49bf26f89c62cb50cb2db8ced1e2c66e1f38789431d0ca431804186fc90e08f61bb2bd8b4586dcb8219f87a986cc6d628e806a198459f236859d86bc8e61f389a986ac95e26a5e2b32c9e29221cf223c98e1e03c878622189a9869c10a0ff61a301a8a3a1b5865d403d1fe15b94293e9d10a444907e3e9900e2a785720bb9b25867c49a0fd619b0748879865d95e6b19a760d09921657d95e0ca835a64c595f657832e6c9616f1a18acd505d4262a6941564bd92e0d5833e0db991164be16e0d8833264b616f85b99156a3da8e6dd9ad61019bc16a3e196102841e6a361976ab84126d361932c29ff9863c1ae14d618b6e584126ba61872f89dd5860c2ee4fe61034448a9a42b609f82782a2840617f077859185ac2221645aef69b9e0a6ca5abb0f6a1696a6da9a6bb840e6ae6177126a17585ed55a0f6963985dcb0a0fc617303580ce010616f0d29a6985ac4e269f615f0e79d15849d54215d91b580aca4a0b64ddb2a18dd93c4c96e23f9e9d2d0c7f6202926d088c60a849858e857914a08885f24814223163a15e47f920216091de31a8ca63c4a15e163920280a822225791fe16091de31a88ea849914a85989aa47e85261ee8ca625788ea))) (q (q (ReplayFast.packedGroup 6 0x18785163068c1e81da0323229c4e3349c8580cc28605a9c9280c9a25820da5e31456e352e8caa5b857531c997120979db616e8ca20a5a2815c4c96a26497525c48b26534824e8c557135d4a0f642997e952ed71282094b98a0d29246aa0832c9a0f581dc28605a9c3267da0332c9947d79ec9762659f2d772c9d27725a5f0a1a3563c48d167d95a5b6989d99384cf0a3848976265826e79e873d58dcc3a33289d27e84613820a3468a0a37a18481de25d85a216485e658d598f02680e1185da5a084998d184c6162c6897616886121c99636344861e50d9a5d429cca6429563726482968c746172c6897616886121c985ca2d49636077a032185890a7248ade311a07672156372c696363449a5f70c9a5e724821631191f158de37e31196b25239636420a2b98dfcb1a1809c918c5d5328c5951d8dec6127d9637723788fa4a463736b9835a661636f7079aca0d89961643c216087990d8dac29646a43030f383060c085f58d9c50250863631118b518bae2ea47d525349491f58d7dbae7078bba70a635b15a8ef97c0c5ca83e9f018d0c4fe6fa62838208c51875c43676d6083820a345492c296492608323f9dba6238b5a1ee8f12344a09a8205faf7eb9ef97b3c96a1d19ece335575332a8ca65d4608318c8c42184896a7d98b1a1d18e0e3c18cd632a8ca65925fb348e85765b74e5332a8e527ec50a74299ef950dc44a2d4521b22789513bec286827a1d632a8a9e3be8cd5462d4364868572462600f13d95596feca422918881698c9d627c8b4550dc57615e9435692dbfa827527f6928212658525315d961532ed9960849a61184c2868d59ede3458f1225d89ba1ee85a280d8c5263e9a621848282096927e07780ee665821232e85228034cbb3148cba25a82861c981328d0800e3c2816238d9a2604f925149fd8fa187852249f46130a1a3563458f123149ede25da03616889ba1ee98fa172927e1849e630779bf603b818a66558fb311a08149fcc5232e896a63e9a6270e82168d08ef63c28e1238d92521c18e528a0919d394c992394525349f9e6249463578d1a34e4d063532c083f18d3c2a2452615b1f0a1590b2cd0e0b2634b29282e58d1c29e82562cb8b28c958d0d1e21a491958cfca52759633b7879e6d8bac57a5085d2725f9d268ba42cb2e182c98cddb866d7841e6a7633325f89518cbd9e66b7632b266867243a5d2325a963a5b09df25244dbb25f8dba74861173299efa2c990a531dcc461674ac30f69b610b2c2ca845894a1c68ac231d63270f4805e7d8df620f4632303096ed8c7d1e247c92068c6c24e32aa3171ca8f1a7be631331196358c3c4ee6fd630b3119611374c69217083da374469332a86918b6c2ba1155f637d880e577cdefa3299df21a462b78ad9b91374cdd21694693170869171ddc466e3841a71d62832c9873d5cbc81e8a0571f8b685d617c971e5ad8c6a25696ce1fd88ea8298cb258f571f17c85d6178971e5b8972e8c1c95a8c0c8ea3198cb28bfc7f682962fb04d87b58bdcca682962db4d1829e5ad5cd70748f4625f8906824a28a7838076293a2aa31383ea2809cdd1cade022ae896a2378c46218872a39247e71f9863673589a9896e2da89693d1420d0823bd62f316f85c6172963e25a8caa3378b2652562ef31196a51cac72a33562eb74c88818b9c90682462e30f685a58b7d1fa15d96198b6c29e82f4efb3be88898b5d5568a195498b4c7fa2da9f9238899217e4cb6a7e45e9700380120574c9b7a58c993afceba3af9e123828cea7dbc91a7db62cf07281d601062cb3be8cd58b1c2ba04280418b0e0260a062bf6ac9d8a6d45bfb7019b661669bf98aec5c234c59a367e99a210499c9834c9ee0ae89fa83462b76d98c8a6e662b30fe89d20b962af18a884e23362ab3d189067bba0917dac8aa7da5a9b6a6a2aa10884066e662ab6fa84166d641b307a81b18a9c89a22d823d7b4c8a67b4430b0c28319836c9de27ba0da2b4a1058a8cc0678283d18a7c2be0ad856522cc8b22148532159629b1be86ee28e9d618a5c09a77ec05e03a423b2448f4607486ce08e4e4b21189623924ee77e48e222f64c9f3198ee5324c8f225a86363119dfa1aa488b324888a32762871fa8a9a77f62832e29f9d867d07241b9e05861cc66861619b40f904278161872d8a15f33ca0ff7949f91394c24e39460f7237a281833cf8a3e380410fac1f203482390f9c3ea0f98131824c1d27485fd3274a0917d4c90a20689b17b5cb1a2c993097b2c8a226c5ebb2589ec9460ca9e2a691817adc35683f4d3325a8d317a8c8fa7f45dff2369dfd0c2c2b60c25dbf31c8efd07ec1fa0a45d8b101a0f5760ca7e8335c6723e9ea1688c95676f5a1f0e19ed5686ca768615a0b2c2a19d679c0668574cbb23e9d810b2c99e32e42a70a982c93abc2ba3ab59a72638ce5623c8fe623590b16181f686f51372d89f5e33b50ef79287fe39c8ec62f750eb2129d891e1c7ce19b8785435c62627f89da25fa285430d04a) (ReplayFast.packedGroup 6 0x737875167bc1d23d1858e08d80de01aa2a9193c1de1934e4b18d87ea2a688de264824e32c9f0e3c68f1e3c88f263929eae3b18d6a1c086aa1ad866a2249e2e0a246cb1b386ca0f480830209f81391c0c6662492b3918929643c57658858fb177a17d63bc9d22788ad1579c4f657958b71b88add5f0c07a8d2574327489d6332563706b8531075c1d649f46132a6861130de29230d8c4e2738c8151bc30e0c480ae2a252931d09d327d8528f23f9dba7bb988d3bcc13e861465f1b38ef2197527f0a1a045494ca4e7d5523b1079af11d1c5ca2d4473b1ce89161d1459b643927d075c1d616698f9462dc3204c810267b860e05f9bad184c4f67a344eb595948e5ac95562a687ea13a459b0758612166a095461c29645f4e0f2758cca79e48732e98a9e505459b310859a8a447431b29cfd166d29218c8b1a2d687ba3c48d1225a82964819fae1d1430358e824e8b89559075c6124a48b1a25a8726075859a1d08c520c08e0e1768872171825e15a8ba606d8b52698843e3be8ca283d8cd681a8f023198e628b2888a23e8a9e4614efb16e85ce7274e0f314874225d92922e98e0e34489b62b79c8e0a59181383c96a06d92922c690a6462430331492922c681b625a8efa7249c2e3448e0e429897606d85ce0c04efb1c9896a4a48ba62c68c5209d874206d8b52698923a3448e0e097843e17390a63be523b25d8ba626d9c3a2b780ee723999608791811d0d2922c681b625a8c521d09c92344923a383430325a830148ec1de70b85ce4299625383cb1a25a90a649447431c9896a4a48ba62c681de09d8b52698851a1878d12429928e09785ce10f8ef90c0d23a2379e6e83d8e322ae89223838eda1d0873e18d87ba7d183013bec1b672785ba3288ef94a3c96a2c690a606d92532c69189492c8de79b523b4a785765c6518b4928caa3bee0f681a48731829c91166c96a18481b64a481d61668b1a4628caa48e887215a85da3be523b29f974248e943e79b9e6a7a8518b83d8cd64a3946e3c08e627a84efb3be85ce429a05680b97dd21cd25216686124a48b1a21ca2ea70b4873494859a18492922c68ba625a872621c85e64629c3a33f860e70d9bb62ee9c2228c974689048730a18871166c1d618492922c68ba606d896a1c981de494925a34696362d49c2e17985da16656372e98d1a0778a7e14685e61768cfe1669bb670d8bba2228eda2ae9e0279b8cd632a9741496c1de7c0861e5f09c91494c1d6314459b7ec859a32aa0f65c3459b7ec857632aa0f64a341d7184859a3c4860a0754e1313fa2bd2bfc79e25443035bc9ca649941d73c48d124a48b1a25a83022bf81d61e6c60e4299bea1409431075cafe212897e07589963c48d122d6830209d92922c68ba625a8726772a33e18390a6384825e17385d2496811e11585b625487227d4879a2b79251496e33e79e81327e880222738a36038831662d9431384c7ba25a96363844aff212897e26592922e98726696a2922918afe2d18afa30fc26e25443032d687ba26581d625f884a4a48b1a2e987260c0825e30fa29218c9ece3288952043813214685d21738afe70b9bea13da1252bfca462bf8b4530fc27625f83020978f1226581ca075884a4a48ba61c99a5a772860e17385d276b8c3e04798ee11585b625487227d4925963bca5210e9fa216e4c3f83c813279e80227e889ce28d831e0f143033c48d1223f90d62d681ca075897e21292922c68ba625a82861c99a4a8a4830263b90a630f924a7d4a16239443032d48a46146811e2d1865e27e86ca1b383020105a4b1ee8d124a48b1a25a96364298e133849a49589d20615d9625692ccd632a9649496cf0e7d852538d7a12650ca1ce5894c3f8a4865e28e8e3a720459b18492922c6896a166822216485ce8d64873429a0e1193c51a187459b18487264a48ba62c6859a193925225a828642985e6838464f70c9a5a70e459b18492922e98d1a16685e6494459b18492922e98b1a496859a346896a1768ef9166c9021a18d1a25f82861c9887270b8e762d49a6219385ca2d19c0a2c085e61769b6a863a09e1669bfd21cc322346885a0a1872621c9a5a7729c1209d9a5e6b2a0f2294811e3138c3e17b85da0ff9a49697c05a28b863e37b8d820b3525b2e98726210925a69687fa706525b2e98726210829670587ea496575328c8ace5d1c9e22d152937d99a5e4a4a0820a1a3563459ede5d1852263e9e615d1c2868d589763459e9e2269a5e4a4a036820899663e85fa71882868379eda85f816268986061779bf6092947e1029ba14a4c2868d592921729f665b8cd168985293697a0820a1a35606d872680c8b525d18d1217985da5b89752311951e4a48b2615d9c315d4c7262d49c3a72485762c991a95d1da5e80ca2ee697806e07682868d581b68209a5e80ca37681d806e06b97515c4c96a5c48c46547974677c97e981dc7262d4896a171a2f28bb8f0a5c48e363449e6e7248b26547603382082868d58976345a03626e8276)) (q (ReplayFast.packedGroup 6 0x2b18abe0c783c20ac82e6047868e7da40d7174824607c88c622d85a2097870220d871e2548cc60358ed21ed40d72e48bf22a183cd029c8b225d890e26c9fbe3458d1226580d603681b607181d207380a67d482c608980d21b086e21839a0e26482861c985f62c18ce62a78e4a047804205899d9392dd1684b9746614879b2a283190c2c9da27a8ad10b1dfbe3448d1622c80d603681b6074899625d890e26c87ba07380a67d482462c188b61c9a0da3bc83ca0479f6a09b90f1029dfbe18389927ef8d1203681d206d80d634588b20b181ce25d890e26c830a51189960898ade3148726339a21a02980a220d8e4a25a8b1a6149d6a1e69c1e15ca309614d7466148c822334e4b5b696ae5918e4a59958536b99c1e0ca9b35320da6227b8c815d1d8ce62e834e61449ef27397450c2c1d206d92590b1dfbe3448d1603580da07481ce2b788b207181b6243824607c82c604789ee60a860e264828617d830a61dce96339582b0ac9d662769ee527bc1d206d8b050b1cade26487262d49d167049446339a12e8dca36d053ce966a393f9036c9762439fbe34589961c9823e08da2a607a81f205380da1809e222539f2e1a3a2c673789de0ac816f27e8b461838455053c0d6243823e07c9dfa08d40d722c897624389b27ef8d1634489961c980d6692816e08980de0338836683814e047851a1c09e05053c60e1c999ee06d80de7048b520899a0e03381ce0c882861c085f6781871e737814e76d89ee0e583ae684895284b98d662f9876616989e60a841e0b149ef704899227b5a0f27a89fe320a2ad27bc72604c81022d4a12e6979bda05f9a0d05bc8b203581ce06d872667b897624389b21ee9fbe3458d12265828609188b607c816e7d489ee047851a05885f6676868e7b959db0ada0d143cc9fe27d862e43c49ef7048ef20f2c9621c9a12e7cb8ca283d96da808a05e5a6416f243824607c81ce7ef8d16344897626c89960f28e0e27b9e0620d811e05b49ef27789ee2b3416f23188b67cb81325d0810205b9ccd383c9da27a8acd0f2c90e09181f223181ce7ef8d16344897626c9cca0f2811e1469ee60f3862e17d883613284ce1ed43cb243824622d81ce7ef8d120f283d20b99ca238343cb732890e09181f223181ce7ef8d16344897626c8996144883670d871e676813286e81020f29d5e1ed5a4b09d80d51c7c62e1c79e05684c9427204ef35ac8ef25a259db07c88b62769742781871e25440d71c99fbe3458976243899608da2a67e580d60378602788894e7cb851a1c0868e73759b331496ca525a2ee6a648b31739fbe1839c167ef8d12345990a09d858617788b15c4ca9e3148ade8b584f27a39bde5b6947f31196b12c1d6ca5a996ce25a9a4922cc1ce07181b679c81f6243824625d89b226589920a1872609b88b27d480d21b88b9a05a8b063398a9e3bb811e8669a128674eef0a1816a2d49db6745a12e6a3947e6834b0706d96ca41690565c4811e78148b302e81b626487262b7a21a8a5883600880a602888b23bb8b0631f83fe2e4925a5118ce68b584f266c99da11d9b4d496d6a6509925a5975c172439fbe25d89b23448d1664281ce07181b607d85860919e7226582861c9858a033883618387021779c1a70580ba26487262d4813276d810271e839684b9a5e8b59b926f6846268355232c694ee8a1952171ec8b271e810e720ca7a5d08acd71ec8b20f1810e5d082e570dc25a737815e5145c1b7ef8d16162872625d890e26c88361619e72344990a07d824603381b60a185de1c09c12705c11e05794527815c135c496c9514c9ea18a89f618ba27d339d42e5078ce650c54472a68a9e511944e3399451697ca9a38e96563399665496c0c61fb8aa677f475310ea0f11c0c9de27b82b60ac8ace0f143031c087520c096be5c78c521c9a0fa2c6925a6979c916ffc5725855a5f50da3666fd43030c096bd1cac8de7a043030c087021d48c5269785e66ff856a1ca5c0b00381311cae0fa176961631a96a22378c963b6872a58e5bff83e861e70e852658585725085a5f5af8752314870283e83020a19bfe1819bf670285d281e818a0409a5e6655c0b1c0875283e8c5207583026ff85861819bf6163828617d9d2281e8196062811e12f84d671e99961368d616ffc96a1878522524a1165b05a5b15c84ee6ed4e531ed8bfe1eb4e430409a5d1c0d6be1828701358e29620781611cac9920938caa1ca47036968d1a1769a5a5c78b1a346875283e896a2648cfe17996a258e961621188de0938caa3948c6a079872a1c087063588e425a3828a19aa2f96dac4426795a5b1d4a0fa25a81d63439a5a17396c25a896167be88de3c68f1e2ae8e6249288627b081b618d942208d80de5965a5f026815d696cd0e1d489925b096a28c69639692defa237a3390c0d6be17285c625a85be748963a5248caa1a48ef637285ee0c04753075872673581d617e8f46241a092293897e8a281d208d823e01a88be07c897e1728c4e7e88a02) (ReplayFast.packedGroup 6 0x7169ade1059b852cfcb3e2815bfb0fd85d20fe488375f8e9d21fdbfa220887e1dc89027d5609733f84d62e64ec31cb869a18e40af22a855e02b40b31b98ec102bc0b20c680ae23360933039dd5820e20e0b34013008801203a5a570168052695607b2eca22181dcbae888606b158a235818c6da2b7605f0ca82cd366cd9a36aa0330be80060f8467b244867a01080d21bb601f345a035801de524325ff70529feb24489827f9de0679b4e07381873d7ecc09a84652df0a792dd197e2e63d18a4e074897e24182361978b597ebc1d28265fab65d86a270f5fa700e801e04c5fa30168d7637882a62c886391c6c71a1ed5f9700980320595f9350b942a5099432669941d27bc9ee7755f873649d6628f86f57e0c1120ff5f770f483c6028831d7dbc8de23a96a17d8cc668075be323a8a9a7929de632348c30ac88c27595aff01982e16bbc2ee508592f6c89afe10684126bb541704483ed21cc8725058aa65975557555954632c992d6f5df626f88bb66f55f632ef8bba71c5f4779487917c6c24e0798289192c982192564f1fd88025935f032838a661a98bc22ab5ee72858e7a7b6c63a7b3cde23635ecb28b8d760b35ebb25da0857aacb0e0fe5ea70a793697a3c9a20949ce17a1cd123c45e831619e7179ec94e0959b3579be08617e9de91ecc2527d28291122c2ee12246831ea87b21a0815d79ac08e11a82f96b1daa26b1833e69b455331c8551798cb0e0fc5e472128852316478f1e4878e2239f311e5ccf2794879578fccbe3414b9f1a8863916ac5aa2e75e3b3458f1178bcb120fd5df338f9e5d777c95e4965cbf1f19f913e9c8d672f43eb2369eb9098c9120fa41fb09881f90c2c30a3e95dbb1f89f85263c98e7e94dfb2369f191efc7be37e5daf04f813a56f465783b86560b95d6b3298cdd44dccf22239135757c56e3b25d332d78b7d3a5c99a1c388163a58c5d748c0de73959db2a699d973fc7f27db5ce7244a1060905ce32139fe9715dc566e0840e6f35cd72579de1733c0d27385ccb8c2962137acd4637a5cbf2558861496ccaa2c792592b2caca1ba5c837039c321069b6d5cbc70e5cb5c1b266870e205a1b672f8b3e2ce9c1971fc70e7fd5c7b3788e8970dc0c278e5c1f3118c8d2dfc70e2039f9d192c8161c3a1b626686722df9c1a2cf864a72f5c1b28186fe7915c170f68485704c70e2059fe543bca9a43b45a71698f196e4dfaa21a5b3722d81f278f44f313c9e8d697c8a67dd5a4b2a79ea5169de661695a130128a220b359db02e86b1054d68605496b166ccdd636658cf029945962ecc667aa587701e9d15614c0a6493582b0cea2091abc66e1ef86ad5d1c1e67a1572b2918a4239d48b32da88b15c4c9e22d255233c78e6232354bb7be94477878ef14a3c9fa2d2525b1708cdd492c09a010518b237a005415cc461fa4e232d78e213b3c7627e3493324483ea01048c32768041195c65622040db18d80da3b3466b19a8b86208893224d87aa2308d053ead2321ef92293b3c7be3b34ef325992493bbc6463d14e9722b8951393c8f22a6866e2118e4d392ce4a5d98aa65174e4b2a78a9a5104e2325c88127b28c5d384c81226c4e0324389b1374cdd63614ce72578c8323aa06122ccbda38887911fac7ea22c4bf33d1a2aa074806a08d40db0368bf131fc6362fc48b325886362a688b12fcc8de25888612c1c0de7774ac783e96bd19dcc7e19d4abf10e9db522cc8f222c499304e813e47148b32188e322ae9cf63b69ce51c8cb121c8473b31195551c7c8fe76e46cb8bb96c919ec62a19e469318c873919fc97623f8d524a3466b342a03513acb1a33543cb1019add0c0ce0209242c728c8acd089c96a1a441d73118cd9053ccaa25a8dd1036ce1e38c40a707583027ef860a02940d727e8b4611540a77ef860e035897602985a207381c606d85c6097872673588b27ef8d16344890e26c899626485d20368226683814e04783ca13a80d21b09e060b182b28b644eb02e87ba5c48ce50f2c1b649680d24159e050b1da6261c8c8214b88ce25085b9053c1b626487267459db604c8022886866a7d486e23398a9e3bb40db26480a61c985c673580d6174897616881ce06d88b224389b21ee9fbe3458d12265828609188b607c946e036811e60a815e0b18ade61d814d0b1c1ce8369f6a0c2a279053cade20d8e965148faa78140db26589921c98b527459db619a80da7d48ce684b83ca584857246240db2b7944605340d71c980a61719cd625d85a207381b622c890e26c9fbe3458d12265860e03585d202e822603780ce683870220d9e061c7811e040810a2d480da0b183ae19a867e13aa286384948119ac7262d499b10b1c7262d481b609789920f182e672889ce2758b927fb87b616e866a32882c619f9a5e8b59bda71f84666e4467f2c895210b1c9920b196a65b396ca21188de7e942c752e9729036c31e19f8a861ed40d7243824607c85c6735897616881ce26c9fbe3458d12265828617480d61b2a106)))) (q (q (q (ReplayFast.packedGroup 6 0xec805e0ad80a2687822a08c879a155856206ca2ae010491b0e29e41221cdf234e80c9219deca3a247cf019a25d1e5c06a7ee479337a81c1196e2aa196478f35b8f2a3598e1e04f8b621e3463f28b863e054dfc20a9414701780e5036c1ee73a813641a8c9603681ce0718152414904e5a3814655685e217585f2585963a5b08c7232c8b6e33d8f223878db21229422088a262596878719b87d61e441531e5815203681d206d85f21f787865b5479717a85d617881521f780da07487ce5aa964258788d625587951f3c7de33888ea7d88916555878b1f78b6e7c98cf22468885054c15232585f25a780da074968a25588d61e2479731ca109054cc9617c969e036904240f81d25a28956235815259481b61ee87f659b879618c88663899e1217885d65839dee58c479707181ce0488679054cc96054879617c969d1e5cc9605480da20081d25a28956239878b5a68ca68298c72178960d054c0da074964606d81ee73a813686b8e663728e16784878a249892217585f217a81525b690ca55941531788796054964a55a812e83794a11e5de5e43295411e1d6b261396d9036cc9641a85d617c9fde40080da59a96c25a796d659296b25b688e659187ce51f8caa68887e639a96867809fe23ba40db325900207b85ea17c85d6178906a73a81361e1968e5ae955a596963a40d80da5af866e8158b6e04b87965248926373478707b9fde17a85f217585e23259cea04d964658188e61e1969658c9f6232c8802829478741c95625878c721e156077f79646325900217a85d6178954a581962a5988c725948b6e1f7a27e2458885400c5ea4005647255964541cc8ea1f389161e28e163878e663c889aa2469f0d245c8ea3198922245a0a541bc12e59d503741a9fde5a840db216968e5ae955a59d8ac65968b6e036500307b9cea098a119325c1ee41a906e4009cea0529f4e414904e78185e25858c725af9ef63c78e623c69e022ae9fde5a889665ae9f6e83e918a7789ec215a85be50882363ba80de3259675400dfde40d85e241b81ee73a814a7d39072400906258796aa7818c72235895682988021fd9662705967d400d03677a900207b9cea0529f4e41288021fd9e065959c1659c5deb41b90727c38f2603c88ea68889aa591c95e5ab5073175906e3299645400d03607b9cea0529f4e05688021fd819641c90025529fea5535c172449de941cd03620087f679b906e31985e274690723c7960639889127055e6f17581ee73a814a7d3962a40a9fea58b5deb2609e6d41cc7f620087ba40d906e07b9cea04d9dee3c78f223988db270588a2244964e04b8c5e41c9481705d06e31985e233881ee73a814a7d389a26839e0679b9dea260856a462968140dc5e241b81ee73a815a04d8ffe40885d64099dee3c88f2636c80f27f7904668888021fd819640b90362df812e2d79c163ed5fdf25f81d22419e6d41ccb5e705506f7f7891207b9cea41c814a7d3815a17c906e55a9e0677a9e6e182822218196da25f96d650c947e314a30d7f7d0727f785f241b507317c90717f7c1ee73a814a7d39e0617c966a41a96c207b9cea05696da25788e655a9fde13984ee528943204b99ee8a05fdf07b9cea41a96c205696da25785d6239814a0949fde7838eea8a0d6b25a187e651f96d57f7d64a55a85ca18085fe0fb9fde528506b5119069591ccb25915f5b2379f333118c667d64d3f3c88d3e066544725d90a224381ee26885e279b9a0e06d81d2789906e4179046511902141ad06641a9e25325c86a31f8c9606d965a15a890e77a478786b8b6e3998e167849f321e1473723c8c461cd46af18d86ad7c1c95a1f09f0508ee2e626582397dadf6a091627f2db8cb233d60331e88b993a7c8ce1b182452e7ca162e74aef29a8aee11ea03129edd5a36797722718e9d22ec8ba22888c622b8a7a0ee86c62b561df0bea1de2aa464725e86461de627b7179b8611e9b3177dcc4677d62630379cd9122c4ee1225f4f07c9f4d21dc83a21d883d327c7e2327423b08e8c51890caba3bc621b2c78dfd762d33218d933d36ec1ee0a448b305088b130ecc465a2423b25d9e762438f4643581d28b98d5236e87624948a0230e9d8a08e620f6cd934d430d0c241861cf4d39b364d261bb07c8ee186dce4a50a97aa2a897695c4c9ce5c4619f7f49f09762c97607a5b37311933d1b2c6ca5b1473b1ce956507ac1ea6cd4aff0a38afd6b6dada6de9d8a6d15adb6a99ada1039a85823dc0e6b7832a6cc5e7b24181d28268f46783897e08d823e823806a79e552331995227c4619b7188c8a7135c9f06b9c9e1738531511d4467974dfb18d8df9863c46e2de5f272db81427c98cf57d1cb627d19f3572cce167849cb22238cf56f8cc666f8551f2c98b1a547618725c8e113fac96a3fa616315d9e4d845cd1620a4dcf8378dce74660f77e5a2c1837ccaa170a2e1836c60217f85fa6ee5f072db870622190c9281df0628160d30e580e979dc90e79d40d307c80d27365d7f) (ReplayFast.packedGroup 6 0xe802e30d501b32c8caa44e5017189862e404c9821de4eab26589760979ce1384c636660487b2418879375c3ae6bf4c3773a85ea0594a132c0a1c9225c4a23aa48633758da920add4e78c481b28486a21e4473310c87cd1adc3a68cf407f17a855201f46ab27c9a628694553036913501fc5ea01f95590bac07e41d886217c81e217585e217a88ea25782ea55b958e2028c728bd42eb078886217c85ea32a956a25788ea319a0b1078c1e201f85ea57882a27f791d5078c82a17a95ee17a85f257f85d617885ea078958a56095d232c8c72235a0b50a3c44687041e301f85ea578407f17a956601f828e1aa85e217a85f21ad8f12182860e218855255a8b5a20682ea07895721cc9575154cb5a24289a207b9f721b086ce30d90e90bad1c21cc91c5078defa3c78dc2398881a07888fa15d9ca67199a4a1548c422a582ea8a486ce0f394061c19401218c82a17a955d1adc6aa20a85e217a85f21ad961a57c901240595ca2379f3215d8e111add4ee32a807e0a386aa17885ea17c86b656195d656d8c6a23789663118b1a6578cd606d8f0a3c08e3639888624629a4a3239ca618c856a5028a9674891d91adc6aa53b8caa01f828e17a9efa3c68aba78086b63bc896631181b633685be7ae46b756989764c09f5256e407f01f85ea552428f01f85ea209959e53b807e17c85ea20995a21aa882a5669f123c69e021ad9596259925a0a346b753b807e17c85ea20995a21aa882a5669f123c88ec62d687ba20495922d8987e0a3c12e51e407f17a85f201f95fa17a85f220a807e57c86b60a395b641595fd0a3c5ea17c807e407901a0a39e26476428f25c85e217a85f201f958631a882a57c8a9a20186b6236884607880c215d8896571881226e89b218088a27199cee34a828e795407f1ad882a17885ea01f961a560957e7be8c6638f900901fc82a17a807e57b85ea20a807e405901253b9dee3c78e621ad95ea3119ca6384de26473407f53b9dee3c78e6231c807e85886a901fd4ee77b8f1e7ab8e623c68aba31c86b6236807e17885ea17c917a57d8a9a793856a84981ee243a1be7dc81b602e88060fa94da7a6897238495c145ed4ee77b8f1e3988c721ad900a17a9446474500b2368a9a707500776e9e991adc07e53b882a17885ea17c95ca55e900a40195d61ad9e2647246b731c9dee3c78e6285895cd01fc82a17885ea17c8b5a3c4896e1ee860201f958657e95f22a69fde47680c215d9c6634a81b6821407f17a956653b8cb23c4860e182882a17885ea1aa807e55746ab17a956101fcb5a1ee88fe1a19efa23c8c662a68f1e62e8e627ab8c8e310a2921c7863201f86aa1ad866e02e9f7245e80c246e517b15c857645e91c6204929153bc5d617a954520ad31220a94eb25da01d20ac2524c48d1620a8292539c8aa7ed54e365194df05f990520ac82a17a9f964c48d1622485fa3c489768b054db56d95ae56994ba56c482b4c48d1620a85ea25d9fb680788aa73a9486535c102702a119521c5ca5b8531303685ea41d91370a891b541dc5ea5564ff31829fbd3fbc8d68294fdb0d39b1d3f5cc7231a95393f4c66e1f48b627d79f1d3f3c32a6ea4fc754b80a65404d0b254874e7cb466b3428669381c5867e648932438d167ed478f7848e162d887e244d428b3f190760a2878e20990a225d85a27eb9f5206d8e06542950e54199a653e478f209878d0a2cfc620990760a2878f2699ede54b95023f88fe60299e264c2428b20989767d49e761ee90a23818fd23f394ca542950e53d950678992fa04f824e1e39f462248289381c9a63818fd61c18fee3fc953678980a64c44fd742889a63fe8ff654e9e2602993151c1cca61c14e072698fda3f5951278980a64bf470725a8b1a1fe87062d89cb23814fcb034a1193f1d4ea3f18fca41d89a67ef90a225d9e7653c87ba7898d1653b92f653980a6536881208e94de538878e04f99a606d990a16894aa7c694c54c3dda687150775208826521907617c890a25d9ede7d489b21ee930e54f95365458c6617587065358cb27c996994c3d49625a85e217c8b1a4c3953a52f95123298c723eb530f17c94a252293033198ca63fa507724288265ac93124be89767b79fb625a9f524c3930a7b58d124bf93161cc9f3632993023c68c4641d56b3209829626991a202991ad5a6c5ea51e568b25c9e9159be13a83b564b4c2930e2a692f558cc6e2210562b07c8245581c5de88555570789d5d2e7c04e2e755436c983566c250cb05092fd41cdb0e67584766d1506b215884a251a2c140dc4ce88a406301881d91ecc2521ec900301b82813cac63665e4eeb25d89b9389cf120774deb28c8be22d24dcf47a8b2648047431d88741372ca3a7d54d6f129a205011c21a01180c9359c8ce1588799325ca5a2ab8e86756847a39e4ab33968b79249c90639d49230d289210bfdd5a3a48d3a0bf8ab215d80c9248ca661a8804e2879ee639e8b2287847930159d95155c85e1e4422b027822a03841b3)) (q (ReplayFast.packedGroup 6 0x61e8a42622841e15a82c221280ba0f490f61a88666624513718398a9447c6e277e4ecf1a186a21a998923b3989543dc57e61a9eb605d98a21349825290c27660b821609d856a8a98a41355d89a75b98a5290c57e61a8d56608827660b884a47c8a420e1917e0d7989a86c989221790e26294a4315f986a355982202882b6213885661e834e45f839643d8a426278422017a23a4654d5709d982e15f986a15a884a22d889a02e835a086824245f91f235598a6217989243d838a61e80761d08ba143dd8a66268c8a47f4d57226827615a88b602e824260b821a0d6917e15f986a0b08d5605c9825355c0ba0ad884e21588ae22680aa040804201d989235589c262686f61a891e5355c8522128d560f450e328d9e4515fc57e14f9882214853a43d4dc706298212e8c192625457f4388d7e371832a21288562e8857e60b820a80950e30ca884a4388a2b2828a2a79198a5441c66662750e38179d920168052624982e19990e209d988943dc85614b50f3017884e215810249250e714f9021438c42a104989d431c89a48650970cb908f29aa1f666c8b79290ca42791507f27389d22e4507b200880a5d95053212a331410db3a723834a665502b00b803a057501f1fe880a5d8501b2b196b9401c5b689c4f3b0e18f393f7c95e23a9e167c84c7f3118c7d3f3cc0e50d4fbb04087a202a9135232cc0280640af23280ad3ecc04e7b94f7328b9fa13b9c4f63b94f3f0168f3d18fc05a18f4ec32878ec11f9c95a1f94eab28b8f7137ac40e3aa4a272bd8de91e4ca261e44fa30e4a24d16ac4c216a4f9f51482851adc0661ad4f9b110a1c1114c45280a472304687213e4c11a78b4f8743182853e0c8f270d4f772379b913b9c1428b447c71f18ee525ecc168a8465725e86553dcc05a1904f6f0a782a24d180da47e478733d9e521e14f672a08396581a2353d3c0a64d44f4b260897e7584f3f28ba08a0a94f3b0288d6d134c4d28744f372889c993aac46203da231386d1fa481920247f91e647b866e7d14e0f3868e0e6b183360d19aad386ce1a550834e0d79b11386da6e69a836a69d4e0f0c983323f34b432d092a21fe926936dca228714c37131a1e52e8c21615f45071418db60bd46ef4ef93da31193d50c6c6ee445430b02990d10a1c2862e883090a1c2860c28eaa32f831a7ef889230d431b0a1a28e171831930dc68e34642870a1902926dc84e43c430b3d9828626d8c36425897609489a2213830930dc5d63d94adb3868f1e3f449b73d9901e0a185d60a88f351abc0c21ab473732f899e18b884e0979fcd0c6c25e25d803e8b042870a1831a444829e3e1901e0a88f490c6c28616589f627f89760c6889242887350c6c2860c68f491cdccca7a387350c6c2860c692591cdc68e3e146ef31190f50ffcc6623aa1090bac5f217892910a1c59641089fe213803a27a89da00b82ea0a189b630d8e0e26589761bba28e345a11626e8c4a05887ba0ff90f209c9fa6148864e2b687350ffe116007803a0ff852204c43ff17b859617989f600e83fe3db47371cd8f3e3d382963ce4f4f2a98f720a58f4d3dccc466f7817e6854f3f0a58f3d1cdcf9a3e88f9e1cd8fb13dbc9fe276a28e312a11600789f685f90c25218b560b99a9a3ee4c3730d8e0f0ba89b68404c371a382e92e3d0fa311912526dc9b61898f460ba904227d89fe27a89da30d8b8e1a3829e442911e43d91163128d1a2d88c467254c374288ba30a7905126dc2ea0a1904200e802e058829e04f88921898f4627f89da43d80a6434812e3f78c4a4458c461709a261809a010bad4060ba47c33459e910bac7c20ba8f8e3cb82a23dfa1163dc8f2e189801e27f89da00b86ee8a38f6e0398f7631286360308c4665f49170a88f7d1f0d042407831a17c85e209489a2165884e43c897e260931240689161f08c6689f8f1e3c98e6203c89b641f9f0641e49b729f903a8568f4273c90f5245d01a44590e27c191391f0d08e4478f56439910631a85761f08c46339478b6df9b561079a951c1db726d2841e6a2431b09489a2165884e25d830b17c90f10bac59621382ea26589760c285f2401430b0baa28e41089f627f89ea2768f823dd8f8e3128c460c28f6e3838a9a7238d122e38f922d89c890c2cf823e3897626d88263448f721c18f910bacf6640785f2178891616485e227a802e245831a41082ea17a878a0c2491730d90d6178859600f89fe14d81de17890420ba89161e2c7de1e2491741f8ba2447478b1e282a23d5478b31989161e24c3700e802e22a8c35501c0da3d94acb240a13520bcc4645e46ef189801e18a802e2428aca20b86ed4a4c1ee683500709490f1387df122d88f1e3c89eae3878ec6401525b0a58f85471db866f4840e71646ef03886ed46ed88e83ca29145eccda7809eb1401c7e223c8a9a19b90052b2c62618a890a20b8ac944dc4d2059507717896191f9c8d61f94ba341089f600e89ea00b807e17a81422db8ba2059831e67a99f214f99b9407c1ee) (ReplayFast.packedGroup 5 0x61e806237141c321288ae22686f61be8762020406344d987a622800a60d9e0a627842601c82b237590f262698262f18062621836a070837e61a8a6611a853e14141c344d987a626836a00298368cf8d55018d89e622800a60d884a0e986b60188d92629982e6248cd249641bf212885622d889a01e82460764063019884a215822e076400b212885615f988620f800a018982d002c00a6098a4205f987901aca6679a400b00298a620f8852212838e315400b0e484020148ba26268a1a0b48d863978d72756883e15f9886002989206f986a01a83b2070406b2e8989a299833220f806a3618e5e35c9d5a212987a79a98260e386621a186ce0688bce625438f27790f1070cba26268a660cc81c26099e6a44d9879070c83e01a8ba2626884a02680ea1a186ce06898962f0910506fc84e215883e01a82b602880420478391068ca1a0cc8a662ab400b0e484020148ba26268a1a0b48d8237b8d7e3518d72756883e15f9886214885621787921a181c20c8838e61a81be00281a27ba988214e852d2e8c83e0e4840215f988621283be86c98920168a2e2e8982e43898a621782d23608dee34887921a181c303b820a0704ba320f884a15f924a6214a2b2519f7920fc83e290987920fd8222e8982220f8176609483f60894063b3989a28a8bf61a192921e8883d28ad8225018ece05d8a2a6095407608835205d98264a49406626940a28a93132fda01928ad89a608804a0d48a2a35c9d5a15f98864c498a1502c3921009409501c3520128a2a05d98263618e5e35c9d5a286a1fe6288fba61a8a6639e84f62ab52934a49406608540b1c987623cf9891501c18a61e53134a8986a1328fa14a8c46e60a529315f988624b889a1869e9d28ac3921008a2a7264ecf2128ecd492c856018c22e0184fb31a88fb10e4c392290c57e18198850e4c84a0e48c52629439361e857e621924a108989e0e483560c983526268a4261a43930e4884a199989215f9886077884a5078276217982d496c85e5ab524b527884a486d49a311948d0e4c3926268356622841e212857e48698850e4d88a107857e621884a0e4986a0c9921b07793f90e4d88a107857e62183924fe8352290d822156a23515fc57e61a9136290987a0ad921a609818a43c9821486c176061982262590f701780a20e5a23d290d13661e834e290988a107857e61a82b615a82c243d84564fe921a0f450f744d987a15f986a0ad90f6608921b43c817e60950f76269136))) (q (ReplayFast.packedGroup 3 0x133831d086c37e88541bf29a82f5018c466880400b002983606f8dd6002983606f8066018844e83b98a60869892626884a0b582760e9982e621885e32296a9086c00a60d8062295839106fc00a60d806206f988608683aa0b5421b626913661e98220db800a60d806206f988601c844e3b382d678282760b9a0ee3ad837a627982e28298a6624986a2f1881a29981c371e8aad06fd822002983622d889a15a81be60b824208683b262681c23b391e50ecc00a60d8a3e018839301c844e0b940632518942214885601885ba173852d0e3c8b62268245018c85221585326209136) (ReplayFast.packedGroup 0 0x90ca86))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,55399466),(4,26887657097),(17,4758338403678032390),(24,10492577332614666),(26,10351427526348303),(31,81454),(32,28507736741),(41,16265550367),(43,4151137043749097111),(44,4439755275991592073),(52,27026076295),(53,1135474566277193519417507),(54,81561),(59,26887663753),(60,220001),(67,17209723298955),(81,26883461766),(83,4403345842002458),(84,22343102517285),(90,27694546063),(91,1215865909859758560069795),(104,12674084645129765),(108,1050305606227655715263625),(111,10351840515870759),(112,5858627394517110824),(117,6849877880154925628),(119,55669417),(120,41744430),(122,2309849959598020439684),(126,41756302),(127,6838365632402564),(134,15828877396617),(136,94889),(137,26130198591021),(138,12735691428484),(141,24736245896),(142,59091609),(144,32125832838),(146,4006951485453719178),(152,27017947271),(153,27824827531),(161,105667),(162,30244114476),(163,31870771877),(164,21381065870),(169,20075359784997),(171,10278584881795109),(177,16524545215688),(178,4602165305551708322),(179,20079519484420),(180,20079520532996),(181,49631397),(182,30646816933),(183,15691170269828),(184,31316855428),(185,30646815364),(186,15284766064281),(188,10347922430381574),(190,10351220965264902),(191,132011080019599662562564086046133252),(192,2309849960699147671194),(194,7895344325378079),(195,12530342776454),(196,15829952975015),(197,15828877659782),(198,7895894081202784),(199,15829952974470),(227,28368253576),(242,4618311958440204843),(247,10492441102145579),(248,10492233332577802),(249,14043917932164),(250,23376050819604),(251,12805221734026),(252,16105367754923),(253,16103756617354),(254,16105367230090),(255,4476743355244603),(276,62214309),(290,10633246907585038),(308,32122162831),(310,8385998717784711),(314,6849877879489345613),(316,2292093699007471145),(333,16655125669522),(339,15406063711789),(340,23395615278),(341,11442970374973956),(354,27025822361),(358,8316176096614425),(359,4088820295309897),(360,57767572),(361,13484006354736154),(362,32125048458),(388,4476745499578927),(389,4403826936893200409),(398,11406618723912196),(399,2960444330364965),(400,11406619798702596),(401,8318177032639689),(402,2226568868008444118170),(403,17620689574569),(404,55939717),(405,7508381876430980),(406,14045668520580),(407,15490524213401),(408,15696547383940),(409,62236869),(410,34288812751),(413,4169151857939541654),(414,984109663875323186975876),(415,15490524221588),(416,4294759446740548746),(419,32271336991),(420,22841335521357),(426,1149752346190932310842020),(427,5911824787632853529),(434,32267889264),(443,7895889114087454),(444,15970888681608),(447,8847113526539938),(448,8458017938952867),(449,1921854294739407362602),(454,16386830994574),(455,32808217236),(456,27702433451),(458,2183901959383445524),(460,15691842144905),(461,34279360187),(462,14591914732078),(464,31327619716),(465,32274487485),(468,32928254613),(481,2292129227782001166),(482,2198555455845058501162),(483,55465271887),(485,16313948932745),(486,2051487103507484191878),(490,16383207118022),(491,14321487285390),(492,7754605910900374),(493,16383071587470),(495,1660426326808758280),(496,32405567641),(497,2039504469950226446),(499,15691842407049),(505,7984500742729),(506,4265295670975049),(521,59087561),(522,2217886914535896995994),(523,591423245648336684886588),(536,188203),(537,24817002629636),(538,11970670340647444),(540,16519562064489),(541,8601509584806606),(542,15146924716692),(543,16799419706004),(544,1913118077396995599),(545,5857215542374697988),(546,25854794059832),(548,63292057),(549,15829280312975),(556,2039291714448416815),(558,8460291593298569),(560,5922332856618116),(562,8424486197093007),(581,15419376679961),(582,8460291593560743),(584,1967268544432590345),(585,16797136160921),(586,295536007888346133676176406),(588,1857398283120910341252),(606,9058976878645896),(609,12803060560921),(611,2292232715553500703),(612,7259958248484879),(618,24202299093072),(619,17624591612105),(620,30256771280),(621,8952115813512346),(622,34418833616),(623,12814822678501420),(624,31319215759),(626,7011619336587609122),(635,16524545202344),(641,310071218169265385156247110810),(644,16309646347919),(649,32140284588),(650,55408788),(670,13689750181400079),(671,15421656855129),(674,8142874722520726),(675,28642218644),(684,7011549311978216494),(685,12674635349135400),(686,213845),(687,27425327748),(688,1737314577728799792685),(689,15421648726624),(690,32805065412),(694,14786179920862793),(695,32273436840),(696,8458015786717726),(699,5378642594998538279),(703,2309849960703854460559),(705,8494304916230809),(719,2236405857767107429538),(720,8459669884412440),(724,32274487468),(726,59091664),(735,31998188233),(739,8458844034624112),(742,17487022103726),(743,22279223282185),(764,14664681484441),(781,32126883471),(782,7473259904035406),(783,8811378329097365),(788,125652),(791,16383207119558),(797,2256064555841002057),(798,7444104811786046486),(799,11971292707461705),(800,2183901960056381496),(804,1155104911853104697926),(805,529930735412725432733193),(806,572496741761678349201456),(807,1173551973892907364400),(813,2365785584796439774370),(814,9023986706999321),(816,17271987721866),(825,2256065247200976952),(826,51304526966),(827,51304526958),(828,51304524910),(829,26267917806702),(833,17626477227246),(834,2309849960703845282948),(839,203559),(841,208749),(842,3479087575113048270856),(843,16311526184591),(844,13378666515167291),(845,207625),(847,26330309598216),(848,221969),(849,204565),(850,28506688165),(851,8459671107378324),(852,29584632453),(854,22280833894933),(855,211743),(856,2226603592021900333702),(857,1050361397559950229449862),(858,219935),(859,16447755603590),(861,201509),(862,203557),(866,20493313791503),(868,51728549),(870,3746602165178009931815),(871,199467),(872,31870771879),(875,213805),(876,217903),(877,10281332988987913),(878,21381067406),(880,215863),(882,31326310597),(883,14039202945560),(884,188197),(885,61164169),(886,32125832847),(888,201541),(889,187205),(890,20493046666767),(891,207685),(892,208709),(894,1071787896534285455880),(895,1044190260436247273480),(896,30256767129),(897,29039080072),(898,213837),(899,8175442374248489),(900,4618591512634364424),(901,211791),(902,2347067214748356456462),(903,4476745499316795),(904,30253357679),(905,34418815657),(906,16452052139151),(907,2256100635178203156),(909,219989),(910,8953350061617769),(911,196473),(912,23395376777),(913,9023160454255145),(914,4330647020657496652),(915,572496741267790260105238),(916,9058972856847502),(917,121515),(918,199535),(919,208745),(920,215929),(925,16797136956100),(926,20217631100425),(928,201581),(931,203625),(933,4512095445861636762),(935,1163855207281271477711510),(938,22276404709925),(939,48849579),(940,12530075127439),(941,51730597),(943,12991776540368973),(944,11407237869474308),(945,217969),(946,5588935808879710742),(948,23395376774),(949,2292234988140154968),(951,1155123526658519496760),(952,4439367835568378503),(953,8605121944111),(954,67224272),(955,28642218649),(956,23381431069204),(958,4512127189820978325),(959,26267916755503),(963,32946377416),(964,67224277),(965,15695473642133),(970,2143357926891024847368),(973,10281332988987908),(974,32124522121),(975,2678969353654309),(977,55937177),(978,30659676804),(979,8947705131089997),(985,61165193),(987,62972001),(988,7083641948377206821),(989,2183901960995908116),(992,3473900873864175456793),(993,31734471363),(996,27291900075),(998,61170341),(999,17487010552974),(1000,31321316519),(1001,23380216818244),(1002,1903624074043441050648),(1003,1173570164834440355405),(1004,3699591022661129),(1006,32132910735),(1009,4330645088989370399),(1010,7261818006876815),(1011,31870785713),(1012,6893260554543341129),(1013,17477863763500),(1014,4617889883009338405),(1015,4477021459104336),(1018,2292235056858832461),(1019,2292129226040584784),(1020,59077273),(1024,29577262213),(1025,7826077127374507),(1026,6777820217000372809),(1027,11565304672823),(1028,16245767640260),(1029,31730014915),(1030,30120405600),(1031,7895344994361928),(1034,26218151055),(1037,32125833383),(1040,4620286970451519529),(1044,17209721459866),(1045,4406376756714057),(1050,29583308952),(1051,30110171212),(1052,1737170469836129591343),(1053,32253993014),(1054,8458294943588940),(1055,17487022115502),(1056,51170310777),(1059,1035021001272032513551),(1061,529930752651280512196105),(1064,66962073),(1065,4477021460682844),(1066,302638770583028512721722202208),(1069,8458294292183661),(1071,26195163918416),(1072,55674485),(1073,17209454072986),(1074,3717028668949675023),(1077,56732355),(1081,12528837223975),(1082,8670639898856598),(1083,2183725488440119856),(1085,31327604361),(1095,16039733695110),(1103,15415752863784),(1111,7258858741051407),(1118,591423245649162930270268),(1120,3608801138037805592),(1121,22588444703),(1122,13237930111314488),(1134,15490522110117),(1137,4620002473168893997),(1158,14591647345196),(1166,4620000814746067501),(1172,32936923333),(1183,39909407),(1187,16524543875235),(1190,14589775378516),(1192,20218437193225),(1206,16519559434782),(1207,11566109999656),(1216,4477021459881549),(1219,10386267629963785),(1220,8425106686974095),(1251,17209454057099),(1285,12805221734031),(1293,32274487473),(1307,4006810749039628455),(1311,8951415983895157),(1313,32405549229),(1326,8744182524436),(1333,14183638325391),(1335,6624438387761672),(1336,6626775675205640),(1337,67224215),(1338,63292111),(1351,4330926565714339917),(1352,4476745908531259),(1365,10915890115400217),(1401,4583550494886379569),(1408,2346562809799903600212),(1417,8949357889516089),(1418,14868143214727),(1420,8460291059062921),(1421,32529540757),(1425,55624285),(1426,4330504357677389854),(1427,27432895057),(1435,8635318493599909),(1442,34418825881),(1446,23127153708),(1476,32274501292),(1479,16522770964557),(1482,16317309628629),(1483,16589230805679),(1488,34157218490),(1489,5588619149530911263),(1492,16524545202376),(1495,16520376848465),(1500,10351220562611727),(1509,25097518732815),(1520,31854774933),(1548,8178123507583017),(1550,7859057904404525),(1552,32123213455),(1553,8318861535430701),(1555,4406374609231892),(1556,1885176131572788641304),(1557,15897598187146),(1559,27425574532),(1563,11567326368388),(1564,62217387),(1565,23129574037),(1571,30254925972),(1579,9022548975573541),(1581,16524002021513),(1582,4476815299096632),(1584,53565575),(1586,9022548977207341),(1587,4042414439167709215),(1588,9023447031171117),(1595,32273978024),(1598,28502744728),(1602,30247039636),(1603,12523619512857),(1608,12956454058760752),(1611,3393192548852849190),(1612,8459669358826080),(1635,11565310743172),(1640,2180108500249846241806),(1641,4477021459884564),(1644,188199),(1654,3027738265770321285702),(1657,23801711241),(1659,28641940121),(1666,16447756654218),(1668,20080727443977),(1670,32140284584),(1671,23800393865),(1672,47270111824),(1682,13237654151786025),(1685,17618531535365),(1686,2253823627098438000169),(1687,33200091784),(1699,4185967233640484909),(1702,4403828865614538797),(1710,1626381700530844226084),(1718,4258024827678390317),(1723,7892857119333927),(1734,4617465615406617124),(1741,7469961369152030),(1754,46484105),(1758,8316453904472613),(1781,9023170136826479),(1784,2292093906378340425),(1790,31452124810),(1791,7893822558204457),(1796,17555867409094),(1798,1140123200426475392943258),(1813,2254760801820231104557),(1821,4620003849169051693),(1822,185157),(1823,16589230792334),(1824,4620002474242633773),(1830,10280714513697284),(1831,63530645),(1832,31586339477),(1834,8706509853774489),(1835,16868545252552),(1837,6597218146119605291),(1838,6561611630827821099),(1839,11759356201950734),(1840,34418825929),(1841,27836912270),(1842,14592988473910),(1843,7084723748284551),(1844,195425),(1845,13378805574976060),(1846,13837351070856),(1847,13353362459780),(1849,4186426006743361672),(1850,41757838),(1853,217929),(1854,4620287392188786801),(1855,11689679224095309),(1856,26883452937),(1857,63530651),(1858,5390253308685359148),(1859,27295045803),(1860,26486067365),(1861,23129574020),(1862,51304524859),(1863,203589),(1864,4186426006747558548),(1865,16796194261652),(1866,23801450149),(1867,31317905573),(1868,27836912239),(1869,59857061),(1870,64316069),(1871,64313509),(1872,44124717),(1873,45174949),(1874,46485157),(1875,8354875116201114),(1876,2217886738614036568218),(1877,32122948239),(1878,199463),(1881,30645766788),(1882,13378805572876348),(1884,59853357),(1885,161567),(1886,8953561618435246),(1887,4620002472362014765),(1888,15421656838740),(1889,61167781),(1890,7472852004801054),(1891,62223531),(1892,20079520534565),(1894,64349421),(1895,8812409389685402),(1896,32677140652),(1898,16104159270543),(1899,14179597565455),(1900,16036111404687),(1901,27425592964),(1903,26267915415087),(1904,16731107346604),(1905,4511425704497862283),(1906,125675),(1907,6903672856501586966),(1908,16524545476653),(1909,16524545215656),(1910,16172475043465),(1911,13378666520409645),(1913,193377),(1915,51304494647),(1916,50633439799),(1917,4477021454379580),(1918,26887656070),(1919,1876493624525727752),(1920,213885),(1921,6836921314907270),(1922,121509),(1923,28637738137),(1924,211839),(1926,12006615063509052),(1927,196437),(1928,30248350868),(1929,15487963053721),(1930,26267915417135),(1932,16524545479340),(1933,2198555448270330287631),(1934,63292117),(1935,17626476174523),(1938,24204447889481),(1939,13237654829437496),(1942,27425576073),(1943,51304528439),(1944,17273598859435),(1945,213819),(1946,10351221367918095),(1948,28636704409),(1949,59089049),(1950,1968079664491716494489),(1951,3027449752200131940872),(1952,55930521),(1953,66962133),(1954,196465),(1955,33612203679),(1956,34418833561),(1957,23395376773),(1959,34418833624),(1960,13237654560985625),(1961,8949358694810166),(1962,17273598334602),(1963,215881),(1967,16248049867460),(1969,4618312095880732201),(1971,166695),(1972,33200091796),(1974,10386271933336068),(1975,63292105),(1976,67224265),(1979,16863704746628),(1980,4620674970575816908),(1982,51304528505),(1983,6836922120737924),(1984,6489025786398395913),(1986,16868546303148),(1987,51304526969),(1988,51304526395),(1989,14045661966473),(1990,19661703626254),(1992,26267918594670),(1994,529930807648307352983592),(1995,4511425704498387076),(1998,26267918593134),(1999,13764333998724),(2000,13770376155782),(2002,27425578628),(2003,27824829063),(2004,30256766665),(2005,30655221957),(2006,8744182524472),(2008,34139075191),(2009,32252157983),(2010,1995749638349062213764),(2012,14868144796296),(2013,2143972110662565974692),(2015,41759374),(2016,16105367754383),(2017,3898195765886259332),(2018,3699790403672804484),(2019,28507738309),(2020,8953351683198996),(2021,27694540431),(2022,14868151087752),(2023,16383207118025),(2025,53577388),(2026,4618595092899598908),(2027,55932569),(2028,27694538377),(2029,67224280),(2031,67224217),(2033,22347263265284),(2034,4618172045046598153),(2036,64345812),(2037,4331880818486633127),(2038,13238067549745208),(2039,55918233),(2041,2033039795108220048518),(2043,16657541588652),(2044,7191378912387628),(2045,979424280952594315419270),(2046,31452649643),(2047,12956591496142895),(2048,13764332950150),(2049,23038102380079),(2050,7335808347709413420),(2051,15416546345009),(2052,4476745896717849),(2053,41480217),(2054,8460703375923343),(2055,32405567695),(2056,17479207285367),(2058,31854776485),(2059,4406377427791892),(2060,8953355317894287),(2061,17624591612111),(2062,17475986583577),(2063,41496696),(2064,41482265),(2065,41496700),(2066,16103756617349),(2067,30106267768),(2068,32253751408),(2069,8952248132759136),(2070,8949357888204312),(2072,16524004139688),(2073,29493698801744),(2074,17005032066697),(2075,14040012199961),(2076,14040019564620),(2077,6561154026619312172),(2078,6561154026617987628),(2079,4477021452529684),(2080,2003119425784651268),(2081,29577264788),(2083,4618313347086972969),(2084,16317849100968),(2085,17693180533903),(2086,55932564),(2087,15418168782906),(2088,7893827538960438),(2089,2292129226040586320),(2090,39907425),(2091,34131213409),(2094,9019316715674149),(2095,8459663710412896),(2096,26885042248),(2097,27420301343),(2098,27421913164),(2099,2851421384130754590),(2100,8211725042388100),(2101,2291987938796417104),(2102,49573936),(2103,11056490701675034),(2104,8952244919663712),(2105,8457054523023403),(2106,2292093695784411183),(2107,32928516740),(2108,32928516757),(2109,2032968161515367116943),(2110,7895884685961824),(2111,13483184410630670),(2112,30115967007),(2113,15969947823752),(2114,2291987044771078203),(2115,14039199818264),(2116,17617465145353),(2117,63292109),(2118,27694538374),(2119,13378666921752635),(2120,30106239001),(2122,11836422675021),(2123,27425563245),(2124,53527133),(2127,24469106206),(2128,4620181701090173071),(2129,620110290868098563024445583),(2130,3735817413582200452),(2131,24204447887437),(2132,125635),(2133,125603),(2135,2291987936511302158),(2137,24204447889496),(2138,48589976),(2139,16524007557193),(2140,3500750622851404937),(2141,16448965925035),(2142,7894104549644843),(2143,28502748312),(2144,6063264265689127),(2145,30255718093),(2146,4619860497102043693),(2147,3377775690885187002919),(2148,32123738283),(2149,4185825808144715817),(2150,4620286973400348729),(2151,16868546291884),(2152,31326309001),(2154,24206058500176),(2157,8458294962213452),(2158,4439367835569164935),(2159,15486618512532),(2160,31319218341),(2161,10280714513697289),(2163,28495637022),(2165,27426903684),(2166,14177456166025),(2167,567718890720012741398022),(2170,9059870506851502),(2171,10351839440555526),(2172,3500680253165605508),(2173,20218434833935),(2174,6489131755068493864),(2175,6489096157701104168),(2178,10351839440555529),(2179,14589767248414),(2180,12530342776457),(2181,15828877659785),(2182,591339927997978620484104),(2183,3377775690813640562191),(2184,6561189349643294764),(2185,12530342776463),(2187,3717096917742968366),(2188,10492439491008010),(2189,31320526473),(2192,28672830777876),(2193,31317904009),(2194,16036111405223),(2196,9022547332191781),(2197,25010198699),(2198,16522780684400),(2200,13837355266710),(2201,17624588187817),(2202,4257884074858010149),(2203,4257884090161715749),(2205,8176613294420616),(2206,4620072841106716719),(2209,2183723905202792456),(2210,29583836825),(2211,59091651),(2212,32808217284),(2213,26887659145),(2214,1996074744839839223940),(2215,16929735394966),(2217,28368253588),(2218,14664681468548),(2220,6556135953077380),(2221,2254762350482360162346),(2223,2180108711771348426797),(2224,7755155661992082),(2225,13354568060036),(2227,7507624615810182),(2231,8456776678957113),(2233,64072345),(2237,2292234779156852816),(2239,2292129226040586317),(2240,4476743355243067),(2241,8743639358011),(2242,7471610636593718),(2244,7471885514500666),(2248,7049398019699209),(2249,4186389996668012696),(2250,16933634019990),(2251,4618312866848864292),(2253,4618312797868022314),(2256,4403828858353408045),(2258,31854774916),(2259,21246296606),(2260,16311526185131),(2261,58801304),(2264,16524537586341),(2266,8456089481795615)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25388,get4 s25388 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25388 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec9fbe179967602997fa5d398065c88d323bd8d5e17b9f1a04e95dd2ecca427ef9676029980a5fe974e6018d322c68ef67169e1250d9e5e18785865c84a432ec95c2290937a4f495923c18ec64f694fe56d939e4f487fa8138bdf17b931e13d9bd22f795c72a78ba1570cbb2290944956dcb524fa9c59512d44a029a04d512c29649a4a433c49ee27ed88a65659c5a2d497527bc944a1938a4a290544b2d4975219394491f8c83a5e487e271155a721097622019c45458d15a458863645555a35d78836711513744d93cd567c17e6814a4371380ee2b89452290544b86d9c4d2eccbb25659c5a5679bd22d48f121939ee27e3975203b9c4e65d8ae286d9faa0db80a6512559f2d48f12193a3622e89ee25d480ee51455973c49ee27e39c3e53d864e56580ee566dbd2062997553dd59a56894f618d959e5e155a349b82964e8559f2c994f618d8289566d59a52795722c8a06d566cb1a2c791a20a592f9565cba23c4864e7b8958b03b8ade11094512eccbb2838a09e82f94366f4861e56285de8289dee3c68f267808d6a564817e7c655934f68d324e7558b82f85f6160850244f4bb371693ea838a0be2ec9bd21428ba2181955a2d99c5e11095277039ade823835a3ce99752ecc19605f8bb27119a068069c5d53fd3d22c6939d4fad3ea5ffa12a5e853eb56295262c694fd44dd3ea4fc475f8a4875e2d650bf2759dc13b3d1363b3840642f558f1c49bf9562cb1e2c9979955dd0e2745807a08d49272418eb659b892555cd5724ad8b2649b55732c78b2249d4ecb2c696712f6cf1e3708ec92d8cbda5578b625544bdb2d98b6e5a44b3f3298caa5d647cb2db87ca050a15d2b6ca9a23c88063198b3e2b6866e2f69eae05d86b14fad3f64fa93ae415939955bc60a1839ba5551cc527184eff8019cbd0ecdc5e0ec9a0538fcc663bf8e3e692543f0f696de0bb943d3f4cc8a6f04ebb1f48bdb2a68bd921ac8de3118869385c7e22a688b12f6cb622f68eba3859e123f442eb26882e954fca6a863481b283881941acbb654f48b724b906902bc8b602b55430d29f011bec04a1be437b2f983793b0c04e3b0474301d874138ac4ae38a4f830478b513a7c9123a74c972018f81219c05221948bf0d28c9507ac8be07a4aff2668afd54fc47e88741672968165547c782120908d3c3ceb646e430718a862e3c34207081830615954f753d951e5274a073009c451bfc6fe281553b212972a754545b56a96f60bb94591ebc7ae0a155377538b492c1c9122c1537312c83c14dbd36e18d937129fdd8a4cd478f1f88b621e38a7d0fade1e0fa4ad728e8ad521ade1a21a539318d939154bd9d678d9b45545c74e1d9895114cc62e14c4fab3ea922d439d0e667355130d69aa5542daee5855507099815601055032db87ca83f9f2153ec8062b69eae23e80c279f48b319b88b113cca9e13c54f33af992153bd4f253b97be2d995b953dd51e2c897e553cd6025fa54ef2db8b625724e0f70184226b04b3f2d8878522cc4f622c461320186110cdc3363834b3b2ce8b3d3c3c7b60a1472303b9969141c72240144c725b88fe3c385061314b6b53b97d62da95fd53bcb6688b4eab277a15613141530548ea9517c3326c8545365d9ade0d89c4d24ec93a16e47071c1945e1049451517d45e6b454db651841264e4fdb6df847267143370cd94da88d8fda6ee83266cb4fdb0ca8fd90cddace6af83660cd992a88d9a79536d4da65a834e65554db0d69fc9517c7061029aa9514db721019bbd0f2e33651483ca6f4545382e840a6af47ab18a862e1ea8285511dada511945210284266a454536ac841a69f54476b69b7a10aa2bd0eac3aa74b543304283f9509c10a6fe541b5069ac26d884066e9541b5069b421079a81506c4121029aa1502da6669a840a69c54075019b021019b0d501c41e1049af944dd13668b524b11a9b013c5d24a3c59aa14a4ccb20f685a6746525b019837e745524b89b9a821039ac944dcece1039a31441deaa25450f30d99ac9438c06674550bf1059a413c5e26a6d04ecf68e9a361089a29376c2220f44dc713f949d355cba24fe4d232028bdd2e8c51a1838ba23234cf779c9e79323d2ca0a5829e45f9fbe5084c573c49fbe0764bd31fea0e92e8c51a148942617c943217585e201f8b665048cb25038c7233d8f223b184de50b992204b94192e1c9e675e4a7f3ae8bd5290c0a650a4a3720287f65174a0b01e96362759d65250c80a42f48e37a2992122bc20a164485307c9ccd1f9cc461f9484f163a17208d483f39b8e6239a8aba2398fa61a88c8d1c7df3a7a28bd1091c90e09144c78a48f161c74113131809a1e88111206cbaa88841672ea9f29044c11205947931e888351beca1a0d89c991bdc29646d46b77608a7e23588e24a9457f8899a0514eca66220453318a828640a8b861ed452f7348cd5141ca3a28d8e75113c08e299846a87743b33769b310e4c4be50541bf11b81bd01ac33e01a437b2bd9f090bdc7a22ffa095) (ReplayFast.packedGroup 6 0x3618d26165c7f6202a1d61658b2d2f7dade28899760129fc63b04bb3118845e6819b320df84d12d3c4023ad4a7329284461f34a4310099e526bcbea806491b2328f3a6819b320cc8a7a35c82a5241c4028d2479f1a586391e4c066026a1420eb80e9165caea6e143e71008b510c5dc467168c321cb83150ecca467d543ab1a9869a71383173729c3d090cb4e2c083c9058d9766b794520cb8a322469b31056c6860ee83861b39c4e6cc9c462f081a1053c15a7ef897605383160ec89ae03b99761e781622419bd20ea93fa09084520f2825e25d90020f943ab0d483660db9ade70383aa71342437169bd211685964fe879209049072418c1a3ba49070589fbe25d89ae03b99767168906290849e6cc4a430cb834a6b78f9a713490765d93fa2419b861059ade74b9d127139faa5138b2651049074fe845a2e9848e125849a6cc9a067178ae687d908e363878235d9c463079c4e2489c3e7449a126b7416314381611e7c15a0c5814e0ec879e241465b63898ea19691c5241dfbe25d89ae03b997680794d61f8c172681479f053815a0c583b214881636f4897626b81610ecdfbe0ec8b5271685d656543b30ec9bd27b881610ecdfbe7b8958a2e8431705683b20c547931089ade01c83e5090dc5a6f49b8647183de3698d7a0909ade7c5807265d813205d86ef0409a05090cdb609043b314983b1196c10a092457f6cc8ae6423431705683160ecce261874317053831605641ef0e783a207b43171759fbe7b8851a3c49f8e70f8b5253d9c590b2ca42455415b05685d6053409729c80960be406b01a9b31056c14e05685d20b286ee173931e6f483b26e184ee4b584e64c1865a09785b663a864e05f81964149a061e79c450b2c51614987920b283161e482ca2419a068899b3251680a650a82ee20742cb17392d64d782ca0bb99766cc817215f47934c7820356a80a6577415b05385d256d815a82f82026f4944a2ec42031468ba217685ce556a0e28288b660bb9c5e40d9b31056d5b67eb864e0569bd22ec8bde19d80a614097f9056d5b67eb864e2e8815a68185ce181a226110a08d056c15a2108182711415b173955a18180d214a830e2e889066cc82ee4d7414f056814e09482027ed8eea25d9fbe7b788aa23f88220a09cea01b9f3e65da0f612aa111080c20217a814d11cc17e6f442671008131080c15a05385e208042437c59975080c2426f4807e0ec9b860808d2e30d8c267179db21e44203681820273a4243148852609094168899b866cc955a50fa18252d424363898ea6819cea22a807e51b9b3211d8265080c20211c846a71782426cc479311b9b3107bdfaa713415b05398e209481ee7ed8eea25d88aa23f890a0a0829201b8102568879204c815a2bf87e2178807e193a22689e47e32c39f8107bc1ee05342673ab9b8507bc26607b85e217a85f21f89c462d08d525b087fa5cf8bde5bd95aa34c9e29354c1ee1f89c462d085f217a90765d298025769dee0658d33060818e3c79bd26819976370814a01781325558ba11f8d6b617c825217896c201f8b6671787a2681829208082426cc847611a9b866f4a17610c86065498ba107bc1ee099c83a71182661f89799099c7fa5c797f907bc5ea07b9f4e0998d5243390d25e68bde78195a66f4891234c4d533578d525fe4d5f5c78d5335487fa7114d5307b82667d385ea17c9f7e01f8842806891271782ea2d9911a5799e066f48d33181823d290d85249749335e980a6602481f5bd80a65c8416305f818a681a29665d414f0538a4205889767ef9fb680d88fe2078d5e14598fa187481f7b89fb623f9f8e70f88d225da0367ef936e34c8f0632c881e1459bd2187856a38980ee62e99767ea836e4b4481f24c9c3d058c14e2908d5205885161bbdbd2187944a163819605f818a7119a0665d809a0408d61058c14e2908d521459bd2065817e0629c4668199760268102017816220786ee7cf4d534d085f60c5d44a1619e821878522149831619dd8ce50a43170c59f8e70f8f7a354431707d98e263a891203486767368316438a08d053ca420538ef619a9fbe17b8d5f05a9a060a5915e3574ef719a9fbe7b89e867e39c3e17b8933458816a681817e6f4852618180ee703821e65d414f290814e512814e45993d6179935e15da16a703465b4c793b205a93750b2d2d64d7931e8849ec5053c6ee0538f7a17b89066819e968aa865a3549c3d053c6ee3bd824e4e4979e601910e44485ee24c95de0b2814e14895294e4c6ee3dec0a659d4d535e797da18d977d24cc16a681890704e95591bbcf7e3de86ee3d1890625fa2e60749e0e095825a4948d5224c46ef1bb95454ddc142681536f4e993924f14f074db93753bdd73e029974d357d1c202991d134cd3ae4f386364e64bdf5e684f656a4bb34f484f64c743b3117846211983b1290ca422ec8d327ef93da4de93d24e7959256d94fe3c193d63b187fa2f74d332ec8a427ef93de4f6937a4f495923bd9e127be93d52ecca42)) (q (ReplayFast.packedGroup 6 0x2d540b31a989a60ea83b24078bee70f9c5e2968aae3a28de21fd8b9d02bcfce018406b0188c1a50d406378299766f480ae65d9bd26b7835201289a60189c4e286806a1a182ce28683523618e5e05da1fe68189ae717406b6b78a1a65d9bd20d488422fa9c5e0ec9c3e7eaa1fe3a18e8a7568d760a9817610083ca6818a124a89b31018dade6f48a3230280621008241018c74270f8a2e2698c0a21086861ee83522c5a1c618f8f3e35c89566889d5a3678e6a05d8e0a681873e26b870a71780624a89b866cc84b661c4047053804601a9b6a017a1d66e19c5a26998e263a9ade10580ca02c9c460569c4e2f0835e0cc9c0e6cc82b63ce9a1e0288c221ea822e73781b20479495056c9a66b780b27118322017a1d66e18416288a1a270f805a1cb815a1a1863a37b8ea6165415b8689c3e1cb805e8759b862ba83aa8a58ba62fe9a062cb979671740b30c8805e63898ea02c9c4e0d783327039b3208a9a1e028823203a879a1b0856223340cb716805e8759b861058a2226980ca71183827138bc206786860568a363088f3a6cc81a23a28e82165415b0329c46017a1d66e184161a181ba70f8a220568e8a35d9d91067dc4e7119c5a017a1d66e18aea7fc83aa1478c228a58f3a0db9a05032c05e8759b861058a222ba80b271380ca1a186ce70f891a0a99c5e3618e5e0ed40cb02c9c4e017a1d66e188423009c5e29680ca8a580ea68180a22209b31032c05e8759b860e1851e6cc813222086ed02ccc1e58c406b0119c5a05389a66f480b201a80ca083405718e805669440cb0c8805e63898ea2af9b860329c4e0cf836a6cc9c0e028822a03a86c21b78d65032caea1b8911e21088328a580a22e98bf61df9a066cc9c5e37a886254f406b7169bd2269806a7118bca0178abe6e191c62ba80ca1a1819e7138c32283849e28d837e6cc419f7119bd2716a1a20eb9c3e28d872e30a8bb21f794022e29455032c9a601a9c460ea8c320c583ae200944101adbd20178abe471806a1a186e2143959d01ac05e2af9b866f49c5a21088321df879268180ca37a9c4e3098da62e08b8a347821a01a40cb2e983ae891911e2fd843a0289c5e89e857d02cdbd201198e263a9ade03283220d383560c99c0e7139b32028a23681a855e02c9df9032dc5a6f49ade011814e032819e11c46bb0619a0511cdbd2083c19671141bb1cb8f3d067c6861088a2263798e61ee86ce1b89c3e713805a0a9863e2f18d7e36188d66888d463498e5e3998e6e2ab8ab639889c62978a622ca8c7a613918a083819e06e40cb7169bd26b784220329c460e08c320eac7f641e43838689c3e1cb88023cf40cb269884220c9c5a0179bd26b7877e032838211c9a05032cba6108a1a22fd9c3e71782a62b98d72396953e6cc80a28344047011807203284420ea86730c89d150ead9767168f9a713844201ca1d604c9b860408aea68183aa7529b3211d892214eceb670f43ab4fe83760dbc53a6cc42e305e9c45032c04601c99760539bd203283220db82e271340cb01c80ca1009db647141931009d85032dbd265d89a603280ae6f499760ea8686064850f7169c4e2839bd22f18072040813210e9b862ba849e6cc8fba7178c2687f8a5a119883a3a1877e2ac449f1178a662ab8e5e36643ab6f483aa65d43838518841032dbd265d9c5a02b9bd265d8192269997612786da1af86861d09c3e01380724c49c5e0329b320e09f85032c08a4a88d9634d80c9127c19228f807221088324c48ba61df9c5e2b9849e6cc8382759449f4a899b254f404765d814e011a1110eac84220ca142064c17668140af0649c45011dade65d9c5a02b84166e18046514832e0d69b32703848e3e840477169ade02b84166e1810a1009a0a7178a2265d89a601186860ea9c46875806e01d9a5270f849e71388660ed449f875807670f86860429a0a7178c1e1af883a1df849e3e4a2561ed85d67a5449f2b9845a125848e6819b32425a1f63dc8d8d0eac4166e184021ee83aa05e9a050eac10a6829daa1258b127e794d5011dc5a28889a60119c46875884201b80766949c3e21986b9011c10a682804670f807687540470ea9c5e7168bae1ee872e3b094425d98df23088d3a875804601b9a5102bdade2889976269850e71180ae36d86d235c8d861d080763968d263979c4e8759b8612786861f8449f2ba9c462699eee21088327188ba6300877e72e9c5e2578cce29683b62aa8b722398c8682940af6b7997663898ea0c894520cb835a3079b32703883a2108a8281880ae19c88ce158849e51b46d370f9c46288997626982a63608d8634d8e5e1ae88421a186d2049806e4fe9a520119c4e1f8c3b671788ca1f843b72eaa1f9011c38a0ed9b32703808a01146d365d817268181022e88131032c2a203246bb2e98c1e3009c4e71786a287e450f6b7997663898ea1ee8bde70f807630d8322514832e0d68dca28e86d21ae9b32703a29a2a080ae43a85622b4946e1e6850e6174c3701d8a2265d8db6) (ReplayFast.packedGroup 6 0x6cc86a622f405365d9c5a2b98006000872674a9b320159c4e2838baa0d2806263898ea01440578708005012d9766b780960129b31014c7620149c465479a05012dc5e0cb9c5a01184166e1804a2888402015a0826814057001800263a98e201484963e480564044053125810a01440571258055025dc5a0119ade1059b860428a2265d84027178006000872663898ea12380967139452014806365d806270f4097011840271684166e1810a001848e0fd89e227489c20e29a062b48c1e0b840531db8249011dc5e7168ae600180021c980467138a5a2ea881a3a68ea23678e5a7478052025997602880ae6e1a27a3628b7a681877e02684aa84640af0e7873210c8a522959c6270f8d5a61d9a51028c0660e798e263a9d2a0289b863629a0622584a266380ea88481f62448a89025c05271780021c9881a3a89d1e3a38e9a756800663898ea2e79c3e0259b320d2954239ea1f6711845a89e9a061d2875a10c9006505409700183761109d11014dc5e00087262068ea235e8e9a3679d5a0019ade1be99760149b863629a060249b320cc8aed024c4a20e1809a8468b7e8a5405300087262068ea235e9ade1be99763a38e9a7568baa0ae80926cc83320688f3687d82a61a180526819c3e0429a5202686267819f41024dade1be997600183861239dda023c4367fe40470118f9a00140477169c5e001800201199760ee9ade2888ae61c9808e6e180926818d8a36a8d2681d8b2e7118ba662d4093288809a8a5911e1a186d67119c3e81d805a3798639023dade2888ae61c998e263a84360428982092845a125848e6819b3229a808e7118bae81d87822ac8e99023c3ba30798b5011dade2889c5e00180466e1808e6cca27a022832e29a930e0be408f0128a222709a063628da635e82d1011ca2200180021c998e263a84360119b320cba1c635c8d867568d26882a1f681d845a6819c46015cf925058766401404700184360e2848e4fea24a0d6855a703400711c806a0249c4671680ca7138a0e6f48bc6001959a000872601180566cc833e299808e10091c661086b9023c1860259a067559b85015dc5a6f4837e1348a86681a21612e9b86471808d011c0ca0249c466f49c5a7138bc6001959a0009c5e2b9804610091c64969b320cf846e02b9a0626084be19640477169c5e2b980920329c466f49c4e2f1959a00180021c980462068e9a39680566cc833e54f87d605940570269c5e01987260df80ea66386860158d9270f4093032800656680027169c4e1c987661d8874e02480fa10080fe47140fb2839bd22f1872603e9b320cf8a660259b8610e80ff130a19103ec37e2a184ce885409370f9c5a7138a0e6f48bc601998de6399c5e3098ae603e9b320248402471865a03f83a674540ff0429c5e6f49b3211b9c4e0cf98e263a9c0e12f9a06113908e401a19a1df83fa1d49fd246e8d4d024c46e0cf82aa2968ae61888a0e2f18166206869e1a28e9a3a89d5a39689ca3a381be0be8b7631b8cae2aa80927739f0d03ec0667169bd2028837e03a80e21a1805603dc40274540572838166206836a3a89c0e747822e01540cb0018dd656640b302680e9025caea117a00a36640076f48006083408f2ba9d0a37a40471ae9c45001dc5a6f49ade1088a2256680021c9876270f805a0019c4e2f183563cd8152361885a3498e5e26f8b362aa8c4655140076b7805a7169bd21088a2263798e62a590f66cc83263cd8f3e0548d7236188da7568d9e349a07a717808e6e1845611793fa88c80960ef80060119c0d023c7ba02e98de639810a0449a0611a808e79a80960bc8a6e1ac8df631e854a16a9c0101ac76a00040637ea8b9e71e83b5011caea2878d723608d867568d9e37b8d260bca2320f786422cc854615080fa03f896632a8929000c14e011800211280620178132040806a7118182681406b00080620178069000de0a01880b27119bd2017800204c81021ae400301880b27119ade6f4805e100843e0479b860329c4e2f38356056868603d9c3e18986662918f4a00081766cc40030d5845e00041770ad80a2737a2ce0a040032868a660688e863a29d5a35d82fa0009c99056c3561e59c3e1a580f5032c43e6e184028689c3e0329c5e2f8815a0c89a19056c3aa1a1a1a203d9c3d032c05e63898ea03286861b186e603d83220d383267039b3281a822a23340f71fd8f3d032c05e03283220c980ea0289b31032c2ae35c9d5a3678aee3629b3268183968a540b36b79bd201789a602c9db66e180ca7178bea2d440b326980b271383561ee8b16100843e6e180ca7178bea806884268186861b3846203d9c3e0ab863e3cf8d722559a223678e6a0f88e0a2bc873d032c0b27138a1a0d580ca1a186ce87f9c3e3a28d760ab40cb11980b27138bba0d588321e5877e70f9cb637482ad02ccc0a58c4063782806102bc782423406b1128c1a3e08131018dade02b9c4e286945201a9c4665d806211298e263a80b21bc80762918f4a7cb8afa))) (q (q (ReplayFast.packedGroup 6 0x7fa0c90c5d34a4cf933a4cc8a7e23e896203087bd0c4dd767c642af1808f121809fbe0c482ae07f85ca59f949a2c991fe80f86027ed88aa1729ee2178800e73aa17e17a897607f860209d94d6166a0362d443135b482af1809fbe0c482ae18089a60c5929e5fd9ee2029947e5dd8c524f380c200399950c5c31207f860231496da3119ee2172920609d9f1632e43130ab85be0c585ca0c4908225a8ca675a8cda2c992190c4c5ca52783124a643170ab89a602982ae25885be77d85ca527934e0c4c5e20be807e139a0d90abc1fe5a181fe59c860216f82ae25d9fb626e889a22aa0ca73a8afe3289f0e3c69e0206796810b3c8223ba42af07fa0ca1809fb622a85ca07f9cea17a94d507fc60225c9e9225c860226e8812172a11673081fe0ab91fa48091fe1808f1231482cd0c3c4fe17f9bf50b3d1e646591ee47c8a9a13f8e163119c8e6fd91b61448add0abc5f218085ca0ab82ce0a59fb623493324ce92da4ba80c213fa2190b3c5f281142af17c822f0a5934507fc97218089ba20485ca171a116730822e47e81fe0ab831108bc97218089ba2049cc20a5822e0c3934a0c582ce4d443174ee93f653e93950c3c22e180830e17e85fe01f84f6655821e6ee422f84582964d1a1161808f121b28c52178830e17e85fe08ba2de5b143134b192464ad92623879285068c966068430f209800d024e29e87c80910bfc1ba4af41772c78b264e8414733b8cf23298cb231c96e5003c00e00b8145003c14605d800e00a809a03242fb64392010bcca9a54842e30308dfd0b7d14a02991e90b4d17602992790b3cca60a593322b693390abd1e648191ee0a3cca62b641ff4ac92c246b92be4a081fe0a342ab2439f990a9c90e7dc428f2c7878d090ccb216942330a592bd08bd9660629bb508ade02067421b2018a9a0308d2a793420f2628e4d07fc4fe46b41ef2b89c21070c1c24ac41d73f19309070d16a029926d06fd3e602997ad06ed276029917106ccf4e5a141a325a9671067c966075418f02f80c649740e316180e1061c9ce2788b5505fd04e0a78f6105ec62a18b87ad05dc02280041670429e59015c122015405b016952d018d6ba15d91f5001d4e20188005027c09e3b840af02b9071058c2da74589d2812415b6d89c061059ac1054c806407414f0c383120089855044cd0678f9e6103fc18e65140fb1039b6103ac4020fc40cb7bf9ce902bc0ae671845e66d40af1189249028c06661b40977ed88fe314409307f8565022c8a22298a9232d406b7ef9ee203b406306294dd016cfda119846267f40577819f89014c422712404b05f99f9011c982092400705c99d5000c006011804a0148a721118a4a65da1c271380020c8834a0b79b320038d6d000c00601280520008a7265d87261dc8f9a1149c3e71383760e681ee285804e2e79b327038dde37b8df20228a660bf4053011800601280026b780520c8805665d8f3a6cc83326869c4d015dade2bd8bee02e832e51481626cc8a762709cc67f540530128046001800201499760169b863ce9b326b7844a0189a062899c4e29980567b39771018c44a2bd8bee12b8e4217c907e2d24053014818e711405b0128046001849a61c405301a804b01180060009c5a0129c4e0169ade11080526799975014c05a6b784421c980626cc80520259c45014c0526e187261d89c3e3ec84760249a05025d5423a28de22e78539024c4ae3008e2a17ca031018c4a60dd84d2681817a2818529016c0526e18aea1c9841601699763ce9b320cc8f3a6cc8a660149b861058aea283888268184ae026a11a1e89c462f08b2e3a88d7a764405b28387261be8d823618dee3498b9e2cb9c3e2f08762711404b0118006000804a6cc9c5a3e6805a1819525016cf9a6b780526e1841629d8bfa0169a0629e8d7236d82a665d9c3e0ee86d62b5405b0169c4606399760ee8d55016c4ae3e69ade29d8bfa1c987621e89c3e2e58f3e274a16d014c49a2c2808d012c0460018bfa00084a60e2812e14a4047001800271780460128a7265d8052713805a6cc834a29699761c9876a1dc9c4670f9faa2ed8a160708b9d016c006011804a0dd8451014c006011828e012c04671780026b7804a71380526cc876a1dc80567119c3e37b8bb61a58e92068405728687261da87727119c3e016879d014dc5e0129c4e2969ade286804600180021c980526e1876a1dc9c4670f8bb6016869618e8dde37b8e5a3a4906a2ab9a060249451014c056011404b6b7804a0119c5e00180021c98c0e28c8da26cc805289e876a1dc87767119c3e025997622e83ba317860614aa08e12a9a061e089ba018409728b805a0cb808a1a69eda87b406351a880a5194057001848e61c40530018046303804a2c09e31012c0461128005011c0060009c5a011840201280526e184168cb4053260840204298e263a8492092404b01184027179c5a00180021c9997601280526e180723e69c4e2838baa015867201840573e69c4e74487620dd9c46) (ReplayFast.packedGroup 6 0xa7a1ce4b29a5a4c645ab04b9fae17585da16585a712b96b9165c596167c29e4d3459712e829e4d48ca612a93624e993c631c87f63fb44ab32988ea12a4583314a1ce70e857f4ca85724d245676ff96b9158d3f64e593e64c986124fb455f075861d156cc46429454b4cd93024ce45470339629150c62a18b828640a8e5114ee00e5ad45336ba9c260d69989147cb667ff9e8a7ce450f3a78add140c8de7d684e215c8a9e58643b72d987fa0ed44ef67d99be0ca99a9138cc663118ed5134c9324f744cf85280c912ec95a255967112dd2724a5925e2a88f29129c50213d93fd111d71e59e420308882010ced2c64af92464aaa30649d4203111820108bccb21294203080822e16092ca080822e1608586461422f088820208b859222482334b2829e5084203080822e0ce93ee08c88920a798050cec2020ce934d129c95a8bf433b080833a161812e129433b0808339129c29e0a581b90cec3220a7859208b889204b8459080c20208b8522172812e12984b6161a03e12e93423458f12177833912ec0a683244b7129832216488925ae889212bcf7a4d044a712985860a88451129c322164849e2578caa23a829e129935212acc668bf9335129cd0e17b85320cea2e63d19e0e8559252119c1d219484650cecc528839bf613b9319080c4aa08b8522080812e0c8820a16482a21299ede34580ee3c48c52261a3121569bf6665833a6ce44ab08b820212a89768079ede2248d16845923248a8faa4908f1248b866e2a98c9248d44ab080812e12884a75d3937a029973d08bc22e03685e285a444717880da164422f08b8446161a03d116d3da02997a108bc446116822e810858216191924ad85022a789a606e882649880ee2b780c6129422f12a845a111858215a822e7a18b5a12b87ba23e82964d193522a785023198c9e326933a2c688124cd422f12a8446160822e12bc2964b2422f08084aa12b822e32a82968839ea23b69e024cf89663358b1a04b933512bc2964cb44ab1168446269858604b82dd116c45a0a8a121116c44616191f61168445113c44e4aa4447088844616444a7662861a653444717284468b98f4678381d2855a152293812e0499f56119c262737444711184663fc96b9119c4461818c523fc858e50896b62b185021194447163964615a84a6586940e111961d129c49e15a849b31a829e591a20e1269345128c29e4cb44472028445127c29e4d2449b2028c8111cc4ee14095d911bc9a64b894760299461080c5ce08042d30b492c1080c2020888ff2164443f59a96ce5a190565b5443b5a796da55a96ce3b99685080c5d617485ce176846e260897e10f822215a82024f593de4f69f5a4ef42035af8202118893210e8471125d2a645980a649a44735c89f5a5c3446f10f822217685ce181812e168846222b8472459931e4f793da4d79fae11b447306d856a080849606d856a1649fae5af820210e84725c8449760392ae5c9980a7eb8c6a5d197de8908dbd11ce056029a02e59c446319d92d510fc5d217582a210f845b16184530a7914910fc43e082a16910fc43e15a845a488812e7eb96fe5cc895a73285da8088451116c43e176856a0a791724fd9fae31c93ee04b93ca87393aa25584531fd8c81113c29e45c443f1818452088856a1649fae04b843e113846250e444f7978f1e398845a4b7443f15a843e11384632578c668c28c821fd829e4d5443f15a846210f846f314856a10e84ee87384671829bf5118c8ea118873a77c9fd9118c43a7d6933d117c29e45d4453088856a1649fae114445b31a918a507445304b85da7a984520a793f1114d47e31a8ce61fd829e4eb444f0a79361111c8ea7328a9e26a9de6222443f0a7932110ec1e62f69e5d10dd36a029970110cd02a3e7441721c942a5b18aa259843fb31a90090fcd3e64fd9e2a17793250f8c57246243df2dba0d50efca9e15c9c250eec37e70343b72c6871d0ece19a70343af53394ca2df94c50cfc89e0cf43a72588df90e5c716563437f180956d028c37e028438b0759e210e1c80622c438305095010dbd406502436b13d91d50d5ca8630b434f0a792f10c5c24e8374313093813a0c4a0dd0c3cf0a200a0650abc95e2509ddd07fc3da1389aba6d0832a6be41d70ab81fe18089a61729e8617c8c520c58b520c3949e48681d684b9c910c3c5ca07f83162d486023ba87ba0ab9e8617c9ee27ef830e0d38b260d583330a583310d5cc5287382767e39f16185916271a434f0c386020ab83167b88eea1ee9e8617c9fbe49fa1ce4f293964f98b22167430f18085ca0ab831607f8b527a18c5217c9fbe81c830e0c9829655c9c910cfc89a0929e624e3432759c8c4659f430f07f86020ab85f20c59e86314a1ce0c393a10c5c2ae7a18c5218085f2172866a17b816a0c5949e51e921a689813a43243170ab86023ba87ba7a19ee27ef83260c592022c9833347f91e631d91f10c5c3260ab866a17c86027a19ee207f82960c543270ab85f21809fbe)) (q (ReplayFast.packedGroup 6 0x8084f638f8ba26ec42a75eb95b213d8b660a9432360695fe13d8b6a0a942eb0ba912e44c9e264af42eb17c8c6a0ba80b24ad91d64b1926249d836a2f442eb25d9f5205b91d64b192861f2927506cc5ca0be897602e82520a081b604985ea17c812e047820252181b208283820c8800e0729f8e02f83be10e807e0ba9e5e5e083ea5f842eb2c687fa0ba443b5da90da5ea90de56b80c220180ca13d9dbe04d8d3d0efd78e5ed981657e97f203084f618d860e65243230e0897617a85f204b8202521890a7d485d626c8b3e1ee83be31c843a0c895ea1f297c50c8c96a31c8b1a3eb95be13d832110ec12e59f43bf5ed981657e8ee65f443831728976094828206d812604b811e080948631a857680b838207296a606da02e0869655072e28e2d68eaa07284ce20d43831728976094828206d8c6a15da02e17a85f204b82025219ee22429f5226ca1ea10e83be10f96920e0955d10fc97617a85f2094812e080948626593022c6843e54e8b6270a443f53b95ba70a84f61129bb10efd67a5538b6213d82a71839bb106cc2fa02e812617a85f204b820252181b20a980b249792b247492c249c88062c682eb13d8b6631c94f10a9c9767d4816e4a092b24748ee649c41b317282fa25d80ba094828206d812617a85f204b811e080948606c80b20a985d647e82ea25a99a62c687fa1189dee4298f1a3108e0a129925618491c90bad26e470861249342a7499927a3d48f564ae818e4159efe0329506072929d02cc90e7ef82ea02c41b325d85ea17c812e08094867d4816e06391ea47b93020e091cd063d27a4ae91da3b9928902cdf7e0a99e26183870202c416f3f29f7d02ec0ba063a04102ec18e0be811e080948605b912e44c98124af81262439e7604b9f6a1ee865e5ec80ba5fb81b203481f2151978a86f94722a881b677f41b378183bd05bc18e0be820252181b24f98f8a3e3917204b93aa19793ca05b939687387e905bd0a225d811e080816d06cc18e0be89a6029812e5a0416f034816e78185a1063c18e80581b20be818e04b820a080948610f867e0a593328149336415933d10fc57631a820252181b60a59332086934506cc2fa06380be344812e080948625d9f5206ca03a31c8ca60a593a64f88fea4ed41b308082fa521818e04b89767d481b2082829607bc54a81441b306382fa02f8d1204b89a606c40bf08285ca0809ee202f8451063c18e47f82fa04b818e26982dd063c2fa04b818e0478202049865e07b843e11b81b659f849a5aa83ea598446f86f81f241883bd10fc9767d480d20a183be4179e050efc38a4179cdd07bc12e0be8202197818e52189a607b816e10f83be06d94ba59c80a64cf43bf08082fa521812e06381ee05b865e86f81f20ef903240e904a415905910fc65e2699136029843e59c416f7ef8202172897604794867d480d20a183be05b9e050efc2020499486172838a0959cde8b189de0ac89fa2d185f6142845507bdfbe080865e24385ca25d811e52189a617485a210c81b6314816e78180d215183be07b85727e441ef2b7a07e59c80a66cd81ed0efcc6a06889a644d947e11b80a615c872a59c416f27782b20ae816d063c20252189a617290a27a18d127b88452193806a7e38ade07083be06384b5129c8fe2d68e761ee8691118cc7248f91be118922d119c466783446313d8b1a0c8cebe2d9992102fc32215b80be1c844530808ba218742fb11882fa0cee0aa5ae42fb0be897e11885ca114812e094811e0a085d604985f201f833a8158252268897e26d96c259d904e1f2a2ce03281565a3433b0a8a05a0ce895e23a84ae4814453114934211884520a5812e12544530a88462114449b5b4961e79796d50bec2fa118812e12685d612996ba2b1963a58591f680496c1129e0aa1ad84a613ac2a20ce44a712e9f6212996260a884af329a10e82944a782b82a27d691f1126c4620be812e1658471111c57a15c91dd0bec2fa2e8852211885f204b844611ce122125444704b862e12742fb11885ca080861e17685ee17c8d0e04b82fa12584a65ae8c522b1857614e9bb50bec49e11184720be8499129c81e4d7446311885aa13a812e12996ba03684ad129c4a6036849d129c5aa04b80da16780da12945ab04b99ed13ac4ea5ae85f24d08583029906d13ac5f212785f208085ca118851a1878d0e16a812e111859d11cc29e4d9444723a844612e880a26a8e6a78084a232a829e87384ea4cd446316a846214284721188ba2172820204b861616096ba1598c522b1860e70e458317c8202172812e18584622e8829e183858118bc8ea12e844620289aa39b8e626928621118c5ca080846217b85ea04b85a6185849e16784a712e84a5188c29e4ca44ab0a7a1cd129c29e12a9351118c5ca08085aa04b8616118847303685f5118cc5218785f234384a6118856611c901a6ed46178b98bf2783a1568548465129c4a617c849d129c61e17c8d0e31486165869cca1299bb60a7857e4b3461717c8c52) (ReplayFast.packedGroup 6 0x909f1106cc95e8bd41a312293f9063c126523416f074828a05b868619f412725b81d606381b28a281263d681d211981a1049c1b225b81d604941b30a29e8606c9e3a52541b3063949e2a6880606c914246c8c66147969906cc0c22a68ba61a1818e52781b22d484c606e950e4c58b1a003998506ed49e2018a9a0638c66147947a17a92e906cc8fe8618a9a063948a53e83865a69315063c8fe52789a60299e860a2868606c818e86181ba0a591b20a391a506ec28a1a181b278ea36906cc1d2068c16e19f418f0a591a105bcb5a1d8988d054c4261039b766e08c8a6d84147471840a1099b9d04bdd7e04b9af21069a9d04bc41210a9b9d049c1d2821411f8959a8d035e25651140bf3839ba502ec4fe43b40b30189615024c8ee86a406b0ea8145004c012080806a02485e6177948625d85e202c80ba7d4856102ec06a17880b20048092080948617785e604b93aa4f993f64c98b6613d93ee4ee816a2e681421f195c667840b304b8202024948601a85de1798012178843226980b203582960bf40b3269820217980be25d811e177948617885ce02e912e57d98125d597b204e9e2a32c87fa3bf8f225f38ec60a59f527ff82fe5e2990a02c8aa251c40bb08089a617980be177948617881be02995b2184976e0a580ba06e40bf60780a65ee401304b8126004820201a809217985de521897617885ce05493224df80be4fc415308293520549f5207b41534d493464c686124cc4127004820201a809217985de52185e204b81262e880d645b916a45d915a4518a9e31983b5049c01204b8202024948601a85de17885e610c85ce0549e8202e913604993224df80bf4e980be4f8415345a9176456915202f9145049c5e26429e8206da1ce068913652e90a659c8b1a4f040130a5806a0808092177948626985e2004851a2e8812e03581c20498ade0b280ee2a880c61839989049c9762699ee22429f5234489b206387ba329812602984f247041274749dae4a08efe49c40d7024860e7ef401301a820202485de52189a617885ce179812e054801207080d60b440130808092521806a17785e21798432047990a004870202c401301a9e820249e761ee990a07181b608082aa07d812652185de17885e610c85ce2698012318816e2cf96d633a8f223b1964255896c67ff80be86d416f06880a639283263dd9671054c20201a85e2024948617785ce179812e10c89762699f5202e818e07080d70b791d249080be49c40bb172811e0809486049990a16280d20719e0623089de0ae80d502cc90e1519e05024c0ba02c806a1789349004c06a172820200480927278a0a1aa4147054977a1fb979902fde2a2d984f623840bb0a796ba02cc06a178812e02c845a17985ce13a9e8212e829e4ea93f68c0938102cc12e01a85e202c847201a85e202c812e17984d27be8f1a2ae80ba7a080be4e2939e31f93bd02fc58202cc0ba04b806a08085e225780b2173814679c80bd051c95e23a829e0518ca6319a0a61fd88024e141474f3939a1f993ad02ec12e01a820217880b202e84d211c81f67a0891208f81b652e96a102ec06a178812e02c85ce25780ba02fc29e0a8915a45da30245440bb01a85e202e812e17280be08085de148861e15081f624480d208f829e0478f6278140bf5c7979a0a793a102ec06a178812e02e845a0a8844e2e980b201a85ce178812e02e845a23a9e8212e880a26a8e66784829e0fc938102ec12e2e985ca08080ba21080b2346861e114851a2a78ade0549c7102ec12e2e9806a172820217880b2346861e11485ce137851a2a780ba02f88fa15e9c2627ba09e70c8caa2c698ba4eb829e5e940bf1258b4223aa1aa3999e127be845d02ec5e207d89127a0823e06881b602e84d22b199a63b290a502eca9e23a880a86a984e39c96723b18b1a34840b3179806b08082fa52180ba586806a04b85f217a80b25cc957e5be973617584f62d987fa2c68bd67a2814502cc2020be9486172897604780ba01a812e17a82520a0812602c80be06d85f258681ca05b96ee8c896fe8a1971505bc16e31999a65ba967255e8a9a2018b1a2d9871d05bd6f25c090565c640bf08082fa521897602e806a04b85ea17c961a7d480be56096fe5cea0221f2970502fc5f202f960a4c0960d02fd7025618ee65c240b302c908a4219e2648740b358680be02c920a0729222483905648540bf17c89767d4816e48492224839302489406b02e806a0a5932901ac0ba58880ba58782fa02e8202521961a01a89a604b843606c812619781f266981b602f868e3da41f359c80a64d640bf86f81f202f41b345380a648340bf0e29022737406b080948658685ca4289e86344921e7b88452193806a4828a9e2b78e4502ec1b25b482020be948602e812e17a8976172812606c82ea08282520a081b60478c6a15d88fa02f82a600381ca7e39666030821a65697ae18d97e50a9cc6a25d85ea17c812e08094862429f5226ca1ea0c882a601f87ca5f28b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x498a020ae89de4178c4e09d80363c58ece6a682163118f328b9904500dc01a075803640885e205f4037006827e075904e419905e23a8a022778c4e25785be31a85c609d902621f8caa20b9045006c01a004812627e82ba0ac89de2d2944600ac60e04b401b419801204980360af802a02a8ffe139801a40985ce17590223d8815e04e80e20bb8f96088852643999d1038c2ba0ac82b666b99b61049999006c01204980aa3ff84e60ae82b200682b600a85c20f69b026a19b461498f960bb832a0cb90226d880e264f40ab00481260ae82b20068036145944604c876a845870641387de200903e5cb902d008c01e0c7802202a80c9039cf6e5ad81d6039934605b91fa05e801204985d641d85ea182a25683996c65b2963e15d818f1709b6105ecf6e5ad8f12030d6a63db96b6039934605b91fa03096ce5b280ba41d96c606d857681f416f03980da4d140e77d980c25b38f6e5ad96c6319890e5b280a6329967a209a18608e965e5a496a6236813e19b8786211898e2d885de58640c33db96b617c93464289f6502ec976075a08500fe18a713400732ca2e600481261709efa3c68f267808d6a067822641196124cf967215c9f1a5078136144800607596a212a9cd5001c01e04a8056033800500ec0120499ace0ee84126db402f15a92ca2a59d224cc401f05e801200e862600789f627a89da00b8f46435a28e05b80ba3d0890207090ae00f80e62d28ace64c80c2661417b00e86262698f46068816f00e897e27d89fe17585f23329e8d052c222187403b052803a00489f62768b4a3e19fa5052c03a345803a0b3828500ec03a02e91120c6801227f89da312828627d89ea072803e2d2901620390a900fc28618a803d02ed11600481260a1862a2c78b2644290d200fdc1205b403b00489f6276803a2d2803e04980ba346814a42d818d052c9f62768b4a27f8c4a0a190161ee880e05e8b1e44a912243e90b23198fde2e39a2220f8b5e39a8e7e0c19e023508136735842606640bb00489f6276803a2d2803e049828607290161cd87ba20380ba2c7912243e909a6888caa170822a39a40bb25780ba44890fa4268b8e6888caa14b40bb02e90fe052909d02ec95e23a89aa39a9e0277780ba42441c73229be9063c9fe2768c4a05ed0c2724403b0048286007862a00e81c605e403f074803e05ec012007803a04c816f0a1899a205816e260817a0639029074c03e44e91022559132004828627d89da2d29126072901620390ba4309be100fc01e00f803a00b829e17ca0cd072c0127e941c77048131070d1120c28f7d06cc42a6af41a384089163cb418f09485d626d416f0a188162e287a9052c8d60ab414705191c66d7841a6fb412705294a2049829e17c92e9055c07274f8656749414b04982a2465814a52381267f7829e4ba414b05b814a17892e9052c14a3999e120638155052c126688814a07081260a7880a1fd87de175825e4bf8f5a4bd8f5e4c2864a4be4157052812617581c5052c1d207081260798c7205294d2531829e4bc81ca53381b21fd94ca0eb9cc62d7813633c8f2236c81a205541b304988d606c949d072cc7204988d625587de0f781ca04941570a8919d052c1e631c81d204988d6255a10a1f781260a782a205292fe03691a5052c12625588d631ca10a1fd82a20a781c207c898252081ee7318fe23f9930a46a815605289127f941f34be80da46841ef04989562358c7284281820a8829e77b8f2236c91962df8b5e5cb8b0606893fa12292e5068c07e2c181a1079c1c204994aa3ef8fc2529829e4bb81e668882a21fd87de46694ae52c9f4e7fd9f7d079ce667849d1a31994bd074c126235895607494a6202829e26a92ee3999e1278a807d074d49e31c8126235880a06c41cb01f834d071c29e4bb41c305b92ea0498956235880226a8e6678485e2175818e52983fe52f418f797949d05bc29e049d492527949a063812606d94ba524949a063949e04981b63bc8e3273d816e0a281c225d81c654c8892845a01e46c950e1ab9519071d492526818e527812606d8ef22ae8eda38c9cf6311816e0a281c220183fa325900a53091b2223890e6768e05049d4920708976075828209481264c581c60a591b1071c1c2049949252681d625d82820949316029950e84595323fd8ffa0418256063828a243990a213a18653093fa5468fd60798572083412752481d625d8282094949a063816e0a2868652781c604987c2072412752481d625d828209481c6527949a063816e0a2868604981cb59284e1049d4920a281d625d82820949142030949a049818e1a1a1163459f8e7c58e124be41c75248976168949a02981ca0a591a284581c5072d492075816e526949e3ed89760a08106095818e0a287c2642850213893fa2a68fe621341c7524949e526818e311816e0a291aa0bc919d05bd4920a288da23c88f6523816e46b41c352490a217c92ea0a5919506fc58e03783d23ad89268419caa73986f28ca886e21d41bb) (ReplayFast.packedGroup 6 0xc343570c38d160d2420f0b39e0a083430f0c395590d2dfbe1bd415f61c810a0b6824a274815e75c983d0c4c28201b83690c3c29e154931909dc396004424f0ee8011090c01a090423f24d893908bc97684581d60048d1653983d1085d4da645420f002820e102841a62f420f62c840e63541e3641841a64041c3104999d06fd15e264914506eca820d5415b05681ba6a0842a6d941bb104841a6b2419f057983e6168426612415f057841e10a98bd057d8d610898b104fd9766658cd2664413786581be04d81c20d2837269b4137070a196646834664440f304d813e03c991504fc422109991d04dd952649841e65c40f310a9945024c1ce083a1ba09c402f18085fe00b81d602491f603ca0da085827669140f302481d68d58012139807d024c1d600b80125af80f20398b1e13f8602836856a02485fe6fb40f3075802e03c96c20369342171963a093801216f96ba1699f1206e8f2685e8d6a17796167c6813604f9c7e5a340f300b81d60369342171963a00496be17996160c485ee556402f17180f20a785f200b40f303c829e00b40f3036a0aa036815e1789f62036801216fa0ae03c891e257929207840f317880da23a822608b80f277b8f1a7808cb284287ba16f82a21f7880248091ee479819e75a870e47c8b1619142270a891dd03cc2a247a402f11582264d4934e00b81d64d085c64cb8caa25785be7a0858607d933e235934a067886a3c281b603c823e86a89122009331089c5e600bc456075934216f934e25785c64cb822600ba2e63bb8c424cca11e239830d00bd34e0759342171932e32a895e4ca85be4cf88d64d2a1ce38b819e06d8f0a3c080f238d8e626888fa684f8ede45e83e2200863200b445b310a2e612a422700485c64cb81d64d09336256934e4d288ea0898f0a03c87f626a4457075a355055c012055861d114cb4e1de44031da8ee90b2c4020b2444f10094310afc4020af444b1009da1072c402072411f100811d049c40255d40130048125061c40206144431009f490cfc4020cf443f1009711058c402058443b10098c1044c40204441671008165053c4020534397100839510dc4024fa443310090bd011c402011442f1008f0d101c40254d43fb10091b90fdc40274f43f3100a2550e4c4020e4437b10083790fbc40261d43eb1008d090f7c4021f343d310087b10efc40286743bb1009bf90edc40279843af10094150eac4023e4438b100a0ed0e1c4027c2430310083010e0c4028d4436b1009db50d8c4028ac434f100a2450cdc402864432f100a1750cac40284b4327100a0290c8c40283c431b1009fed0c2c4027c543071008eb10bfc40233042fb1009ca10b9c4020b942f311081250bac40214a42df10083ed0b6c4020fd424b1008249084c05e01b99720849a4d0b4c60e000401f04a801d0b3c00a0b3840a10198490b3d8b2104983d055c39a077860a100815610097c2728943205142cb01b826e7679f2d0b0dc063229c49071c1c60b0841a7158fd26e942c36d69b423229b4d0afc10a01198c10adc01274d82af274817d0aac60a6fb42a70049d46030428f09e8c3d038c0e24784057170824e06e401f0078055022c01e02240cb00780c90a2c01e1bf42870078b3909fc01e21342730079f6907ac01e07a42430078cf508ec01e19e422b0079c19086c01e7e2420f0079e05080c01e7374043007804107cd1824978aa246341ef2598559079c5c250441d3102a2b5071dbda0719bad072c9de4a341c310a81c2658832a64d41c30d6832e6ca41bf06f835e51741bf69c83466b041a30048b51066c532066835e0d89969066db1a6b340530669ad60149bc1066c19a107842a6f6419b6b984266ab417f004942505dccfe41f40d70049d45030c012035812500ac036004802a0494093180801242f9d9a02480c278287261dc8e5609d9b6e6a79ba26e29a3e695821605d40c378285fe02480120498776171827209d887e030819a05fa252619419b6318406618417f1da8776767953620a97423409bd66bd84066fc417b6e89a3e2179b8905dc556356416f11083760b640e3170920102ac176038409317f8012049816e84c80aa0b59d3628f80e684b82c2024968259f88ea8598e6a7809dde171962d024c0e607585be00487f205e817e39a9e4a853809268888ea47f96aa06f966105fce0a7809cfe337417b039801204985be05e8e6a36b8dc610b417b03987f200481d6792a14e688966623b96ae06f920105bc1d61d1801204980e684b80aa0b59d3e74d8a3e5af82223ad96ba05e8a9a05b965a70b8aca83e417b004812613f9bd905bcc8a8d0415f07591e20a8963902ac74600480e684b85fe18080120499af263c98f66fb84066e7801217180a904cd61a2c88b1e5bf40e34f98b224ea40ab743810a09c827e44140371159446049401b006860200685fe00d85fa006403700d8f960ac82b60cd801204982ba0ac82b617785ce3ff81fe4094037088801200682b20ad83c62a59066)) (q (ReplayFast.packedGroup 6 0x1801207580b201d80de18683e6039815a0da897601b80e2168851203f40df02c800600481d604789767ed9ee23ba80c622888360378159047c60601dc0767ed88a20758eea7b88976001801220d80de0f98035037c012038817e13084be1c6407700180120758d120f980360da807601b988e02e860a00483e600d836a01b816607d80de16681ed02cc00600481d615a80b225d861e0f98d1200d81660c4836a03c826e01d81f6087988e07b40b318380b103fc1f601783e6123844e63b8136079832a084917d038c3f20978311037c0aa0a5957102cc0b2031c01200183e502cc01207580b2124812d02cc0b203140570ea900601540b300481d625d80b27ed40c700481d604b40b30c485b20cf40636678172645405b10b8011015c3aa0ed9dc60b7403f00180e62a68e3a17ca0c100ec43e0b1403320983e5001c01200c80063459d4200b852605240330019ede345a116265811e004802e10e837208b94ea25d9fbe3ba88b60c3a11a00ca16a0c2861e03185060fc403304e81424ce400700e80060158062004802e00c80360649d420fd8222174830e13981c612796b900cc006018802e0048056016803a097a3567eb811e0069e0a1998032073827a174830e139803e061843a110831e0db80b2104847666740b313999c206084821c18bea6d5403f08a876a05a870606081c2670403300485a2260823e1128319005c032005826500ec5260188012181803a049a35500ec60e1818526145811e00e803e89280620668c8d00fc05600b860600480621838526323803e64b811e037403b145811e149a21200e403f145830e1498062047950a0bb862100ec60e18185261378056018801200b803a00a8c8e303803e0d7834669e405b00b82d2004802e0169d42088800601885d20c384e68d582423149bce1169019016c02e0158012051800601880362f98c121c185d20c3805a13980fd016c02e0c38e4201640070158062047801200b800602c814e03882220518d0e3018c1205885f60f18706132818206599d5051c1460f2414f00b80b20018c1600040e300180120c98062038823102cc01202c81e60588062047818e17d8516038c056018811e004802e0f2860a50680df05381e102cc18e058802e015806204785f61458006004801a088861e2f98c1225e870613680b200780de59385a502cc16200b8056018811e06385f61458222004941a03882a202c418f00485ee0158d0e089806206385c2128418f00485ee0158d0e0898062167416378280070158062047801200b816214585ee00d8b4e0fda3563d181b6018811e5b096be58e96ba00196a1058c056018811e00b85f6343816200d81560a94163018811e17d8d0e015801200b85261819d420568c8e159814f0a7857d015c01205384fa395805600b860618282aa6f4842a0ad9abd053c056088806208c405700480561458526058811e05383aa0c3818e018802e006987204283360fc808e0bf89d227c860e16c81f68758982090801e3a58c5a034816a198877a3078c8e60c84ee401813a87398fd07dc05e01b8235015c01201581f60428072174836107dc01201581f60b989d204282d907dc072015415f0048382030405701580120c384e6063802e61c9846004815e260827a0598235015c18e0f58062047801217b817e1749dca8b9805606dc29e4d293524d3932e4cf80070019f59015d3425b096ba5af805658e418f8d5806300485ea17583f200b85ea17580da17c825222d89a2047801206d81f6018a16a149861e3019f7627889e60618cca767406304780da164802e17a85d60c380120c582a2585a17a58e806206396bd0c5c11e164801200b91fe45f91e203884462b0422700ba17a58e96be1709b8507fc54e58e41f706d802e00d8526036811e004859205681e208982a2403857245f41e3159942106dc01217a830e13980da00b80d6149822278281920fd81c60ce411f17881b622481b60479ede0789e3a34580123baa0461ee8b260cc41e3845a0c5031c01200b852630699a28308c8e03181e106de35607d96ba5af811e00485e67a096c25a885a626085de0c39efa3c694ba79981b60c585a258e41f70a7811f04793427b7811e4d08d164cc8f1207d92ca031934a2a9811e4d0a1164cd87ee4cfa1ce0e9411f04785868d3411f8d3801204785160c385ce4cb83da179935207d92ca13e9e824cf934a2559f120ff8f2206088021fd87de36c93324cd933a74c8485047c01207d92ca13e92ca004802e17385de4cb82a6750830e0f683826d09aba07f835a0d794da3d9811d07dc22217993520e593420a8914a1739e8207da2624cb9332591934a20083fd0e5c02e0888526345861d079c1e650b4147782814507bd20648091fe37381ee47c4373145802e345889218785de85a435708082810d2c0da4d3430f00480a7029807e4c640a70c389a60d580e613f834a344956a55895663198b1e029954e209954a2018eba2a69552388871d0d2c34a) (ReplayFast.packedGroup 6 0x1840770338141018c022014806201980120ab82e5018c02e1838052008802600498460678076018805501dc60e008802e12c83c617a802605f8b122c389e227480520428012067984604180620a38952095816609f809a8d540632608165014c05200b8012009860e00c819e6118022018801237682220f085d21738a820af831d018c052183803200880120fc82224dc4053008802e183803201485ea175815d014c60a008802e009860e00c810a004817e2c38b12024806234580e663b805201d882603f406300b860e0098032008810a05f8b0e2c4809200480f244f80be027842a1099aa20d09a6a01f8061024c01206798460418236697827a09b90c6024409f027835243c409f6eb835a6ac409b34580e901fc0120e485ce0c140330048022049817d008c03200b860e182809e17885ea0098036004802275081920f3402300d807204180222739d7100cc09e0948026183802e00d8106004803236e80c2026801d00cc09e183802e0098036028800e0048026183802e00d834e182809e175807e17885f217a825201c810600c81fa032829202b812222a88c603e842610680a66709afa1209b5604c8bfe2d386e904cc60e0048b8614d9b3e14f813103ec60e00b809e01f80ae009801203e840a672846a6c1403301c80c27ec89821c3880e00c40fb027860e00b802601f85ea00d80720049b526c5847611e99de6f980c27ec82f61e9898200c409f00b860e182809e009801204e80f9029c60e00480a61069b4104ec60e00b802600d80120fd802e1838026027860a00481468b9813a12a96b9051c14a05140fb03ea04d04ec01203ec03601c838a0648151029c01200b9c0603e837d027c026183802e00d8012027842e02981de0fb40a70048026183802e00d842e02940eb2098acd029c02e183802600d801275c8026183802e00d813a02780120c8860e00b801200d8a3e0548d16039803e13f96d25b58b1e6f1878e17096965909ebe17480c205d99de6f99b5211f80a5027c02e009860e00d8072041805a004814e03a803601c8106016801205380ba0278c52064815280f415b0659bc5054c1c6052815207482c1053cb5a1d883f9051dc560519be9052dc56109840a6e641471069b59009ce56183801200b8026268820e17c800605140273959e0a0094147031877600482521759d9e5d0840504ec0822098d49047c11e0434137741828206ba2c1044c4162b7805102fc0be0d9951100fcd1200f410f00180e5027c90e25d81d626582828a99ed208d81f602741070ac82ba00d40f71da83e5030c072110404f410999671b804e723408b1069ba26e58c8a02240b3638986210a98f1022c41a334817a5fb405b00481d604d403f016860600f405b016808a02d81d617685ee030408b01c80b1016c03e181803e004808a016807203ac1de03d408b27480b6075817e00d403f041808a07589d203a80b600f812e004403f4288072022855e3c485ee02d81d627480ea17c801233889767b8803e0998016096a2c100fca3e2948012075a1160ba839e00f813a74083b2038841a6e5403f00fa03d03ac5da00485ee03a40b710080c5022c01a00181d6187810e25c811202d816e3e6808a7a740b734080b5038dc827248c8a72140b7043811200483de038897217c899e17b9e9e26e82ea38a837602d807208083e9044c10e25c811200481d626e876a04b410f01b810e7ed411317680120cb85ee044410f2268012267816e3e68072022826625d8d0204341072299fb5010c09a010409f0278201038c2f229080e20e380722128856076802e28a40e30bc839a24b82d625183ee0a040df618986625440b30b9801100ed86210798c500cc9061144027001860e004802e05180260f9876a1c187720e18afa10f814a0de82ce60e82ca00e83be6238a8e72b9a8e00ca25900ec0120f98772052887a0ef40332f38bb6037402703880260068012051860e00b800605282ce60e81f600c803a2538106095820209b81ea09f88527b4850e1059a8d00cc60e00b80e20098032004814600182ce60e8a326a381f6006801205283e61d5814e0b2895208d820203380b2105414f33e8d19038c0328d540df1e280de6f2403b052840500cc0260048146183802e001843e00e9a8e00c82c500ec03a004860e05283e61da8e022a580328c940df1049ab500ec012183941a18380120f9876a1c180e60389a8e2f39e7600c81f203b821e08540270048146183802e001814a068876a009875e039803238081de00e814d009c14600181a2088860e004802e051876a04a81221dc80060379a8e006815a007802608e8415056e04e8968a9e44f414f03f9a8d052c7760f94147183860200d40ab02a95720a68435050c01a007404f1a88b9e013888504ed98665b841a650413710e89760d541272749d71047c11e1f487fe5a3411f59687da59440ff2b8829607c403300c8011038c012037c43e77540b722888aa02d40d307da1d502cc0d2007406f))) (q (q (ReplayFast.packedGroup 5 0x8d580220e8839e149839a00085d60049d3a01287260dd82b20829fae0078b4e021804e12a9019012c00200480c60129fae020a276210806a025404b81380aa02b403300880120009d3a09785d60e7804a0e683a201c803208da09a26080c60da808201ea04d00bc02e01d40af00b80e1029c02e02c40a300b831100ac02e00a409f00b83c9026c02e3be409700b9c75024c02e632408b00b9add00dc02e00d407f00b85b9014c02e6f4400300b801201f81fe00080520089ade0f29bd276380171088015014c02e00480020149d41000c02e183807e00481fe000407f008802e01f801202285c2000408b0a7932e03682a2478407f0a8829e0d2920101ec02e038808a720406f10981b1014c022055400b0148009019c02e1da8035018c02e24f98ae037403b00b803a638404b00b8001005c02e0189bc6012802e01f80626f1801671487a206284d67ec9971005c02e0059972018818a6f1401700b80626f1804a2d7806e00480660ac801604080c201e8b7e87685ea7e5407b00ba29601d9f3d01bc01200b806e018803612f802e01b807a04080366f198d663683ae0bf82be3b4826a5458166062997101fc06200b815a710407b00b9c420438bbe0189bc5007c02e007406f00b80620129bc5018c02e1839c59015c4b2015405f008805b00b861d014c02e6188412638404700b9ae271184126e3404300b98d100fc02e04b403300b8281005c05e0408041003c02200481d60439fbe7b8802600c84fe00596d2740813e003a03d005c0120059d7201b81220088eea204802600c9fb623481d67ef88b67b889760438f1200f8996011812e09285ea811a0c22c78eba30e9c91011c10e00196da481966a5a78e3a2c782e100cc022025402700880b5005c022004802610b80460fb81de01e803e00c80e60758a522928a3e27489ce2658c56187885606a81a629085122e49cfa0918eea7b8801654587ba2049742175a1ce0a581be3864047009801a0118072016404700f81d6009801210b89d600689725a29e9e229807204d80ba1689d420868156077820614485f500cc1d6009801210b80128999d41009c032031801a27389d6009802225c801203d89b900cc02225d81d67a488b6075899601f8029009c286031402300b860e0098106014805e004802204280320678166611804617a8276260806205f8b0e254828e08080060248262044409303b88268d5407f274824e045811a0048056401895217b9741018c60a) (ReplayFast.packedGroup 3 0x5c02e00e8016022403b01b923900bc05201b9bed00ac0023318cbe252812204a801e00485d217585b600a809e1da9dd207286060ba804641f86828d5811e244802e09c400b0008982097801e004802200285d200182ea00e80920c0809d002c1222608002004800a278804214985d20f182da01981b9010c9e2004843e00f804214482d9002c002260825e00480320108512023803e1d58009010c0120f1803a02480560274033260800209780121c489f2274800a2c080420298289002c00a0188951007c0d6008801e0888059007c00e004803200782fa05f401f00085d6)) (q (ReplayFast.packedGroup 2 0x825e0018432168802a026400f007800a1818035002c01e004800a00f800e000805e175801a26080d28d5401b007800e000805e124808e27885b609782ba0048032028400b00980020318e56097800a01f800600a400b031877600085a2017801a0049c9e16b89e610c800a149a091) (ReplayFast.packedGroup 1 0x22007801200080161818009000ce56003802600380c62608012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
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
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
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
  have Z2060:=zu 39 0 [37,35,47] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  intro h8 h16 h26 h64 h70 h78 h90 h95 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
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
  have good : Claims4 f s25388 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1095,(zp true [19,22,37] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u8 Z2067 8),(zp true [47,55,62] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2876,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u8 Z1220 8),(zp true [21,37,55] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 (R u95 Z1655 95) 96),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R u96 (R u95 Z1655 95) 96),(R u96 (R u95 Z1655 95) 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z968,(zp true [14,21,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1890,(zp true [26,37,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1133 70),(zp true [19,35,37] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2101 u72 72),(zp false [17,23] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2946,(zp false [29,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z310 8),(zp true [11,14,21] [] 0 0 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1368,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1368,Z1368⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z615,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z615,Z615⟩,⟨Z1756,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 42 1 (by decide))⟩,⟨⟨Z997,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z997,Z997⟩,⟨(R Z1968 u6 6),(zp true [28,41,47] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2776,(zp false [20,23,27] [] 0 0 (by decide)),Z2776,Z2776⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1167,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1167,Z1167⟩,⟨Z2206,(zp false [20,24] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3047 u124 124),(zp false [51,53,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [11,19,35] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u96 Z1444 96),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 48 0 (by decide))⟩,⟨⟨Z1019,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨Z2006,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z2006,Z2006⟩,⟨Z2819,(zp false [20,29,57] [] 0 0 (by decide)),Z2819,Z2819⟩,(zp true [14,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [37,38] [32] 0 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u95 Z1189 95),(zp true [21,26,62] [] 0 0 (by decide)),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,22,37] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1528,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk49.1.1.1.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z883,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z883,Z883⟩,⟨Z1870,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z1870,Z1870⟩,⟨Z2666,(zp false [17,27,29] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 55 2 (by decide))⟩,⟨⟨Z1036,(zp true [14,41,55] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z2051,(zp true [38,41,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2852,(zp false [23,29,51] [] 0 0 (by decide)),Z2852,Z2852⟩,(zp true [21,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [22,55] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1100,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1100,Z1100⟩,⟨Z2077,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2077,Z2077⟩,⟨Z2880,(zp false [27,33,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u96 Z1232 96),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u96 (zu 63 1 [62,47,31] (by decide)) 96)⟩,⟨⟨(R u16 Z576 16),(zp true [11,26,38] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 Z1662 96),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨bk49.1.2.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 37 4 (by decide))⟩,⟨⟨Z984,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z984,Z984⟩,⟨bk109.1.1.2.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u70 Z1140 70),(zp true [19,35,62] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z343,(zp true [11,14,28] [] 0 0 (by decide)),Z343,Z343⟩,⟨(R Z1385 u31 31),(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2328 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,35,38] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1001,Z1001⟩,⟨(R u70 Z1976 70),(zp true [28,55,62] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2784 u126 126),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(zp true [11,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u95 Z1176 95),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3074 u64 64),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [22,35,38] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [11,41,55] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),Z1847,Z1847⟩,⟨Z2626,(zp false [17,20,53] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 51 4 (by decide))⟩,⟨⟨Z1024,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨Z2021,(zp true [37,38,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2835,(zp false [20,51,53] [] 0 0 (by decide)),Z2835,Z2835⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [37,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1193,(zp true [21,28,55] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2242,(zp false [27,51] [46] 0 1 (by decide)),Z2242,Z2242⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u78 Z498 78),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u96 (R u95 Z1600 95) 96),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,23,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨(R Z908 u26 26),(zp true [14,19,35] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1877,(R (R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u26 26) u90 90) u124 124) u126 126),Z1877,Z1877⟩,⟨(R Z2676 u124 124),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1041,(zp true [14,47,55] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z2055,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨(R Z2861 u64 64),(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(zp true [21,37] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1108,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1108,Z1108⟩,⟨Z2083,(zp false [3,20] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2887,(zp false [27,51,57] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u96 Z1242 96),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z589,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z589,Z589⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,54,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 38 4 (by decide))⟩,⟨⟨Z989,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1939,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨Z2750,(zp false [18,27,29] [] 0 0 (by decide)),Z2750,Z2750⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90) u124 124),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1151,(zp true [19,37,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2176,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2176,Z2176⟩,⟨Z2999,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u72 72),(zp true [11,14,41] [] 0 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1395,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1395,Z1395⟩,⟨bk45.2.1.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1781,(R (R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1781,Z1781⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨(R u70 Z1982 70),(zp true [35,37,47] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2795,(zp false [20,27,29] [] 0 0 (by decide)),Z2795,Z2795⟩,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1180,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1180,Z1180⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,21,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1483,(zp true [22,35,62] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [11,47,55] [] 0 0 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1853,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨Z2647,(zp false [17,23,27] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 53 2 (by decide))⟩,⟨⟨Z1028,(zp true [14,37,55] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z2032,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨Z2839,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z2839,Z2839⟩,(zp true [19,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,(zp true [21,35,41] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨bk43.2.1.2.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 (R u95 Z1604 95) 96),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z933 u90 90),(zp true [14,19,62] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,(zp true [26,28,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2680 u124 124),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1065,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1065,Z1065⟩,⟨(R u8 Z2059 8),(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2867,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z2867,Z2867⟩,(zp true [21,55] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1122,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1122,Z1122⟩,⟨(R Z2097 u72 72),(zp false [17,18] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2892,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1305 u90 90),(zp true [21,55,62] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk109.1.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z611,(zp true [11,28,38] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1731,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 41 3 (by decide))⟩,⟨⟨Z993,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z993,Z993⟩,⟨Z1964,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1964,Z1964⟩,⟨Z2759,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2759,Z2759⟩,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1158,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1158,Z1158⟩,⟨Z2201,(zp false [18,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1422,(zp true [22,26,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 47 3 (by decide))⟩,⟨⟨Z1009,(zp true [14,28,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u70 Z1988 70),(zp true [35,38,55] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2808,(zp false [20,29,39] [] 0 0 (by decide)),Z2808,Z2808⟩,(zp true [14,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [35,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u95 Z1185 95),(zp true [21,26,38] [] 0 0 (by decide)),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z455,(zp true [11,21,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R u95 Z1506 95),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R Z2483 u80 80),(zp false [6,18,23] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1862,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z1862,Z1862⟩,⟨Z2652,(zp false [17,23,53] [] 0 0 (by decide)),Z2652,Z2652⟩,(m.conC 3 (by decide))⟩,⟨⟨Z1032,(zp true [14,38,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z2046,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2046,Z2046⟩,⟨Z2844,(zp false [23,27,54] [] 0 0 (by decide)),Z2844,Z2844⟩,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,(zp true [21,35,62] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 62 0 [63,58,54,46,30] (by decide)) u31 31) u64 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u96 (R u95 Z1608 95) 96),(zp true [22,55,62] [] 0 0 (by decide)),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨bk113.1.2.1.1.1,(zp false [6,27,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z957,(zp true [14,21,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1886,(zp true [26,35,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.1.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1090,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1090,Z1090⟩,⟨Z2063,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2871,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z2871,Z2871⟩,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [22,41] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1096,(zp true [19,22,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u8 Z2068 8),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2877,(zp false [27,29,53] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [41,62] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1223 u32 32),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.2.1.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u96 (R u95 Z1656 95) 96),(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),(R u96 (R u95 Z1656 95) 96),(R u96 (R u95 Z1656 95) 96)⟩,⟨(R u113 Z2521 113),(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 37 0 (by decide))⟩,⟨⟨Z970,(zp true [14,21,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 61 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1134,(zp true [19,35,41] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,27] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2958,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩⟩,⟨⟨Z340,(zp true [11,14,22] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1369,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1369,Z1369⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z616 u80 80),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1768,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨Z998,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z998,Z998⟩,⟨(R Z1969 u6 6),(zp true [28,41,55] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2781 u126 126),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zp true [11,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z88,Z88⟩,⟨(R Z1172 u31 31),(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,27] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3054,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u8 Z363 8),(zp true [11,19,41] [] 0 0 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u96 Z1445 96),(zp true [22,26,62] [] 0 0 (by decide)),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z724,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z724,Z724⟩,⟨Z1837,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 51 0 (by decide))⟩,⟨⟨Z1021,(zp true [14,35,37] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z2017,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨Z2821,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2821,Z2821⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [37,41] [16] 1 0 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1190,(zp true [21,28,35] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u78 Z486 78),(zp true [11,22,38] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u96 (R u78 Z1548 78) 96),(zp true [22,38,62] [] 0 0 (by decide)),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1873,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1873,Z1873⟩,⟨Z2670,(zp false [17,27,51] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 55 3 (by decide))⟩,⟨⟨Z1037,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z2052,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z2052,Z2052⟩,⟨Z2853,(zp false [23,29,53] [] 0 0 (by decide)),Z2853,Z2853⟩,(zp true [21,35] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [22,55] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1102,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1102,Z1102⟩,⟨Z2078,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z2078,Z2078⟩,⟨Z2881,(zp false [27,39,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u96 Z1236 96),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u96 (zu 63 1 [55,47,31] (by decide)) 96)⟩,⟨⟨(R u16 Z577 16),(zp true [11,26,41] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 Z1664 96),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z985,(zp true [14,21,62] [] 0 0 (by decide)),Z985,Z985⟩,⟨bk109.1.1.2.1.2,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2734,(zp false [18,23,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1143,(zp true [19,37,38] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [29,53,57] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z344,(zp true [11,14,35] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1388,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1388,Z1388⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,35,41] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z1774,Z1774⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1002,(zp true [14,26,37] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u70 Z1979 70),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2785 u126 126),(zp false [20,23,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1177,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1177,Z1177⟩,⟨(R u43 Z2225 43),(zp false [20,39] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3075 u64 64),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1466,(zp true [22,35,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1849,(R (R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨Z2628,(zp false [17,20,54] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 51 5 (by decide))⟩,⟨⟨Z1025,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨Z2022,(zp true [37,38,55] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2836,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2836,Z2836⟩,(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,(zp true [37,55] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R u95 Z1194 95),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨bk43.2.1.2.1.2.2,(zp false [29,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u78 Z503 78),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 (R u95 Z1601 95) 96),(zp true [22,41,62] [] 0 0 (by decide)),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1879,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1879,Z1879⟩,⟨Z2677,(zp false [17,29,51] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 59 0 (by decide))⟩,⟨⟨Z1042,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨(R u8 Z2056 8),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2864 u64 64),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(zp true [21,38] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1110,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1110,Z1110⟩,⟨Z2086,(zp false [6,20] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2888,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u96 Z1245 96),(zp true [21,47,55] [] 0 0 (by decide)),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨bk45.1.2.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z593,(zp true [11,26,62] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨Z990,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z990,Z990⟩,⟨Z1943,(zp true [26,47,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2754,(zp false [18,27,51] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u26 26) u90 90) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1152,(zp true [19,38,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2177,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2177,Z2177⟩,⟨bk43.2.2.2.2.1.2,(zp false [33,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z349 u72 72),(zp true [11,14,47] [] 0 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1410,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1410,Z1410⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,35,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1782,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1782,Z1782⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1006,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨(R u70 Z1984 70),(zp true [35,37,55] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2796,(zp false [20,27,53] [] 0 0 (by decide)),Z2796,Z2796⟩,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1181,(zp true [21,26,28] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk107.2.1.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,21,38] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1490 u31 31),(zp true [22,37,41] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨Z2435,(zp false [6,17,57] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1856,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z1856,Z1856⟩,⟨Z2648,(zp false [17,23,29] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 53 4 (by decide))⟩,⟨⟨Z1029,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1029,Z1029⟩,⟨Z2038,(zp true [37,47,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2840,(zp false [23,27,29] [] 0 0 (by decide)),Z2840,Z2840⟩,(zp true [19,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [37,62] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1204 8),(zp true [21,35,55] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 (R u95 Z1605 95) 96),(zp true [22,47,62] [] 0 0 (by decide)),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨bk113.1.1.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨(R Z934 u90 90),(zp true [14,21,22] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1883,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 59 3 (by decide))⟩,⟨⟨Z1070,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1070,Z1070⟩,⟨Z2060,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨Z2868,(zp false [23,53,54] [] 0 0 (by decide)),Z2868,Z2868⟩,(zp true [21,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1124 70),(zp true [19,26,47] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2098 u72 72),(zp false [17,20] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨bk113.2.2.2.1.2.2,(zp false [27,54,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z300,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z300,Z300⟩,⟨Z1306,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1306,Z1306⟩,⟨bk109.2.1.1.1.1,(zp false [3,18,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z612 u80 80),(zp true [11,28,41] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1742,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨Z994,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z994,Z994⟩,⟨(R Z1965 u6 6),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2760,(zp false [18,51,53] [] 0 0 (by decide)),Z2760,Z2760⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zp true [26,35] [32] 0 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1160,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z2202,(zp false [18,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z359 8),(zp true [11,14,62] [] 0 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1423,(zp true [22,26,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 47 4 (by decide))⟩,⟨⟨Z1016,(zp true [14,28,41] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u70 Z1989 70),(zp true [35,41,62] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2809,(zp false [20,29,51] [] 0 0 (by decide)),Z2809,Z2809⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z139,Z139⟩,⟨Z1186,(zp true [21,26,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk107.1.2.2.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z459,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z459,Z459⟩,⟨(R u95 Z1507 95),(zp true [22,37,62] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R Z2484 u80 80),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1863,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),Z1863,Z1863⟩,⟨Z2653,(zp false [17,23,54] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 54 5 (by decide))⟩,⟨⟨Z1033,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1033,Z1033⟩,⟨Z2048,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨Z2846,(zp false [23,27,57] [] 0 0 (by decide)),Z2846,Z2846⟩,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u8 Z1211 8),(zp true [21,37,38] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u95 Z1624 95),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z958,(zp true [14,21,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1887,(zp true [26,37,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 61 0 (by decide))⟩,⟨⟨Z1091,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨(R u8 Z2064 8),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2872,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z2872,Z2872⟩,(zp true [21,62] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [22,41] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1097,(zp true [19,22,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u8 Z2069 8),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2878,(zp false [27,29,57] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [47,55] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u96 Z1229 96),(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z565,(zp true [11,26,35] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u96 (R u95 Z1658 95) 96),(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),(R u96 (R u95 Z1658 95) 96),(R u96 (R u95 Z1658 95) 96)⟩,⟨Z2522,(zp false [6,39,57] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 37 1 (by decide))⟩,⟨⟨Z981,(zp true [14,21,55] [] 0 0 (by decide)),Z981,Z981⟩,⟨bk45.1.1.2.2.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u70 Z1137 70),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [29,51,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z341,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z341,Z341⟩,⟨Z1374,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1374,Z1374⟩,⟨bk109.1.2.1.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R Z617 u80 80),(zp true [11,28,62] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1769,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z1769,Z1769⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 42 3 (by decide))⟩,⟨⟨Z999,(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z999,Z999⟩,⟨Z1970,(zp true [28,47,55] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R Z2782 u126 126),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1173 u31 31),(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨bk43.2.1.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3067,(zp false [51,54,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [11,19,47] [] 0 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1447,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1447,Z1447⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z750 u31 31),(zp true [11,38,62] [] 0 0 (by decide)),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1840,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 51 1 (by decide))⟩,⟨⟨Z1022,(zp true [14,35,47] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2018,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2018,Z2018⟩,⟨Z2823,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2823,Z2823⟩,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨Z165,(zp true [37,41] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R u95 Z1191 95),(zp true [21,28,37] [] 0 0 (by decide)),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u78 Z492 78),(zp true [11,22,41] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),(zp true [22,41,55] [] 0 0 (by decide)),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u49 Z2505 49),(zp false [6,20,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 28 0 (by decide))⟩,⟨⟨Z906,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z906,Z906⟩,⟨Z1875,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1875,Z1875⟩,⟨Z2673,(zp false [17,27,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(m.conC 9 (by decide))⟩,⟨⟨Z1039,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1039,Z1039⟩,⟨(R u8 Z2053 8),(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2856,(zp false [23,29,54] [] 0 0 (by decide)),Z2856,Z2856⟩,(zp true [21,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [22,62] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1104,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1104,Z1104⟩,⟨Z2080,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2882,(zp false [27,39,57] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [47,62] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u96 Z1238 96),(zp true [21,38,62] [] 0 0 (by decide)),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩,⟨⟨Z579,(zp true [11,26,47] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u96 Z1669 96),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨bk49.1.2.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨Z986,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z986,Z986⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2748,(zp false [18,23,54] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1148,(zp true [19,37,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2155,(zp false [17,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z346,(zp true [11,14,37] [] 0 0 (by decide)),Z346,Z346⟩,⟨(R u95 Z1391 95),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨bk45.2.2.1.1.1,(zp false [3,27,33] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,35,47] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1779,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1779,Z1779⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 44 2 (by decide))⟩,⟨⟨Z1003,(zp true [14,26,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1980,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1980,Z1980⟩,⟨(R Z2786 u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(zp true [14,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [28,55] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1178,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1178,Z1178⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zp true [11,21,26] [] 0 0 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1471,(zp true [22,35,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1850,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1850,Z1850⟩,⟨Z2645,(zp false [17,20,57] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 53 0 (by decide))⟩,⟨⟨Z1026,(zp true [14,35,62] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z2025,(zp true [37,47,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2837,(zp false [20,53,57] [] 0 0 (by decide)),Z2837,Z2837⟩,(zp true [19,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z182,Z182⟩,⟨Z1197,(zp true [21,35,37] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R Z509 u90 90),(zp true [11,22,62] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 (R u95 Z1602 95) 96),(zp true [22,47,55] [] 0 0 (by decide)),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [14,19,55] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1880,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1880,Z1880⟩,⟨(R Z2678 u124 124),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1044,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1044,Z1044⟩,⟨Z2057,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2057,Z2057⟩,⟨(R Z2865 u64 64),(zp false [23,51,53] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(zp true [21,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1113,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1113,Z1113⟩,⟨Z2089,(zp false [6,53] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2890,(zp false [27,53,54] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [55,62] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1250 u72 72),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 Z2312 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 9 (by decide))⟩,⟨⟨Z599,(zp true [11,28,35] [] 0 0 (by decide)),Z599,Z599⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨Z991,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z991,Z991⟩,⟨Z1949,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1949,Z1949⟩,⟨Z2756,(zp false [18,27,53] [] 0 0 (by decide)),Z2756,Z2756⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u26 26) u90 90) u126 126),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1154,(zp true [19,38,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2178,(zp false [18,20] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.1.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z350 u72 72),(zp true [11,14,55] [] 0 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1413,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1413,Z1413⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,37,47] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1784,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),Z1784,Z1784⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨Z1007,(zp true [14,26,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u70 Z1985 70),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2797,(zp false [20,27,57] [] 0 0 (by decide)),Z2797,Z2797⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u95 Z1182 95),(zp true [21,26,35] [] 0 0 (by decide)),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,21,55] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u95 Z1503 95),(zp true [22,37,47] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R Z2456 u64 64),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1858,(R (R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨Z2650,(zp false [17,23,39] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 53 5 (by decide))⟩,⟨⟨Z1030,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1030,Z1030⟩,⟨Z2043,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),Z2043,Z2043⟩,⟨Z2841,(zp false [23,27,51] [] 0 0 (by decide)),Z2841,Z2841⟩,(zp true [19,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zp true [38,55] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1205,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1205,Z1205⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (R (zl 62 0 [63,60,58,46,30] (by decide)) u31 31) u64 64)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u96 (R u95 Z1606 95) 96),(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨Z936,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z936,Z936⟩,⟨Z1884,(zp true [26,35,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1082,(zp true [14,55,62] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z2061,(zp true [41,55,62] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2869,(zp false [23,53,57] [] 0 0 (by decide)),Z2869,Z2869⟩,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u70 Z1127 70),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2099 u72 72),(zp false [17,20] [46] 0 1 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1360,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨bk109.1.2.2.1.2,(zp false [3,20,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [11,28,47] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1754,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 5 (by decide))⟩,⟨⟨Z995,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z995,Z995⟩,⟨(R Z1966 u6 6),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),Z2763,Z2763⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1161,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1161,Z1161⟩,⟨Z2203,(zp false [20,23] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u8 Z360 8),(zp true [11,19,22] [] 0 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1433,(zp true [22,26,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.2.1.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,37,62] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1017,(zp true [14,28,47] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1990,(zp true [35,47,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2810,(zp false [20,29,53] [] 0 0 (by decide)),Z2810,Z2810⟩,(zp true [14,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z141,Z141⟩,⟨Z1187,(zp true [21,26,55] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,22,26] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1517,(zp true [22,38,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R Z2485 u80 80),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,55,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1866,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨Z2654,(zp false [17,23,57] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 55 0 (by decide))⟩,⟨⟨Z1034,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1034,Z1034⟩,⟨Z2049,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2847,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z2847,Z2847⟩,(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90)⟩⟩,⟨⟨⟨bk1.2.1.2.2.2.2,(zp true [41,55] [32] 0 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u8 Z1213 8),(zp true [21,37,41] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk43.2.2.1.1.1,(R (zp false [57,63] [40] 0 0 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u95 (zu 62 1 [63,60,30] (by decide)) 95)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 (R u95 Z1652 95) 96),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u96 (R u95 Z1652 95) 96),(R u96 (R u95 Z1652 95) 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z959,(zp true [14,21,37] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1888,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 61 1 (by decide))⟩,⟨⟨Z1093,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1093,Z1093⟩,⟨(R u8 Z2065 8),(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2873,(zp false [24,27,53] [] 0 0 (by decide)),Z2873,Z2873⟩,(zp true [21,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1099,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1099,Z1099⟩,⟨Z2076,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨Z2879,(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1231,(zp true [21,37,62] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u96 (zu 63 1 [62,55,31] (by decide)) 96)⟩,⟨⟨Z568,(zp true [11,26,37] [] 0 0 (by decide)),Z568,Z568⟩,⟨(R u96 (R u95 Z1660 95) 96),(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),(R u96 (R u95 Z1660 95) 96),(R u96 (R u95 Z1660 95) 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 37 3 (by decide))⟩,⟨⟨Z983,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z983,Z983⟩,⟨bk109.1.1.2.1.1,(zp true [26,41,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u70 Z1138 70),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z342,(zp true [11,14,26] [] 0 0 (by decide)),Z342,Z342⟩,⟨(R Z1383 u31 31),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk109.2.1.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,35,37] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1771,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90),Z1771,Z1771⟩,⟨bk113.2.1.1.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 42 4 (by decide))⟩,⟨⟨Z1000,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1000,Z1000⟩,⟨(R u70 Z1973 70),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2783,(zp false [20,23,51] [] 0 0 (by decide)),Z2783,Z2783⟩,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,62] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1175,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1175,Z1175⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u96 Z1456 96),(zp true [22,28,62] [] 0 0 (by decide)),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u95 Z764 95),(zp true [11,41,47] [] 0 0 (by decide)),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1841,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 51 2 (by decide))⟩,⟨⟨Z1023,(zp true [14,35,55] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z2020,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z2020,Z2020⟩,⟨Z2834,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2834,Z2834⟩,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨Z175,(zp true [37,47] [16] 1 0 (by decide)),Z175,Z175⟩,⟨(R u95 Z1192 95),(zp true [21,28,38] [] 0 0 (by decide)),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u107 Z2241 107),(zp false [27,51] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 61 0 [60,57,53] (by decide))⟩,⟨⟨(R u78 Z496 78),(zp true [11,22,55] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u96 (R u95 Z1599 95) 96),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [14,19,26] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1876,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 55 4 (by decide))⟩,⟨⟨Z1040,(zp true [14,41,62] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z2054,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2054,Z2054⟩,⟨Z2859,(zp false [23,29,57] [] 0 0 (by decide)),Z2859,Z2859⟩,(zp true [21,37] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [22,62] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1106,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1106,Z1106⟩,⟨Z2081,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z2081,Z2081⟩,⟨Z2885,(zp false [27,51,53] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1240,(zp true [21,41,55] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R Z1677 u80 80) 96),(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u96 (R Z1677 u80 80) 96),(R u96 (R Z1677 u80 80) 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨Z988,(zp true [14,22,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,47,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2749,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z2749,Z2749⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90) u124 124),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1149,(zp true [19,37,55] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2175,(zp false [17,53] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(zp true [11,14,38] [] 0 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1394,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1394,Z1394⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1780,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 44 4 (by decide))⟩,⟨⟨Z1004,(zp true [14,26,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1981,(zp true [35,37,38] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2787,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩,(zp true [14,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u95 Z1179 95),(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,21,28] [] 0 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1472,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1472,Z1472⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [11,41,62] [] 0 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1851,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),Z1851,Z1851⟩,⟨Z2646,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2646,Z2646⟩,(zb 53 1 (by decide))⟩,⟨⟨Z1027,(zp true [14,37,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z2026,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2026,Z2026⟩,⟨Z2838,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2838,Z2838⟩,(zp true [19,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z187,Z187⟩,⟨Z1201,(zp true [21,35,38] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u96 (R u95 Z1603 95) 96),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z932,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z932,Z932⟩,⟨Z1881,(zp true [26,28,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2679 u124 124),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 59 2 (by decide))⟩,⟨⟨Z1064,(zp true [14,47,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u8 Z2058 8),(zp true [41,47,62] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2866 u64 64),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(zp true [21,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1121 u6 6),(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2092,(zp false [9,20] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨Z2891,(zp false [27,53,57] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1304 u90 90),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z605,(zp true [11,28,37] [] 0 0 (by decide)),Z605,Z605⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨Z992,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z992,Z992⟩,⟨Z1955,(zp true [26,55,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2757,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z2757,Z2757⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1155,(zp true [19,41,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2200,(zp false [18,27] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1421,(zp true [22,26,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.2.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,37,55] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 47 2 (by decide))⟩,⟨⟨Z1008,(zp true [14,28,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u70 Z1987 70),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1184,(zp true [21,26,37] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u95 Z1505 95),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨Z2482,(zp false [6,18,20] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 21 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,47,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1859,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨Z2651,(zp false [17,23,51] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 54 0 (by decide))⟩,⟨⟨Z1031,(zp true [14,37,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2044,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2843,(zp false [23,27,53] [] 0 0 (by decide)),Z2843,Z2843⟩,(zp true [19,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1207 8),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨bk43.2.1.2.2.1.2,(zp false [53,57] [40] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (R (zl 62 0 [63,60,54,46,30] (by decide)) u31 31) u64 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u96 (R u95 Z1607 95) 96),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,⟨bk113.1.1.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z941,(zp true [14,21,26] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1885,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1089,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1089,Z1089⟩,⟨(R u8 Z2062 8),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2870,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z2870,Z2870⟩,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u70 Z1131 70),(zp true [19,28,47] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2100 u72 72),(zp false [17,23] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zp true [11,14,19] [] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1362,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨bk109.2.1.1.1.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z614 u80 80),(zp true [11,28,55] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1755,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z996,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z996,Z996⟩,⟨(R Z1967 u6 6),(zp true [28,37,47] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2772,(zp false [20,23,24] [] 0 0 (by decide)),Z2772,Z2772⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1164,(zp true [21,22,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2204,(zp false [20,23] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1434 u26 26) u32 32),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,33,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [11,38,41] [] 0 0 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 47 5 (by decide))⟩,⟨⟨Z1018,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1018,Z1018⟩,⟨Z1996,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1996,Z1996⟩,⟨Z2816,(zp false [20,29,54] [] 0 0 (by decide)),Z2816,Z2816⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [35,62] [32] 0 1 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u95 Z1188 95),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,22,28] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1519,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1519,Z1519⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1869,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨Z2664,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2664,Z2664⟩,(zb 55 1 (by decide))⟩,⟨⟨Z1035,(zp true [14,41,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z2050,(zp true [38,41,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2850,(zp false [23,29,39] [] 0 0 (by decide)),Z2850,Z2850⟩,(zp true [21,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.1,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u8 Z1217 8),(zp true [21,37,47] [] 0 0 (by decide)),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u95 (zu 62 1 [63,54,30] (by decide)) 95)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 (R u95 Z1653 95) 96),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u96 (R u95 Z1653 95) 96),(R u96 (R u95 Z1653 95) 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨Z960,(zp true [14,21,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1889,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 7 (by decide))⟩,⟨⟨Z1094,(zp true [19,22,26] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z2066,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2874,(zp false [24,27,57] [] 0 0 (by decide)),Z2874,Z2874⟩,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
