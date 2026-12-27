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
private def s25388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 7527055300772736909352) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 9372026976508780085344) (lf 6510223433) (lf 6510223433)) (node (lf 132507191877809) (lf 1153024870645727282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171595) (lf 116561319788628) (lf 1171595) (lf 1171595)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 14564368585) (lf 6272532570977943535624) (lf 14564368585) (lf 14564368585)) (lf 17114816751)) (node (node (lf 10671546503) (lf 10201563160) (lf 10671546503) (lf 10671546503)) (node (lf 2105533) (lf 102266795671606) (lf 2105533) (lf 2105533)) (node (lf 1990819) (lf 9002857862773317533710) (lf 1990819) (lf 1990819)) (lf 3457353)) (node (node (lf 96218610196615) (lf 7822194193255813709854) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 9371864823832450269238) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 6936741474914936373286) (lf 15906726059) (lf 15906726059)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686309) (lf 7527172394363048755240) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898653896) (lf 1004399484933111844) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 8707800054874742849596) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 6346391613663047041048) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8560054936911655288840) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 7969822186296669536392) (lf 837753101628162072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 12483231802) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 8707655917696434176020) (lf 16443613413) (lf 16443613413)) (lf 3408215)) (node (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153092) (lf 8265096210403906191418) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057627309) (lf 6789194546121779052586) (lf 132507057627309) (lf 132507057627309)) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 1080971125167358006) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 109962706092076) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 950357389318963242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365750) (lf 9003074085033454960744) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 663567) (lf 7379454317788934766616) (lf 663567) (lf 663567)) (node (lf 12416639145) (lf 819750798014988334) (lf 12416639145) (lf 12416639145)) (node (lf 1810637) (lf 1153029265873731592) (lf 1810637) (lf 1810637)) (lf 3309861)) (node (node (lf 120958896783508) (lf 927825094175735832) (lf 120958896783508) (lf 120958896783508)) (node (lf 13893165191) (lf 13691224140) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 6789167521225479897124) (lf 15638257831) (lf 15638257831)) (lf 3162467)) (node (node (lf 128104447402149) (lf 837756400431480862) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806735) (lf 1080973869785677896) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 9002857878166480322602) (lf 132507192058063) (lf 132507192058063)) (lf 1080971123556745246))) (node (node (node (lf 4899151881) (lf 927853686511222860) (lf 4899151881) (lf 4899151881)) (node (lf 16040452267) (lf 9371765739143089799212) (lf 16040452267) (lf 16040452267)) (node (lf 2023623) (lf 1062972119417978928) (lf 2023623) (lf 2023623)) (lf 16846315707)) (node (node (lf 1243039678253408260) (lf 7527055291976643887128) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 68723570860077) (lf 927837189072076846) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 6494019603950962294798) (lf 876645) (lf 876645)) (lf 3424567)) (node (node (lf 1351717) (lf 1143997876692516888) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 139653010145376) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 6936804524210208047140) (lf 132506789388489) (lf 132506789388489)) (lf 3441009)) (node (node (lf 6789194545579406164104) (lf 8855392005370522796062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412365) (lf 9371900865823608832078) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 8560136023695180660784) (lf 62129722695761) (lf 62129722695761)) (lf 878301994438541356)))) (node (node (node (node (lf 1138821) (lf 1080959579020197934) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 131949717815408) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347153) (lf 8707746009480191049784) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476787339) (lf 123158389522528) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 927836089292013612) (lf 11879702697) (lf 11879702697)) (node (lf 14564270233) (lf 6125057697579801018376) (lf 14564270233) (lf 14564270233)) (lf 17249067233)) (node (node (lf 1677893641) (lf 7600878297068635340824) (lf 1677893641) (lf 1677893641)) (node (lf 12685090993) (lf 116560447045686) (lf 12685090993) (lf 12685090993)) (node (lf 7852597349) (lf 8781695092272004923406) (lf 7852597349) (lf 7852597349)) (lf 3490125)) (node (node (lf 8486322024707362447522) (lf 774706005648179230) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 8855392018564662329398) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 8560081975002093977638) (lf 15772246187) (lf 15772246187)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 9371846801737359360040) (lf 15906218149) (lf 15906218149)) (node (lf 1990867) (lf 1044951123033391140) (lf 1990867) (lf 1990867)) (node (lf 16443654356) (lf 8781713131959281877052) (lf 16443654356) (lf 16443654356))) (node (node (lf 96217938911367) (lf 6862900447727854010392) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512781245968597014) (lf 113261375242286) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956932425629850) (lf 8707655911099364409352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537)) (node (node (lf 1302683) (lf 7600959361861928157208) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 113263120072776) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1153024868632461332) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980293) (lf 9372026955618059157562) (lf 13758980293) (lf 13758980293)) (node (lf 1080994218401956012) (lf 8707655929791062081578) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1144003925751349272))) (node (node (node (lf 2617434119) (lf 900827140340645946) (lf 2617434119) (lf 2617434119)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 581655) (lf 950367284923760682) (lf 581655) (lf 581655)) (node (lf 13872496543863466164280) (lf 1153055660864077932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436219401) (lf 756688308603781144) (lf 5436219401) (lf 5436219401)) (node (lf 101717040758936) (lf 7600959373956556062766) (lf 101717040758936) (lf 101717040758936)) (node (lf 778271) (lf 1153051256106614792) (lf 778271) (lf 778271)) (lf 3227943)) (node (node (lf 999886538786652302) (lf 8855392002071987912728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 131955220676686) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 8707628904894762926116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929)) (node (node (lf 128105521160359) (lf 900806794946347038) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 8265069198701746569292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017710) (lf 8707908131370195288106) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1144021518340046878))) (node (node (node (lf 110511187370119) (lf 1008918479804039244) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 8855274919476792344620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 1044957721445335096) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 14295441557) (lf 783709906099617816) (lf 14295441557) (lf 14295441557)) (node (lf 1532079) (lf 954858786836348974) (lf 1532079) (lf 1532079)) (node (lf 1925349) (lf 6789194530728616263694) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 10773348923200854310916) (lf 7379454321087469649950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668906181) (lf 1015928) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461608) (lf 7674692301558441803812) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3252619)) (node (node (lf 8560118009301034107016) (lf 8855446048566051340318) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843434569) (lf 1144027563506466894) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 1153024870511509552) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 918841537910636588)))) (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 123156577386536) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353743) (lf 950352988990685192) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014928) (lf 9003056044246666379320) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1679499) (lf 131954482544752) (lf 1679499) (lf 1679499)) (node (lf 16174686381) (lf 954857687324721196) (lf 16174686381) (lf 16174686381)) (node (lf 1007691) (lf 8560027915313891016712) (lf 1007691) (lf 1007691)) (lf 3318163)) (node (node (lf 84628054252196339615170568) (lf 819738703387082776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 12214829110) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9003083042754686468110) (lf 7315693605) (lf 7315693605)) (lf 3490127)) (node (node (lf 1384489) (lf 783713204634501150) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 1008906380142968886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 6936804525309719674918) (lf 62129722466349) (lf 62129722466349)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1597560) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 9371864816135868874792) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 140751649669156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1153055657642852412) (lf 2023543) (lf 2023543))) (node (node (lf 927828394254614662) (lf 7822131139562495524888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 11677925422) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 10671579283) (lf 900803496679899160) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 13422755912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1153055654958497812) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 57727112224777) (lf 819742001653530654) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432133) (lf 8265060189303468556360) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574799) (lf 6936804527508742930474) (lf 69826572574799) (lf 69826572574799)) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 918844288233209928) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777863) (lf 1071972721200316458) (lf 1777863) (lf 1777863)) (lf 2056315)) (node (node (lf 3422724115) (lf 7527046284777389129752) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 9371846805035894243374) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826975) (lf 8707601871202370748430) (lf 1826975) (lf 1826975)) (lf 3195179)) (node (node (lf 794649) (lf 8855446045267516456984) (lf 794649) (lf 794649)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 6789194542823244169252) (lf 62129453998121) (lf 62129453998121)) (lf 3244397)) (node (node (lf 128104984289445) (lf 8855355976573503766558) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967695) (lf 1008918475039309900) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 1153055656434892842) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 954870334661230632))) (node (node (node (lf 756688309476966532) (lf 112163273277516) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 7822320301741961707564) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973385241) (lf 140751649865788) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 3691192343) (lf 102264782405656) (lf 3691192343) (lf 3691192343)) (node (lf 1499295) (lf 1008901982364893230) (lf 1499295) (lf 1499295)) (node (lf 1925351) (lf 8781442890692871716878) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 1026913085091496068) (lf 9371702681051725103134) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 8855274924974350483510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992018976014504) (lf 1153035864822644772) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3449251)) (node (node (lf 90068884478223274941366282) (lf 1080950780041494558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 1080980466855444564) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 1153049059767681072) (lf 132507192107241) (lf 132507192107241)) (lf 1080958479508570156)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 139649252048936) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 1004393987374891044) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445818463007429755056) (lf 1153051259327840312) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 112161729888388) (lf 13087244408) (lf 112161729888388) (lf 112161729888388)) (node (lf 1089973376418857106) (lf 9372026947921477763116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810635) (lf 8560036922513145774088) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 119309428007049) (lf 7600896311467144855576) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8707601874500905631764) (lf 15906709733) (lf 15906709733)) (lf 3473749)) (node (node (lf 57727112241189) (lf 109961766567966) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 100063880609846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 1153024869840420902) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 10939990040))) (node (node (node (lf 1351813) (lf 17047249022) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 92367299215400) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 1153049061915164752) (lf 8523800631) (lf 8523800631))) (node (node (lf 122889) (lf 711652312329994264) (lf 122889) (lf 122889)) (node (lf 66524279136297) (lf 7527091332868290822190) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 8707709954294892953608) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 1548443) (lf 918817894920978456) (lf 1548443) (lf 1548443)) (node (lf 13893181639) (lf 116561923440716) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 6936723459416915230756) (lf 6912794663) (lf 6912794663)) (lf 3473761)) (node (node (lf 57728185999369) (lf 7527109338470707314718) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480325) (lf 8855365006862502707272) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332567834702) (lf 7674692304856976687146) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 918841536971112478))) (node (node (node (lf 13356032135) (lf 1080973874818842696) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 7600878308063751618604) (lf 11745452199) (lf 11745452199)) (node (lf 2023635) (lf 950362887279837232) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 9371720692151699734552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 918829989817319470) (lf 12550758555) (lf 12550758555)) (node (lf 1013431976714764496) (lf 6494001589552452780046) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457327)) (node (node (lf 1351843) (lf 1080947481506611224) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 139652204838996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 8707655926492527198244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3285391)) (node (node (lf 101716705222793) (lf 8265069173412979130398) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125297806) (lf 112158508515404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 8781478938181588418608) (lf 62129856946225) (lf 62129856946225)) (lf 107213659013160))) (node (node (node (lf 900812294652502148) (lf 113262784905294) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695688745) (lf 9371846803936382615596) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120901705) (lf 140753327775852) (lf 8120901705) (lf 8120901705)) (lf 1720444884563640414)) (node (node (lf 10268893319) (lf 116558433779736) (lf 10268893319) (lf 10268893319)) (node (lf 2089119) (lf 9372026949020989390894) (lf 2089119) (lf 2089119)) (node (lf 1990891) (lf 8781478919489890746382) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 6862963501421172195358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 9371846809433940754486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 1153051257985663012) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 8633913991695816810658) (lf 1144001175227400222) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192781) (lf 1144030862041350228) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153052358302613552) (lf 141303419363561) (lf 141303419363561)) (lf 107213927448620))))) (node (node (node (node (node (lf 90119) (lf 954858789453594670) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 7600842277067709333544) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 123153624793184) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347177) (lf 8707709980683172020280) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269899) (lf 1144030866671910996) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126824) (lf 918828890037256236) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14564368537) (lf 6936615357632695353352) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 12282159239) (lf 139648178307096) (lf 12282159239) (lf 12282159239)) (node (lf 1515697) (lf 109963377180726) (lf 1515697) (lf 1515697)) (node (lf 8929278100447367282850) (lf 1153024868229808142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437)) (node (node (lf 100616656707719) (lf 8264916051025648255006) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231115) (lf 927841587118587958) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 8707628905994274553894) (lf 16846282987) (lf 16846282987)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 7822320299542938452008) (lf 130304007577765) (lf 130304007577765)) (node (lf 696403) (lf 1004403882979688484) (lf 696403) (lf 696403)) (node (lf 68727597867093) (lf 1153035866433257532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 6420178589958019465240) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 102266258800686) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 6936768480020026228744) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 972878684850667656) (lf 837753101896597528) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111747322053) (lf 12483264570) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1153018271562596372) (lf 15906676933) (lf 15906676933)) (lf 3424599)) (node (node (lf 57728185999399) (lf 131951999451166) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802504260) (lf 8855392020763685584954) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1080994218402152652) (lf 6936768498711723900970) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 1080971123154092056))) (node (node (node (lf 1105927) (lf 100066497855542) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013457934) (lf 112161729380396) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 729159) (lf 950360687853895722) (lf 729159) (lf 729159)) (node (lf 66528440393833) (lf 1153051262549065832) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5436219407) (lf 7822176175558769311768) (lf 5436219407) (lf 5436219407)) (node (lf 12416639129) (lf 9371765740242601426990) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 8707908112678497615880) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 1302559) (lf 927825094444171288) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 6936741473815424745508) (lf 16040911015) (lf 16040911015)) (lf 3178857)) (node (node (lf 97318121824393) (lf 7527172388865490616350) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465414) (lf 1080973870054113352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735759) (lf 1153024870108856362) (lf 140203907735759) (lf 140203907735759)) (lf 107212987891742))) (node (node (node (lf 4899282953) (lf 954875282128011340) (lf 4899282953) (lf 4899282953)) (node (lf 131403384971407) (lf 7379535393577343860780) (lf 131403384971407) (lf 131403384971407)) (node (lf 1630359) (lf 140751649767472) (lf 1630359) (lf 1630359)) (lf 16846250171)) (node (node (lf 10268876947) (lf 7600842268271616311320) (lf 10268876947) (lf 10268876947)) (node (lf 1548475) (lf 9371873826633658515502) (lf 1548475) (lf 1548475)) (node (lf 876647) (lf 6936741461720796839950) (lf 876647) (lf 876647)) (lf 3277113)) (node (node (lf 10773348923201055662114) (lf 1143997876692549656) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128106595147913) (lf 16107110512) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 8560118002699601379364) (lf 128108474212521) (lf 128108474212521)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 954849990474891294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 1080977168320561230) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 8707709976285125509168) (lf 62129722695729) (lf 62129722695729)) (lf 900814494413422636)))) (node (node (node (node (lf 1204357) (lf 1080971124630487086) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 109962437656616) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 1144046255204139120) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 8707800052675719594040) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476885643) (lf 123158389555296) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 927836089560449068) (lf 16174686383) (lf 16174686383)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (lf 17248952545)) (node (node (lf 3825410069) (lf 7822239225953552613400) (lf 3825410069) (lf 3825410069)) (node (lf 17248526521) (lf 123157516910646) (lf 17248526521) (lf 17248526521)) (node (lf 7047258181) (lf 9003056021156922195982) (lf 7047258181) (lf 7047258181)) (lf 3359055)) (node (node (lf 8486285992611741450374) (lf 9371720695450234617886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 954863184882860086) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8707655927592038826022) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 7600977385056530694184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 1044957720103157796) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 9003074060844199149628) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 113810124955783) (lf 7379409281792660979736) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 116559910174766) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1153018270757289992) (lf 6510321749) (lf 6510321749)) (lf 3490073)) (node (node (lf 1269907) (lf 7822320290746845429784) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 116561655005256) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1153029266679037972) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 57727649128485) (lf 7527091324072197799966) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480331) (lf 102262903865402) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 8781442906086034505770) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1144021517937393688))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038938879508502) (lf 950373881993625642) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466033208) (lf 1153055660998295662) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 663601) (lf 94568200896536) (lf 663601) (lf 663601)) (node (lf 1531963) (lf 7822320302841473335342) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1153055654153191432) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 253977) (lf 954846691940007960) (lf 253977) (lf 253977)) (node (lf 57729796874309) (lf 13825409102) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8781415881189735350308) (lf 1908841) (lf 1908841)) (lf 3342697)) (node (node (lf 128104447402121) (lf 900806795214782494) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 8855365009061525962828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 1153049059365027882) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 11275624488))) (node (node (node (lf 92919001325701) (lf 1080976073842098252) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040452239) (lf 837764097012875308) (lf 16040452239) (lf 16040452239)) (node (lf 6510288981) (lf 1062965523153518652) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675347548)) (node (node (lf 14295408773) (lf 783709906368053272) (lf 14295408773) (lf 14295408773)) (node (lf 1532063) (lf 9371900848231422787630) (lf 1532063) (lf 1532063)) (node (lf 1990885) (lf 6936768483318561112078) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 774711505958748292) (lf 8264898036627138740254) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595131529) (lf 17046683768) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8560136017098110894116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375481)) (node (node (lf 1400875) (lf 1008893186003435550) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 1144027563506499662) (lf 5436465225) (lf 5436465225)) (node (lf 13577312605488510795824) (lf 1153035865627951152) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927836092177694764)))) (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 131952670539816) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085556937) (lf 950352989393338382) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107210014896) (lf 1153049060304551992) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1417349) (lf 131954482577520) (lf 1417349) (lf 1417349)) (node (lf 16174686377) (lf 8855446056262632734764) (lf 16174686377) (lf 16174686377)) (node (lf 614427) (lf 8707601867903835865096) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 84122774184073) (lf 9371765728147973521432) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 139650191573046) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1153055654555844622) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 26940786663461) (lf 783713204902936606) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8560118003799113007142) (lf 68726792233005) (lf 68726792233005)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 1335420) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060971) (lf 8265069178910537269288) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762089264516544363790356) (lf 140752454975524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 9003056050843736145988) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837190347636870) (lf 8264852997332330070040) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076626847213796245654) (lf 11677958190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 9002839845076273135624) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 10671579275) (lf 9371846792941266337816) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 13422788680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 6272640672762163413028) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 31339370061833) (lf 819742001921966110) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832771277) (lf 8855355999663247949896) (lf 14832771277) (lf 14832771277)) (node (lf 69826572574767) (lf 8707691958588081111082) (lf 69826572574767) (lf 69826572574767)) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 927851487487967304) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 6863008545114027376684) (lf 131403519221927) (lf 131403519221927)) (node (lf 2023641) (lf 1098994318964588586) (lf 2023641) (lf 2023641)) (lf 8523849851)) (node (node (lf 10134659219) (lf 7600833261072361553944) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446215706) (lf 7822338317239982850094) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 9002749776382260445198) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 303139) (lf 1008889887468552216) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 131955623329876) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 6936768495413189017636) (lf 66527500509225) (lf 66527500509225)) (lf 3309933)) (node (node (lf 101716168319113) (lf 918821193455861790) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 9371954907919625748556) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 6936804530807277813808) (lf 1974385) (lf 1974385)) (lf 1008913530189774888))) (node (node (node (lf 900803497552822404) (lf 1144026468625399884) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719405) (lf 8855337969871575646252) (lf 3288719405) (lf 3288719405)) (node (lf 6510288969) (lf 140750105600060) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902529118)) (node (node (lf 3691241495) (lf 109961363914776) (lf 3691241495) (lf 3691241495)) (node (lf 2089143) (lf 9371954891426951331886) (lf 2089143) (lf 2089143)) (node (lf 1990887) (lf 9002803819577788989454) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 6420241643651337650206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 837769594571014198) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8707908128071660404772) (lf 7449976939) (lf 7449976939)) (lf 3473785)) (node (node (lf 102816082665643) (lf 1080950780309930014) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750395977) (lf 1080980467123880020) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 8781713125362212110384) (lf 141303419363565) (lf 141303419363565)) (lf 1080971124496269356)))) (node (node (node (node (lf 1335435) (lf 13691543628) (lf 1335435) (lf 1335435)) (node (lf 11879686315) (lf 8264961092519480180776) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360118984) (lf 950352990869733412) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577896691) (lf 9003083065844430651448) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 139651063988344) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 94566322470956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056413) (lf 8707610875103090622472) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 7822257240352062128152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 116560715481146) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 6494019607249497178132) (lf 16443580645) (lf 16443580645)) (lf 3490133)) (node (node (lf 31339370061863) (lf 112160789856286) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249052440094493458500) (lf 1144014369366933558) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016824881924623227781164) (lf 8707908129171172032550) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 878304192119652376))) (node (node (node (lf 1613957) (lf 900827140072210486) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 1144006672785539112) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406084) (lf 1062965521677123622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 1153051260938453072) (lf 17114783987) (lf 17114783987))) (node (node (lf 3288457225) (lf 9371657641756916432920) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136281) (lf 7600878309163263246382) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843421) (lf 1153024867827154952) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 1548437) (lf 918817895189413912) (lf 1548437) (lf 1548437)) (node (lf 15503794375) (lf 123158993305676) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8560036937906308562980) (lf 16040927463) (lf 16040927463)) (lf 3490145)) (node (node (lf 97318121824421) (lf 7822257243650597011486) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906611405) (lf 9371900862525073948744) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567834670) (lf 8560136020396645777450) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 954870333990141982))) (node (node (node (lf 7305658333200028598407) (lf 109964249989192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 8264961094718503436332) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728663) (lf 1004406082808283184) (lf 1728663) (lf 1728663)) (lf 17114816755)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 16845856939) (lf 9371864819434403758126) (lf 16845856939) (lf 16845856939)) (node (lf 1153045214564942040) (lf 6936723447322287325198) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178801)) (node (node (lf 1368227) (lf 1080947481775046680) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 131956428636256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 8781442902787499622436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342703)) (node (node (lf 128105521225897) (lf 927828392710619166) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092016033906830) (lf 1144026463994839116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 9002839867066505691184) (lf 62129856913489) (lf 62129856913489)) (lf 11544059948))) (node (node (node (lf 2885804043) (lf 1008922877850550356) (lf 2885804043) (lf 2885804043)) (node (lf 7583703087) (lf 7600977387255553949740) (lf 7583703087) (lf 7583703087)) (node (lf 5973286937) (lf 140753327874156) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 12282175639) (lf 123155503644696) (lf 12282175639) (lf 12282175639)) (node (lf 1144016572148727966) (lf 95665834098734) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1925315) (lf 1153022669206519822) (lf 1925315) (lf 1925315)) (lf 3375433)) (node (node (lf 88859811120685952419553314) (lf 7379472335485979164702) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1153052357497307172) (lf 16040960235) (lf 16040960235)) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 1144001175227432990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223437) (lf 1144030862041382996) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 1153055656837546032) (lf 132507192074449) (lf 132507192074449)) (lf 1144008874291871788))))) (node (node (node (node (node (lf 155655) (lf 954870335063883822) (lf 155655) (lf 155655)) (node (lf 33538393350187) (lf 9371729708147047514152) (lf 33538393350187) (lf 33538393350187)) (node (lf 7584096337) (lf 1144037459111116896) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 9002857885863061717048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400971) (lf 1080987068958376032) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 918828890305691692) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 9002650693891923230728) (lf 15101272265) (lf 15101272265)) (lf 141304358904033)) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 2105529) (lf 112162400469046) (lf 2105529) (lf 2105529)) (node (lf 1876069) (lf 9002947934765865107470) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 127005338427527) (lf 8855211861385427648542) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167996939) (lf 9371873831031705026614) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 6789194543922755797030) (lf 16040943787) (lf 16040943787)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 15906250925) (lf 900812292504485928) (lf 15906250925) (lf 15906250925)) (node (lf 1745107) (lf 950362886474530852) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 8707908141265799938108) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 113810124955787) (lf 86871619387416) (lf 113810124955787) (lf 113810124955787)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056395) (lf 7231916385199915925512) (lf 2056395) (lf 2056395)) (lf 3293461)) (node (node (lf 972878684850651272) (lf 9371783742546483036184) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125907840344261) (lf 139650460008506) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8707691946493453205524) (lf 15906676901) (lf 15906676901)) (lf 3473751)) (node (node (lf 57727112241161) (lf 10604183582) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 8855446063959214129210) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152620) (lf 7674638261661448142890) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107212585238552))) (node (node (node (lf 2617319431) (lf 107214598504502) (lf 2617319431) (lf 2617319431)) (node (lf 11142328842871013425166) (lf 113261241024556) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 974937) (lf 950362886877184042) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 9003083092232709718120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 401417) (lf 8264898033328603856920) (lf 401417) (lf 401417)) (node (lf 101717107875993) (lf 837765196524503086) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 1153049057083326472) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 9371873814539030609944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 116562057658446) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 7674611236765148987428) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 128104984289447) (lf 8265042151815214858270) (lf 128104984289447) (lf 128104984289447)) (node (lf 100948774286038799349235726) (lf 109959485259848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 1153029268155433002) (lf 132507191861423) (lf 132507191861423)) (lf 89620801880094))) (node (node (node (lf 79791760605869319544422404) (lf 954875284275494988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745419407) (lf 7527109346167288709164) (lf 11745419407) (lf 11745419407)) (node (lf 2023575) (lf 140752455073840) (lf 2023575) (lf 2023575)) (lf 1144052310303654074)) (node (node (lf 14295408787) (lf 7822203197156533583896) (lf 14295408787) (lf 14295408787)) (node (lf 1548461) (lf 8855392014166615818286) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 8707628892800135020558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 92369580261406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 16107143280) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8707691955289546227748) (lf 132506789159081) (lf 132506789159081)) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 954849990743326750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465229) (lf 1080977168588996686) (lf 5436465229) (lf 5436465229)) (node (lf 62129722499121) (lf 8781496952580097933360) (lf 62129722499121) (lf 62129722499121)) (lf 900827139401121836)))) (node (node (node (node (lf 1335429) (lf 1144009973803499566) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 112161460944936) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573321) (lf 1144046255204171888) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 9002947957855609290808) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624500363) (lf 1144037461594194016) (lf 13624500363) (lf 13624500363)) (node (lf 11879686313) (lf 9371873825534146887724) (lf 11879686313) (lf 11879686313)) (node (lf 1007709) (lf 6789140484234552836104) (lf 1007709) (lf 1007709)) (lf 141304291786976)) (node (node (lf 31337759285257) (lf 8264961083723387158552) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248493745) (lf 131953610063926) (lf 17248493745) (lf 17248493745)) (node (lf 7047258149) (lf 8781713106670514438158) (lf 7047258149) (lf 7047258149)) (lf 3440975)) (node (node (lf 8486322021408760414342) (lf 95668115193886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 9371900852629469298742) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 8781442903887011250214) (lf 68727060930637) (lf 68727060930637)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8265060171711282511912) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1062965521542905892) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 1153051259596275772) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 113811198828687) (lf 7526983234382605828120) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639143) (lf 123156980039726) (lf 12416639143) (lf 12416639143)) (node (lf 6510321741) (lf 7231952413996934955016) (lf 6510321741) (lf 6510321741)) (lf 3522841)) (node (node (lf 1269899) (lf 8265042148516679974936) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 123158724870216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 9003074038853966594068) (lf 7449944167) (lf 7449944167)) (lf 3440987)) (node (node (lf 31338833158153) (lf 7822239229252087496734) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301381) (lf 1144016568390189114) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 9002803834970951778346) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 774708756708950046))) (node (node (node (lf 9597689991) (lf 1080971125435793466) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221931) (lf 11543707692) (lf 131403519221931) (lf 131403519221931)) (node (lf 1777875) (lf 1044951123436044330) (lf 1777875) (lf 1777875)) (lf 13872496543862660726840)) (node (node (lf 1225023082331226120) (lf 6715389545532692463640) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 33539064487979) (lf 8855337970971087274030) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 6125057700878335901710) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 6509813785) (lf 954846692208443416) (lf 6509813785) (lf 6509813785)) (node (lf 44535120437257) (lf 13825441870) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 9002776810074652622884) (lf 66528037642313) (lf 66528037642313)) (lf 3178861)) (node (node (lf 101716705222821) (lf 9371846796239801221150) (lf 101716705222821) (lf 101716705222821)) (node (lf 131405666967755) (lf 8855446073854818779212) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762365821102) (lf 9003074050948594499626) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 900827139132686376))) (node (node (node (lf 110511187370117) (lf 112161125761100) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 7527172396562072010796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385289) (lf 1062972120223285308) (lf 5973385289) (lf 5973385289)) (lf 14020088513050675216444)) (node (node (lf 954846693886673028) (lf 9371729699350954491928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2089147) (lf 8855446057362144362542) (lf 2089147) (lf 2089147)) (node (lf 1876163) (lf 8560081961807954444302) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 1026915284316102818) (lf 8855193846986918133790) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107668971721) (lf 17046683772) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 8707709969688055742500) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408249)) (node (node (lf 32438747504683) (lf 1008893186271871006) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 1008922872817385556) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 8707908134668730171440) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 927848737165393964)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 11275272232) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353741) (lf 1062965520066510862) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107209818288) (lf 8781713129760258621496) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1679493) (lf 1144046259834699888) (lf 1679493) (lf 1679493)) (node (lf 1080961229026328744) (lf 1008900882584829996) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 104576584825608356753915930) (lf 1153011673687425032) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 101715094462601) (lf 7379535382582227583000) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 109963645616186) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 6272631656766815633428) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 31338833174565) (lf 100066161770526) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 1080963974449463350) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 8707691956389057855526) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 1597564) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 8855364989270316662824) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 950352991003951142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 9003074065242245660740) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354310794) (lf 8855148807692109463576) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1153022668803866632) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 12550660251) (lf 8265060162915189489688) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 6494001601647080685604) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 57728186064937) (lf 9371765731446508404766) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906513101) (lf 918844283200045128) (lf 15906513101) (lf 15906513101)) (node (lf 62129856700463) (lf 9002839863767970807850) (lf 62129856700463) (lf 62129856700463)) (lf 878301993499017246))) (node (node (node (lf 11208351879) (lf 954873085252239432) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 7379517379178834346028) (lf 11879702671) (lf 11879702671)) (node (lf 1777815) (lf 140751649718314) (lf 1777815) (lf 1777815)) (lf 8389615675)) (node (node (lf 10403094675) (lf 8855211858086892765208) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 8265060175009817395246) (lf 12550824107) (lf 12550824107)) (node (lf 12986944728738600517712) (lf 1153011674090078222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326251)) (node (node (lf 319523) (lf 1008889887736987672) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 14228062292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 7674638258362913259556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342701)) (node (node (lf 128105521160357) (lf 918821193724297246) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 1080976068808933452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 8560118009296671146032) (lf 62129856946281) (lf 62129856946281)) (lf 1080956280485314600))) (node (node (node (lf 900812293645844612) (lf 1080977173353726030) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695688749) (lf 900814491527741484) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967257) (lf 140752455172156) (lf 8120967257) (lf 8120967257)) (lf 1720444884832141406)) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 1433759) (lf 1080959576134516782) (lf 1433759) (lf 1433759)) (node (lf 1892547) (lf 8781451897892126474254) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 7822320307239519846454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1153049058962374692) (lf 7315742763) (lf 7315742763)) (lf 3506553)) (node (node (lf 102816082649227) (lf 9372026940224896368670) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418185) (lf 9372026969911710318676) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107217) (lf 9003074054247129382960) (lf 132507192107217) (lf 132507192107217)) (lf 107213927415852)))) (node (node (node (node (lf 1597579) (lf 13691805772) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 819747499211669544) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898670284) (lf 1004396186398179364) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16846332147) (lf 1153055657374416952) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154370575) (lf 139651063988348) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 1144008871808794668) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 6494019600652427411464) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 972861642219094152) (lf 8264979098121896673304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 123157785346106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8707628896098669903892) (lf 15638241477) (lf 15638241477)) (lf 3539285)) (node (node (lf 26940786663433) (lf 113260301500446) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386436) (lf 1144014369366966326) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057873101) (lf 1153055656166457382) (lf 132507057873101) (lf 132507057873101)) (lf 900827138058944536))) (node (node (node (lf 11074183301) (lf 918841538581725238) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 95669054717996) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117540287063797563540) (lf 950356289807319082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 1153055658985029712) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435940873) (lf 6420223625954293252120) (lf 5435940873) (lf 5435940873)) (node (lf 66524279021593) (lf 7822239238048180518958) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832804045) (lf 8560172030501967134728) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 1810581) (lf 9371864807339775852568) (lf 1810581) (lf 1810581)) (node (lf 13490512007) (lf 131955086458956) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 101716168335525) (lf 8264979101420431556638) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 8855446071655795523656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 8707709972986590625834) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008895937332641822))) (node (node (node (lf 1122313) (lf 109964250021960) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 8855256905078282829868) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827015) (lf 1044951123838697520) (lf 1827015) (lf 1827015)) (lf 17114816747)) (node (node (lf 1243006692703223812) (lf 6715398552731947221016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224218816401005428890) (lf 7822347324439237607470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214564942032) (lf 8781397854696597929998) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 1400995) (lf 9372026936926361485336) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 15033368672) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 9002803831672416895012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375473)) (node (node (lf 128104984289417) (lf 927828392979054622) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 1144026463994871884) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 1153022671488221232) (lf 62129856913457) (lf 62129856913457)) (lf 13087637548))) (node (node (node (lf 2885902347) (lf 1080980471888609364) (lf 2885902347) (lf 2885902347)) (node (lf 3288703017) (lf 7822338316140471222316) (lf 3288703017) (lf 3288703017)) (node (lf 8120901657) (lf 140753863868499) (lf 8120901657) (lf 8120901657)) (lf 17249067259)) (node (node (lf 10671546515) (lf 131951596797976) (lf 10671546515) (lf 10671546515)) (node (lf 1548473) (lf 1144009971320422446) (lf 1548473) (lf 1548473)) (node (lf 1925283) (lf 8707709957593427836942) (lf 1925283) (lf 1925283)) (lf 3408201)) (node (node (lf 88859811084653856798556166) (lf 7527046288075924013086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 918834387595395126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 6494019617145101828134) (lf 16846266603) (lf 16846266603)) (lf 3391869)) (node (node (lf 8633913990596238000266) (lf 94569274638376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965261) (lf 1080987063925211232) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 8707691962986127622194) (lf 132507192074417) (lf 132507192074417)) (lf 1144021519279570988))))) (node (node (node (node (node (lf 1106053) (lf 1008913530592428078) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858317001) (lf 1144037459111149664) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 1153024871048380472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1663115) (lf 123156242038880) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 9371864818334892130348) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272217) (lf 8707529810309797806088) (lf 15101272217) (lf 15101272217)) (lf 17249067249)) (node (node (lf 31337759301653) (lf 7527091320773662916632) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105521) (lf 113261912113206) (lf 2105521) (lf 2105521)) (node (lf 7315726437) (lf 8707908115977032499214) (lf 7315726437) (lf 7315726437)) (lf 3457357)) (node (node (lf 6715398561535624495238) (lf 774706005379743774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893214411) (lf 8265096208204882935862) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 6936768496512700645414) (lf 16846250155) (lf 16846250155)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 900812292772921384) (lf 12684992677) (lf 12684992677)) (node (lf 1728707) (lf 1004406082002976804) (lf 1728707) (lf 1728707)) (node (lf 16443654372) (lf 1153049060572987452) (lf 16443654372) (lf 16443654372))) (node (node (lf 113811198697611) (lf 6715326495137909162008) (lf 113811198697611) (lf 113811198697611)) (node (lf 11437512781245968695318) (lf 112161863598126) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347)) (lf 3375385)) (node (node (lf 3959676955) (lf 7527172385566955733016) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 112163608428616) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 8707709960891962720276) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 31339370061861) (lf 10604216350) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027432139) (lf 1008908579166224442) (lf 14027432139) (lf 14027432139)) (node (lf 8855504637150434525356) (lf 8560081977201117233194) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107212585271320))) (node (node (node (lf 2617368583) (lf 1144021519950659638) (lf 2617368583) (lf 2617368583)) (node (lf 97318524510375) (lf 116559775957036) (lf 97318524510375) (lf 97318524510375)) (node (lf 974919) (lf 1004406082405629994) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 1153055660595642472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 663561) (lf 756688308335345688) (lf 663561) (lf 663561)) (node (lf 12416524441) (lf 9371783754641110941742) (lf 12416524441) (lf 12416524441)) (node (lf 1040479) (lf 9003074032256896827400) (lf 1040479) (lf 1040479)) (lf 3211559)) (node (node (lf 10671579279) (lf 8265096191712208519192) (lf 10671579279) (lf 10671579279)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8560054952304818077732) (lf 15503777959) (lf 15503777959)) (lf 3228009)) (node (node (lf 101716168335497) (lf 8855337962174994251806) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 1144024264971583560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762366017742) (lf 1153035865225297962) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212987924510))) (node (node (node (lf 92919001325703) (lf 1008918477656555596) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452263) (lf 7600896322462261133356) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002143725928598) (lf 1044951124375568440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727732084845)) (node (node (lf 10268876933) (lf 8855220865286147522584) (lf 10268876933) (lf 10268876933)) (node (lf 1532087) (lf 954858786567913518) (lf 1532087) (lf 1532087)) (node (lf 1892581) (lf 6567833601843698991118) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 10773348921001831055364) (lf 6715371534432717832222) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 139654083887216) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 1153022670682914852) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506545)) (node (node (lf 8560118009301034123400) (lf 9371900839435329765406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412361) (lf 113258020143182) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 9002857881465015205936) (lf 62129454063665) (lf 62129454063665)) (lf 918828892922937388)))) (node (node (node (node (lf 1597573) (lf 1144021519413788718) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 116559507521576) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595529) (lf 139646433460344) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 8707908139066776682552) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1417355) (lf 1144037463741677664) (lf 1417355) (lf 1417355)) (node (lf 132503030833321) (lf 8855392013067104190508) (lf 132503030833321) (lf 132503030833321)) (node (lf 761883) (lf 6936714436824497684488) (lf 761883) (lf 761883)) (lf 3252619)) (node (node (lf 3825410057) (lf 819738703118647320) (lf 3825410057) (lf 3825410057)) (node (lf 140750106329264) (lf 12214796342) (lf 140750106329264) (lf 140750106329264)) (node (lf 7315693637) (lf 9003074035555431710734) (lf 7315693637) (lf 7315693637)) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 8855446061760190873654) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 1153018272770555942) (lf 68727060930605) (lf 68727060930605)) (lf 3441023))) (node (node (node (lf 1122437) (lf 1335416) (lf 1122437) (lf 1122437)) (node (lf 26941189349415) (lf 8855355982071061905448) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 1062972118612672548) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443539668) (lf 1153052359107919932) (lf 16443539668) (lf 16443539668))) (node (node (lf 783713206178758790) (lf 7600770210677578252312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 131953073193006) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (lf 3359007)) (node (node (lf 1532059) (lf 900803496411463704) (lf 1532059) (lf 1532059)) (node (lf 8412634141899923931268) (lf 131954818023496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 1153051256911921172) (lf 7986815079) (lf 7986815079)) (lf 3490139)) (node (node (lf 57728185999397) (lf 8264961087021922041886) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 7600977402648716738632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1153018273038991402) (lf 1957999) (lf 1957999)) (lf 878296495940796446))) (node (node (node (lf 10134560903) (lf 107214866939962) (lf 10134560903) (lf 10134560903)) (node (lf 11879702695) (lf 11543740460) (lf 11879702695) (lf 11879702695)) (node (lf 1827033) (lf 1062965521945559082) (lf 1827033) (lf 1827033)) (lf 13872496542763149099064)) (node (node (lf 1543675923) (lf 6862963498122637312024) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487963) (lf 900815591307804718) (lf 33539064487963) (lf 33539064487963)) (node (lf 2089183) (lf 6493992582353198022670) (lf 2089183) (lf 2089183)) (lf 3162411)) (node (node (lf 794655) (lf 9371900836136794882072) (lf 794655) (lf 794655)) (node (lf 57730333745221) (lf 139651802185806) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 1153014974101405732) (lf 66528037642281) (lf 66528037642281)) (lf 3195245)) (node (node (lf 97318121808009) (lf 8265060166213724373022) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300559) (lf 1008918474770874444) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 1153051258388316202) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 918841537642201128))) (node (node (node (lf 110512261243017) (lf 112163273244748) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 7600959372857044434988) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 140750105501756) (lf 8120901717) (lf 8120901717)) (lf 14020088513050138345532)) (node (node (lf 2080579607) (lf 100065759117336) (lf 2080579607) (lf 2080579607)) (node (lf 1499311) (lf 1008901982096457774) (lf 1499311) (lf 1499311)) (node (lf 1876131) (lf 8707655914397899292686) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 756691606870229022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013001) (lf 8264979114614571089974) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110232232) (lf 1153024869706203172) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424633)) (node (node (lf 90068884532267570048622626) (lf 9371954882630858309662) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6510223439) (lf 9371954912317672259668) (lf 6510223439) (lf 6510223439)) (node (lf 13577312604388730732592) (lf 9003056039848619868208) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057410596) (lf 11275305000) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 132506252353737) (lf 950352989795991572) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464106941382832) (lf 9003074058645175894072) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1679533) (lf 10939760760) (lf 1679533) (lf 1679533)) (node (lf 1089971177395601554) (lf 1080958476622889004) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810643) (lf 6494001586253917896712) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 101715094446217) (lf 7527109335172172431384) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 112162668904506) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 22542605918217) (lf 102265185058846) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 9372026953419035902006) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1153022670817132582) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878288798956634136))) (node (node (node (lf 1220741) (lf 17046986878) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 8265096200508301541416) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206549) (lf 1004403883113906214) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896951) (lf 1153055658179723332) (lf 7986896951) (lf 7986896951))) (node (node (lf 927837191354310790) (lf 711652312061558808) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 31339772715033) (lf 6863008546213539004462) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 8560136001704948105224) (lf 15101305045) (lf 15101305045)) (lf 3522847)) (node (node (lf 1269909) (lf 8855355973274968883224) (lf 1269909) (lf 1269909)) (node (lf 5302198343) (lf 113263388508236) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631)) (lf 3440993)) (node (node (lf 57727649128457) (lf 7379535385880762466334) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738501) (lf 918844283468480584) (lf 14832738501) (lf 14832738501)) (node (lf 69826438094895) (lf 1153022671085568042) (lf 69826438094895) (lf 69826438094895)) (lf 900827138461597726))) (node (node (node (lf 11208417415) (lf 1008916280780783688) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 7527091331768779194412) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728711) (lf 140752455024682) (lf 1728711) (lf 1728711)) (lf 8523833459)) (node (node (lf 12013707411) (lf 774702706844860440) (lf 12013707411) (lf 12013707411)) (node (lf 16845856947) (lf 918829989548884014) (lf 16845856947) (lf 16845856947)) (node (lf 9445746397716005191888) (lf 6272640660667535507470) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391789)) (node (node (lf 352291) (lf 9371954879332323426328) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 14228095060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 8560081973902582349860) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162479)) (node (node (lf 128104447385737) (lf 9371864810638310735902) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 1080976069077368908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 8707691961886615994416) (lf 62129856946257) (lf 62129856946257)) (lf 1080971124227833896))) (node (node (node (lf 900812294652502150) (lf 113262784872526) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719401) (lf 900814491796176940) (lf 3288719401) (lf 3288719401)) (node (lf 6510288921) (lf 1099008059235991635) (lf 6510288921) (lf 6510288921)) (lf 1720444884832075870)) (node (node (lf 10671562903) (lf 113259898847256) (lf 10671562903) (lf 10671562903)) (node (lf 2089135) (lf 1080959576402952238) (lf 2089135) (lf 2089135)) (node (lf 1892515) (lf 8707691943194918322190) (lf 1892515) (lf 1892515)) (lf 3293509)) (node (node (lf 30239724216359) (lf 6715389548831227346974) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 900819989354315830) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 9003074047650059616292) (lf 7449960491) (lf 7449960491)) (lf 3187075)) (node (node (lf 6862972516324592599178) (lf 86869741076510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448841) (lf 116556555026516) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 1153051258790969392) (lf 132507192107185) (lf 132507192107185)) (lf 94568939749420)))) (node (node (node (node (lf 1597587) (lf 13825761358) (lf 1597587) (lf 1597587)) (node (lf 15906218155) (lf 8264979106917989695528) (lf 15906218155) (lf 15906218155)) (node (lf 1080987069898670280) (lf 950356289404665892) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 1153029269363392572) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301854223) (lf 6198817661073102192664) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 1144008871808827436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826971) (lf 6936741458422261956616) (lf 1826971) (lf 1826971)) (lf 3457297)) (node (node (lf 972878684850667668) (lf 8855274908481676066840) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 131953878499386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1153014973027663892) (lf 15638241445) (lf 15638241445)) (lf 3359063)) (node (node (lf 57727649128487) (lf 116558836432926) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504266) (lf 8265060181606887161914) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823949) (lf 6567833617236861780010) (lf 132507057823949) (lf 132507057823949)) (lf 954870333587488792))) (node (node (node (lf 13221666949) (lf 1008913531129298998) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 7600842279266732589100) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406036) (lf 1004399485335765034) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 8781713156148537688168) (lf 16577781943) (lf 16577781943))) (node (node (lf 401423) (lf 92369177608216) (lf 401423) (lf 401423)) (node (lf 1405154423445192728) (lf 819750797746552878) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810645) (lf 9002893888271801679880) (lf 1810645) (lf 1810645)) (lf 3260709)) (node (node (lf 1810621) (lf 7822347312344609701912) (lf 1810621) (lf 1810621)) (node (lf 15503843527) (lf 13691191372) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 6494019616045590200356) (lf 15638257863) (lf 15638257863)) (lf 3539297)) (node (node (lf 92919941079177) (lf 837756400163045406) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1008916275747618888) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 8781496949281563050026) (lf 132507192090831) (lf 132507192090831)) (lf 1008913529518686238))) (node (node (node (lf 2751668233) (lf 1144024269602144328) (lf 2751668233) (lf 2751668233)) (node (lf 11745452175) (lf 819749698234925100) (lf 11745452175) (lf 11745452175)) (node (lf 1826967) (lf 1062965522348212272) (lf 1826967) (lf 1826967)) (lf 17114816699)) (node (node (lf 1243039678052057092) (lf 6862972505321892069400) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548349) (lf 927837188803641390) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1153012773601722382) (lf 843877) (lf 843877)) (lf 3408183)) (node (node (lf 1466531) (lf 83571206193176) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 15033401440) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 1153018272636338212) (lf 128108608430249) (lf 128108608430249)) (lf 3408241)) (node (node (lf 128105521160329) (lf 8265096195010743402526) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523156041) (lf 8855392031758801862734) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 7674692308155511570480) (lf 62129856716849) (lf 62129856716849)) (lf 819749701120606252))) (node (node (node (lf 5033517067) (lf 116561319755860) (lf 5033517067) (lf 5033517067)) (node (lf 7583703085) (lf 8265060173910305767468) (lf 7583703085) (lf 7583703085)) (node (lf 15101272277) (lf 140753864646772) (lf 15101272277) (lf 15101272277)) (lf 17249067247)) (node (node (lf 12282159251) (lf 10201530392) (lf 12282159251) (lf 12282159251)) (node (lf 1548465) (lf 1144009971320455214) (lf 1548465) (lf 1548465)) (node (lf 1990851) (lf 8781496933888400261134) (lf 1990851) (lf 1990851)) (lf 3424585)) (node (node (lf 88859811120682653817520134) (lf 7600833264370896437278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 918834387863830582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 6789167522324991524902) (lf 15906726091) (lf 15906726091)) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 6715398561528040243240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 1080987064193646688) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 9002839868166017318962) (lf 141303419363537) (lf 141303419363537)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p25388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c3c246fd866e0e6c1ab86fd0e093d8e0bb8d98882712e420984d89e7711d479d4f61857218d43254f5f870e3d7625c8f5b88120ef279dcf3b0cd93d663b686469eaf1dc437f4f558c9a3c163b587898f16131c3c486749def196478246e79dee1b9a7a9c2b91ea318d43264433884610ca7a7c4cb09b53d3619b83589e9717bc3b787618ee21d826c6c1b91929197619c865c8ee719342d88d8d0ee51c6e39e871a9e93132c24384da8d431bb4350470b8f161c2a7a3c4c70c663d1a786c15d1e193d1e2d985ed0cf23d16784875c8877109421d4547884a151a6c6c5ed0ec71d943b14cd99afa336411f8d8c9e8705dc15446d98eca1b6279dc64b0efb3cec3be4f419e6a192a79fc54d06b13cf61c084a88ce712cc3394f3b8efe1db2339c6530c66108c23786230ce53c7678e86469e7303a407d8483023d3cde211862308691c561e880b48ce710d438a871b0efe1cf43b6878d0f0a191c33985d50cd53cd62ae876c9df718cc77d4e93884a3a4a799c77f0dcd3cc6211831b08613cbe3298f049e5b00bc04c46dd8f161b72789c4bb0252134407b84871cea136c18083051e260502783c4bf1e0d1c7e784876a8c7b1e2c38f844a8c7718ec31e85029d23109474844d78996105c24284d69e57036c0a04f298f221c3e3b2870e9e4f11e42a6864c9e2b131c78a4f2588e60ffc26a4f23885212a2790c5410ad53c7e04380209e3b111c1ac4edd884a3b7235bc6ed0d6d1b863b886e08d531dc4354465d8b860f5232dc65d0cb6140a78dc23f1bc910fe212843e88770c8c21d4f198a32169239dc425087501e639e873a80ef01dc00380789e2f16bc2f64f158b6619da789c123010201347814f1189760502787cef70e293c362c081fa9e171ccc784c78b0f113c1e07481409e0b131c31c86749e07039c07180209e031dfc3be47178e2e19b43b887809dff0d6c77ec7150dfb1dfc37e4efb898e194c77886751df31df477bc77f0f193bd607b811e9cd339a43be46b58e7a1ad2779c73b0e7a1dd2778c6530cd916b626585ac82cb00b40b24eef890212fc21e4547897a0c8c21e45458a8e1514233405982b6151c02c4eed89fa13c4028818a9dd714642b44ee984021692773c4f30c4d3b9627c86269d8f16040428ec69db3150476c4ee3811612a2746c0851d193b8627c85a49db301540c746d18c0e14642a081c50ad11b162bb823f00f607c2270c2510a8207143aa4163808e08ec0a984e102fa137c27181631db23b7a270c1530d8a1b1c3bb87790d721b440b184e11dbf01ec11d81f09dbb12dc21f4ed581123b5276dc08501313b6636786b89daf057c30f82968def1cc437b4ed5849607ea769cead0d713b4627584f90b553b3e1d583bb09513b362908626867b0cf40104ecb862210bc18f4ec982a6058a763c21f03f93b16240846680b301640c64439807e10e23b4c081015d1d1e3b487469d87147c74d4ec18896192c38f878b0ed53afe369868f17713af627c85c89d5f096c02a81fb09e2063a2fcc53b0bf23aba755c58502b202241318eaa9d771da43a84eb984023a6a199c31307720cca356c3110a2610bc19046998d321ab20b8c1590a3e05c275bc64514293ad62928eb382b205c2758c31306653abe33f85c882d7056401c822702d51d5602a818a82db05640b646938d261d52756c7770d893a860ac82011d411b260ac80410a5605c2347c68f0d913aae10e81fa83df15d40f74ea98b463a9e2be857f09511b6e36287770db53a960dd8ea49d2b06ec0ac82471d4e05bc27384e91d293a9e0038009031613c40fd4ea584423a8e0ac8ea1807205aa74fc5291d3505ce0ac81729d3b14a41108e9b82b200e40b94e9986260104295832e8d4b0c4c020852b06611a4634886a49d2f056428f816c8d9f1ddc3674e95831600440fd4e9389023a4625f843e9d1f1da43794e8d849207da745c15902d53a260ac80410a5605ba35ec7690d793a1e2c4808d03f93a162cb8bcb8d9e1ddc3a645ad896e11fc26c45a98b5213a42d64bb982ae011c11d817c8d5f1e2c35740b78a76159a05ac0b5002202da5d7cbcb175e2ecc1f28bb8975f0ff41f88bae9d07057c095812f05312f2e20183f707d62f2a73ece7d1c8d3a0647f8061166139fe022853302f939f672485d51c95271e227844d025a1c0604684a88d57146c3124697811216040ff45718ae225a44e4854f138d1a563b987750d2a1a5c38086ab06b211240884e7b8eca1c024b6c999134a15344d145718ae225bc2a6896c8ae315442a989f08adf15c4273856e9cf3067c0c98c909cef132c204838707ad39d609481488cc3161c0fd437f8cc61984281437986fe11441bc4439862610e429383329ce705642958172915f08b404e88ae8b070e34254858307b539c62448120915f228c05088ae9cdf04ac09680209cdb12240914e6b8e6a15763bf87148ab7157426f855a9cd31dfc39a439b87060e6a733c38f07b539960ac815b03c91c4634b87109cc7133419c8387080e0f5a730c4cb082612e426b4e5f870e0ef22e7c58503fd17362e784f10b9904960fb81fb025e161c2c484a88237049422a811a9cbb15d42ca4e5b8a5a15dc2de4e5984d2063a72bc51b0acd3956230845300de0dea729c47d0576192a043c083010e12a2728c4fd09d200f40b94e4f81ae0a5a726c15302c9) (q (ReplayFast.packedGroup 6 0x18a418182eb002602bc811903d0c46410e4cf9041829623e281fc633202d40f66fd80bf1a2540ee2a68b2a9ecb0c6c2194f0d9eca3bc24a6cf0d129940e649d90378296275281ac14b129d3eb63298faca06701e426a50318c963bcc26a502fa0522402816c6330c6a244a815c6330c6a2e4a814c6231e81409e81388b7029e254a813c151029627aa812c00903f5408e48090218296269a80fd00b11fd40760a589f887370c6c1cd501b88221372786c14b13c91cae10f8f0c859f2da415a88ff16422c3c5b58b550caa03c426386391dee12cc3c787930dc20a9c395814b059e04a44d2472b89760b460a88b5c859f2d542118b2111fe052c4d284d105fa0c1417a803701da006421584a907021cac16882cf1b8616240ff501986163d3a80bc46f202b188c2598f409e0b3c147295013806e03b2808cb5908de188c2598f41201f18d45894415882a1372806c0610221402e0a589a4a013394c38f8ef6a00f03146fd4eef8672103c1be42c580de0b1407d8e6c86530ca40758eeea00b1a4c2cb47898f121cca801c6230c95400600480729fff09ec2d985ec8eb302243ac4ffd810a07ea7fdc5c508160f627b5c0511ed53fe61fd840114d93fde14b8019001602627fac31709513fce2e183d49fe30b7c336465b8cb61a0a7f7c2cd04853fb6319864a9fd7094c2e54fe9857a153c3274fe7898212a27f2c1a91bb93f8e0b48fe18df21b0a7efc4871fb53f76291832e826704cc05281489fb712ec7a74fd98ef619aa7c0c4311f020e8a1cdc4b107363e042184fd78e121e4a7eacf350c8d1ca632a87288e4f1c9c3ba4fd381e63cbc31c8ee78e461e3a3c3c51b1dce395a374c6e90f0d3f4630e86269f9f0ce41ea4fcd81f6048a7e5c06701f204727e4c12707061ca27e3c03b06591d9e19b8e58815312ac23583f306361d9a051c0a301520082376c0550dd93f162608e6f0281397e2058e5e9f870f2405d85ec9e2f026c05d8f1707b53f062958eb09f7f03dc73a4fbd892e05027ddc46502453ee607b81229f6f12441cf4fb581f23dca7d9c31908653ec602881e29f5f0c64310873a87531094254843d00760ea47cb4eff863612c477f84329e833d0421a4fad9e0a192a7d5c03b065d3ea67b2866a9f273e4c3c84fa7815639d27d2c08101313e8e24284d89f4300d40394f9f809a01ca7cdc6530c663e6a7cec6530cf53e6e2d8867a9f33124433d4f97810e0262225c44b1cf60d622dfc38d0b7e0f527cac5730a0e155c2cb87410e893e4e38783c69f23194c7c7c6330cf53e361ad8efd9dfa10c231dc63b0d053e2e0178099002201ca7c4c6591f0f18cc33a4f5185763d4278ec54d1e393e1629085a49f070e2425440ff820603fa735ce6b08613e0638387188ecf10cc2ae873509a91c4638887669e7f0cdc79f4f7f81fa00827bec6331ef7194c33a4f798b1a17aa7bbc527065d18be1c383d48c5318bc27586289e7712ec26c4edf8956188c26a8e6b08693abe2a1818e9d1b196433a4e7f8a3a0cba739ce730c8d39e63118e529ce7111c1aa4e5987060f0a3c5c03f065d1dfe2d986788ef300c401a843c8eef040c3b8c05308cd03fe07f80208edf12bc79d469588f61a52092c15d02491d9631c8f428b0713342c1475b807239ca32ec40f0cb9059628b81648eb30574757475784363a323a7c1551dbd1d2e0ce8e788e7b069473f41ef82ae07ba0bcc15502f11bb60ad8e5882fb05540be417b82aa05ea0f8c15703e10c76188831c863f0c4418f432186220c820b4c15302d10f1626283c4886b108c21a4431884610c226ac4c309a919d62638674828b13240a24677898e19da33dc4c70cf50f2e26283ca879313141e443c3898a0f0a1e3c4c5078d059e0a981668dd31bb4374472b8e7a1caa393c73d0e4d1bc63bc86f08d771de435d47418ef21d3a383c7650e0d1a7e3b2869e8e471dc439147318ee21dba392c77f0e491c163bf87048daf1dfc36b47298f161ca2372c78b0dc91bae375875a8e5f1bac3a546f98dd61be234dc7310d351b8e3ac86e28d471d6435144e58eee1392396c7770ead13963a084e4892b1cb424a472b8e5e1252394c72909291c96395849488971c9422547238e46112a393c72708951c86390844a9eeb14cc0bfc15502fd3c962618f248877120425e843a8cf3131c33c4e538c6a394a777c4251ddd1ab601586ac9db3056c76c46c582ae1b1276ac15d1da91d560ad87549ceb134473a469782ba1a5a330c15d0cc1399e2668e668b9f05742e7433186260cc206cc42b01b105be0ac816e831b056c0c6418f82b6063a0fbc15d03ed137626584dc89b3132c26c418b82b6062a0c4c15b0311061e0ad818688831094220443d884a10f21c8c31707210cb6189832c865f0c4c19743d7899a0f5a0ffc15d03fd07e60ae81f883fb05740fe41fb82ba07ea1ecc4cd07b10f5626683d487b713341ed4683899e1a0a14cc15f05310a6e0af829a852f057c14b4e4f82be393a0a4c4d10291104e24284129d8f057476344e182b61382743c15d1d0d3a5610c8e949cc312147304f7380423c0c07a811c9ee312ec26dc4cb090a136a7b7c4bb0996121420b84d886770cec2334f6d802603b27b5c02f00e13da6232811e9d773ccc358476186c6119a209c4cb08251bce75d86f28dff1d8437f4f678f0a1c2639e87089ecb) (ReplayFast.packedGroup 6 0xad4175867511e21e343c78f010e6219342a586190b1619bc17088cb0b42421a859c40509a942c61c18b4e9ddf159477750afa02a054408850ad895a1352855c4ef0a02189a854c4ed09fe189a853c4ad07f21352852c0ab014a0082851c419214318641e88612a13f269431a8994a13b00f4020843ca13712fc39d5099895e12b45a05097a12e163c2c68a42a12f2d0484ac591149d424e80a814f0221413625f82d0a02b03bc23f84b720290e6625a83989f5f12441e143998ca6163423f84b70b5a0f741c18f9b0f1a1c1478083991f5e19aa817c3830b620e7c7eb867a8dbb189c293843c8d4f107c20e85478902151a088c2c711f603bc17e86a702211aa601b803b08791a9e0a589a1006e12fc821411185fa0b1c1608b0b16ba03bc08886a8854f0b845af411191f603c431a847d056a052c4d084bf05d60bd4094830506060be458e8aad02822d8406d80e50cb20a9c06281110d4e1b74784902f05510a9e5b088fb0296268407886351052209c1538021011e02145248fef83da36ba153c659020239d404d80ab168e16dc33d878f0f221b8436c8fef054d1aa617e82c711f60b0458580f116ba18d423e8829104e03bc15a83050606052c4d084bf05f20bac17a812916c22c7455681410cb2036c072904d0042040473a80ab168e16dc33d878f0d520444844c0c51bd141360478085149209cc0f68da29e0b00e482640ef868e03bc8448f052123052c4d04f05868e42240778b5d16a20b045858b5f1e0a0be45b0508f8caa19b2846c08101653c1631186350ca63c12845c40f0b86185a844c15101dd41fe2ab872f0d851dd609484c1028103be314834701de0b1c16082b511fe23ec47c88ef120214fc25586350c46192c3b5876d0eea3c242ae8f0100f210c426a840511fa0a4c83f86871206194c77b866b11e20e5c16884c111e9421e1fd88f4a10b1964829508388aa118c1bd5081829e22a283fc0cb1bf5412627c862aa08b3f8418e504382520502817c2370cf540361e8841c9f930e0c1e34f7f82023dfa7c0c5a91c913b06237847912552f8614685a896032f842da8aea8e4f1c9c326441589721052225c4c5066e112a38ecb670a9a2cd234cc6550b1a19ba1a3c0ef058e0ad434c83470e3a18d4580846f1f023b043448fc90ed640343254fc99e123bdc4d4814b12053b0616380ef0d320d1c38e8b011d8218a425d84db07263f1c25d84db20c2408c18d86231c6d3b067c0846f0c6a1a6415a8ec10d121a2c81184b30c461954325876b0eda3c247808ef70cd62d9c5a1858f012e2942760c69909760ad47e48ec1201b188c8114ec181e6132425d84dd08de108c31a8699056a40340a588f5081223dc19b8ec0a01b136c8304fc989b6137423784230c6a269c45289991336188c0788415081225b44ce864f098a0cdc3934f818d3212ec1688997029623c2580c0ef0d32267c16390408e3b0b1c0778699203d0d1e07783470d3312ec09482fd02810d1e16382c1132a052c47742d1825e0b8c0a042cf89620c6c7c040ef81de0b4416082cf132a0b0416382d1059e41440a688ee859f0b1c1a382d101b60ad4167869920922d4234cc635058e0ad480b8b5f029a2402167c99f160227b40a888b881df0b1c1689023059e1a2416384bb05a20d1c338904501b60b0415a8f4f08d2136c817901b082a410c2598623086a1c7434c8fc9114a2664077900c9f9312cc31184350e26108c264814b11e223dc47a86551f9140be82184b30c4610d42ae876d0c9e25b40a588f30a9a23f2814c9a31f67052c47e4b018c6a405a261c14b137d0d262c9866e868f0b1c80f82d185f20b3e82282c705820d245b488ff16aa2c3c2598b6b164203c423884230c72131c06d82b51dee1e343c7855d0d521c8c2198111068e0b3c598849b060a136c168434989860b0482282c701b60ad45808b5716464044237842316da2c4448084c71dee03c43c6878f0aba1cc435487230c9a044419a854b00ba0d245998413090a2d041bd84b11f65404631a863317392c0626180db058e0b0415a90110c66405c580902908fa23e2814c2b501b64044319901709762c2447c8ef701e21e3c354811100c22cac2429015860a3d3a580c2b501b618cc80b902889870b0482282c701b60ad429f84c3160218d459190152053411458d44c385820b1c06d82b50a7e40a45ab8b5f0846130c2558b110c6a40bc0788b6d0cb23bdc829878d0f1e0f742ae87310d521c8c219864d02220d2418c854b00ba0de45995029856a036c16082c70a7e4044319907f095e40a40a888f8a0ff18cc5858ef70f1e1cc4325907d8c462d426dec2030422083c6de507b8412082c6f14f6d800e3db283cc03d20ef14a40b950758a9a3d1a839caaf163e07b4525507192ae052c4f7506f80120064076453f88ea14fa836c03f1d6141ae33c8f0b9e16135229fc46f08fa251a29ec53f0a7a119a834c5c704d9419e4a5847717d941964cd9063829623d2830c8f30296266282fc951029627a20abc1570406059282ec209041e36ba82dc4ab20b31014829505782a2240a82ac15111fd414e3c484d4a09b14948265051921a052c4d7504f937a052c48e504d845205ca077c0ef01e22c4c17c8994a097052c47d504991f205344cf504789a2133c17d5045858e0bac80f82c7060a00dc076801905d2))) (q (ReplayFast.packedGroup 6 0x188c41a485fa0661e1238bc46b0966188c38b843490b7216c2c685930fe5216e435858f0fd121562b38c991c81214e3c6883b9e0219aa3fac58d0faf0f8c81747a3897e43321a3c4ff09da189c41d87a310be13ec27a84bb0fea20d41a3858d09b61a242e38689003a050c00b80b110aa1f5c43b889b013e214a42acd0f017e0c1c6fa47f590761fd4438814b08261e9c42d88518d123f7a3fac4bb003a050c00b883b01621e8c27d84f50fea1f5c428841309b62184344809f10e6171c2d88d108feb00740a1801701621e8c42f84fb09ea21bc43b814b013e025c3d287f51fbe163c344889b0b8e214e2d88d0c90a313b427a8567003a050c00b883b01621e8c42f87d710a2025c42a809f10a61fb42a6858f1c8121566878d0b0b1e15343f24851803a050c00b80b108362ebc430809f1a0920ee3d1885f09ea13b441d856710c621d443888550fae214243ac83b068e20d2431c313062e3d72428c3132292003c00f801d002e12ec43a886310a211bc2a68e471c661a247d486330ed7191c420876a90eb0c4c18b8f5a90ab0c4c18b8f5d10dd0d1e41887d7068d20ee242840d1e751f5e18991490c4620921a3c4ed09ea159c3d1858d096a0e4c189914910be13247248e411c6a1a242a6854f1f5221543e686530296036c1a3866b0f3a437c3bd80fb1e123cbc41d47a39122224c8a3814b097621f43d184b308de188c7a484870d12136444a87d7081a102442c886b063610c438988419e123df23ebc4bb02961e8c7a48689112a121c26c88931122451c43e862308de108c27684ff0c4a217c27d801d09ea005c2648143016221d42e3809f1a1e34442db880b0fae21ac2098859066e3f4c17788408faf003c27683930b26106c3f9828519e60314642837100de342c3eb81ab1d66334a8a4c47f096e1cea8a3c31309fe13b423f84b72285451618984ff09da120c8a1c6270e75216e27a84fb0b8e00740a18017016213b42b3885a90f31994254485f89da13ec2d280970b45216e44c8893113a21e442e854d1a11215642a885910be19cc42d51418c4632ba89fc5c907b544be0e7816ea103053c0a587a09a1316c404f8d0884eb09d47a34c99a102221264bc4ab20a51d2e64b912f0e9634ec0d48c98a27b0c4c18a848906f544ee8418e6ca2730b642545137a26a36cc1088da0a26b080c1058dd6a1a7434c115513381de0a4c187513185220c3a866c483219944be64b8ca71aae065c6c450e183a23a5a86ec173051a3aca7d4c87310be0c6c44146ff87d23d3437f85ee9ef343742d1857d0d053b7e23584d4995f12cc7d4843499230ff47bc4c5b992e32bc62d8d630366324262dccaf1aad311e25b843c987f09fc2c785ea947f027c04e8a3e984f11d476f4c21811216148704c1d9842309c623820f1839309e1028c269843316c6108209187d1cae042872b05d23b1a630c007185f004404c4c23984630bc107821518c130be6108213185d0cce01d8523066531966198c75041e319262bcc57041231d2896c151116931a663d8c75042a30ca61cc0850e551cf60aa873c986f01440384c2b89e207ea613c203184d308e6368c5b0422309a60ccc23183230ac0ca8c389833068c0d78c18984730dc6348199184544ae04281f6a253080c6325127855a44962a08188a247147c0eb803302dd446e0e5911aa243180c775511f86e201d20c2c4f5030a0082136c051009a09b288ec08f0041446e2a08051031944662ba81f097972f2c36251178b622b8288ac5430311444e02a8186a22315cc2cb510f8782396a886c03100e9442e028818aa21301440c351079da643ea882c04521ed440e2a1818a82ff01140bf51018aee07c283fc50d0bba14b483f8ec8a1ff177487ec52d0aad43ee023824121ed43e60288020a1ef14d40be50f58bfe1732879c0890b9d43c62ab90ef8e5e1b32876c04d0161227e875896b02a2227a875c14f02962312874c5430ea9439e2a7827905723752872c08904b607ea871c0251c99438613181fa89bf137c271859690cb16dc33b43c5866e0f9c1e2486390ca218c01050df890e047a86ec57b0b45436e2e0833f07a943661b5851d006a0cc2167c46d059d435e23983e709a9435625784d49e2b196478a44438f221e4c38780790786110c26a50d3810a07fa868c0350a3a0dac197480791fe0adc50a47d3910a222441f87d3100e153c15c81771b25433e12681faa19b03a421e50cb995e358c69d81a1192132be6578195035a3262657ccaf032e364a85bc3430acd282e509854d1415325e64b81ab033e06dc6444c97a16e06c40cc8c96a16f42dc6454d479a8e36ec6b582031bc1351e8658205041e351a865cd570412369a864c5851ff9431e06b829aa18b372c1048d74a18717c477550c182ee27f2840c8890a9a215a827d04f02a2420285fc0ef059142d608882c89aef34dc7828d949abb07b485a4d4d9a9a35dc1038d5ca177093485d50bd955a07b458e50bb8b0a07e285cc06b00ce008285bc1a51a6942d61388d3ea15f073c745509395420aec46d50158a4a05b2376c5430dd91e2625b847f1e9d16861fd8405126d04461829093058e42bc452811105f2240a088c2c7215e23fc48082c111de18d43298789215e0b1c4809015022212bc47f82c111de18d423a9093114a42cc26a88fd05260f7432984af08ea) (q (ReplayFast.packedGroup 6 0xc3c145860d0c1e40ec80c86451c4e19a47215019828602d472490191a254106697862896e3297432a8b7097530e4c5c4812f1db60b74328814b22812e2625a84c917522e242c98a69024e462a5c4cba920f6214c5fa4a5d9712410452e514192922354820c59320f540ee0a180b51c3233ec80cc593147d3cf625d84cb1f2d3b962748ee49a5f050c8d587890d163eca696cd311d991c263c287090976132c09b8f3d073d2c6e30e866509d23f42184d041234645048de830901de12ec16882c905e62c6a663c04d00e10c2e6968109198d0c26185858d09760b44184839316361a241878a1b1a5d214e3298852963713240a5918e8617163425d82d106120e4c17285a9163603bc80c830b090a39242b786232076390a58dc58d16361a24697ce191a5e3924085862311f12c6e8df862316b2291c58d884122b946fe2c683011c91462e54c918b151d46f61848fb2a37711bc23e8948a37335cc0d68cc2a36f383c6b281b11961321e085810f190d46d60a588d48303079c0c1818105f546ce1408a10a363088c2d45175a2ea23ea494c92911f546be6eb8e0f0bba38528d6c2b50ef93e06172907d1f01468613f8df4a283410431450eb84363b6a820d041234524960a58924a08311fc76e8c470b5a0f743c48689209a41027ebcfd71ef93d9e25a83a31ece19aa5d4c6550ca62ea2820c3190c420c2425a8fb30b1a0e8c38387830cd619543298b249fb3247415d8b6e8e5319543948fd890a7214c7be4a1b844a16a2486c44f09511df60a1904f21d619542a7877d0cd5231650d890d05722312803c27b155937f62908523088134c627584f90b45286e15d82bd143534966fe904e927f34940848cb092530aec585465d999604246984309828646ac7b7868b0f1212ec26e83dd05a2406c3148c7d1a620c240a0812d127e03bc03b8ccb0212197414890068cbb18a432e84b502860e4c04c91a1000e1e14058871b1a26027c494493f98fa0c3c148893e8613050c8d5868b0f1218a47b784bb20360b4426e83dd18fa0b9449f83091e6303bc6fd8077018a332a63ec623208124fe314865d096a31f46988e1d021646843bd87850e121c6c49483830e524504467472989921ca2494c93f1e6224a28d5d1a3234e26828d4c58103f1469e0a888a4a15b0f8485641658d0e05928d2c52502e5468e0a7904aa2cb459432551a191e20d24465519f8a523aca8cecf0f1e6d45d615e8a109d2712fc749917482cb170c0b2519b9b8636bc1078d4ea33312fc254519799e635ba8cac4cd067221d2748c4b5163a2d8477c8a488dbb12fc36e8e90a117194c7be859310a518ee31182ce8ac307b46d8416582ca422c252838d0ac218ea8c9c1e9005e3ec67d881e8a32301845bb518f91e223e4481918d824e19548c5c3950f1a3df28c4c6231635461e13b8dfaa30b188c58446e986920b840f686e8869319541a4516d82ba08aa7d8cfb100e53be67be86531df20d228add15b1b911ba637482d286930b841a44e3b9c46371c1068e3aa283164c1cf4b97881e45025c7d16d05d60be45c78b5b0c6a12b45b383fb08ea414c32c8b1e971f0be417582f1171e2dc45cb9183895a460623a86330cb245fe1fd9052a2fb026c1ed517b8ca6414a8b6c9a3029e2d6a735c0e90f4612fc2419049228a3c1c01d852722aa189c0fa85011cdd0e56780855d096a11bc3118431072a1c921f9c3f3063639ac26a512da2da44b44f4484190821dea8bcc2df05c60b9458f84b50caa19bc2c98a4aa2ef188c5a94395872a19aa8bace99088145ce2419048a2e307b4169516f91fa0aec586516d829e417a3bec77d088945ae5559143154945a61fe85b51f921c446484fc98b6a3f227a5c007001202ba326cf4b0c991d7e3ae875f1e121c1433a8fb7891a3eda8b3c0e501d600828b2c77d0cd5458e0ae8085004145868098140a2bf35647628da89bfb380c6d982cd1bf94576170869899a333f4668820919c941a627b815d09fa41a28adcdb30c8a37328acc1fd09d205ca8abc315084e119a8aac7a309063ddc8244fb588aa3ed26a6cd4d22aa08441018dcca2ab37d41058dac81b303d406c5153889a116c08f4f6988a63da20c2c185031941b627784f720da15a484151518c063c140f4514f82be056c159445988b210a414c82b2a29b0df41bb851d1d61452e0268efd805e01d208ec4890f4603a41b3811c8e4b108c25887248ee73f2438885ec8c9f18cc3b9464988f212d418d86231dfa0d52222c649088a193a8a1c3f50a9a3bfa8a0c5c51f9d433e41c88371e05430e31990c2a19b207c4108f02a18716c4857c67920ff3ca47e44729824e1ca283dc46f2281419e3e287c7004107d607c8069023907ce0fa81f3013141260748e909fd313a48244fa9890a103426c4f6b8b1a164c4c24f6588a213627aec4b11ec923062a7854d11813d6e0d5907e8d3312d434c4f5188fa3fa277fc46d1dfd06160ad81849dbf18e43bf40fd81fa0522762c20320f53b0629f90669c6711f47a84d1189563b7a687c1c31ed5343629d90c29a0b16148674cf3806642ba32ec47d1d810596267865c82a7054c0b2475782ba1d5a669c4c70ce5311e23f8c46990b0b0c07d90de913716c47d7867690ef3c941ff87390ec617ba43ac4251d890f0e1f38337078521ae18984ff09da12fc8a14861904a) (ReplayFast.packedGroup 6 0x39bc1d44cf781d21e8c163811b00de00d48aa432781de0c9a392c31b07ea153423784c9024e19647c3878d0f1e1e443c987251eae1d8c35a838106aa0d6c19a84491e2e05121b2c36706ca07a4020c0411f811c8e0318cc4892b1c8c24a4c8785762c4263ec2ef217d31de27484f10ad12bce13d8af298b70dc42b74be1807a46925d0c4e909d6199258dc0d7053103ae075893e86131534184461ba292186c31384e70c8128de0c3818900ae15124a4c3a11d323ec24a3c47f1dba3ddc6234779813e430a197c3670ef20cba49fc143204524a62938faa923b083c6bc43a385ca16a21cec39d09160e8a166cc87127d03ae07582cd18f9231670c8099010233dc18380bf1bad0c2613d8f4684eb2cac5238b59155615341fa8274859b03ac18482cd2095230e0a588be8e0f13ac3328f3c8873174c2a78a0a859b1884166914887430d9473f42cd92920c642c685ad07ba1e2434484b50296240c7eb83a283032c740939171155903ae18489490b1a12d41c980eb059a0e8431481810e0e0bb421c82e3025e0ad42e980db0b5234c410f877d0ca241ec33590350f0218cc3989165088a11f42a788c28efb0b741738e4e8e0f18a41d084bb1292174c383868909b615bc723814b11811c1e25a80db1292163442988c4830318a44a4858d01b612d43be8e491c2e1a2438388530976036c17381808efb0e4c25a89490ba61634314813b0742036c2d48d31123a1a24383812f043e0b9c429877c923b12ec2e984db1c3a15bc03b8e471996043c46043a19292163406d84b50c520e847248689123a1c1a0c0c4b5030124760778e1705ce214c58947078b1a12d4429892887430e4c25a89490ba61634077813b0b5234c4146830f0d12214c4a3812f05ce087c3be4181923a11bc79b907b0e32157424887070eda0e841cf831b07ba3e8c0c0477d81b6393c16e86510ef9251e25a858d10a6036c494c58d118924962378f36923b253c15d8b8c918b249432a877da0f640d221cc3051c910b3625a830901b6252407582cd0b1a231432a891d08720ad4176877c923b14fc5d0891d143e3cdc79a8f50918b41ec3358947146e1e043988f508efb1df417388532056405c5f7443992520b3418489490b1a10e48ba8e16887324a41668309129216342e984b5072610e417988c51c3a19fc1838e1b1bb6177470885191746448221cc14308710b360758309129216342e980db096a0e4c0778929125a1a3458d85a91c2e0bcc17682cc9637174c34680ef0a7e0a3417982ed0cfe0b346ed8e1b0bba11143b6855d1e023cdc3358655174124b60778f81061e2f84724492981d618a2166cfd9059a195483d8b86859b3f6415d865520f6251a075c309059a1e2418280ea8e1309fc8af457f879e12a20c0cb791ca624ca075c7890d1225242c684b5030215fc07583cd860e214c6fa8281143103ae2bf8425097e03ac26587890d1216b40c0813b129216342e984b507263b948cf830710a61c2409782e705d224b4047822b05b612a41c88fa9079a15bc494492da33e3cf404c8fd10022139c28d80710316316c50c470987ba12d458d87088aff109425f84cb1292174c1c98d2d2292148c2bf85a30afa187e09b84a8830316b41ee84cb01d612fc21289490b1a174c1c98181025e187c8a483191ece1944254808701320a3417482e70afe385c6fa827b212515fe291857f0b45187e09d84bf030204bc3c484cb01ca03ac21289490ba60e4c6968ee5060e0b9c1748ed70c3e023c63b822b05b612a41c88fa9125931de294821d1fa20b7230fd07901323cf40088fd109ce146c0c781e283031e24344847f10d616b407280eb097e10944a4858d0ba612d40a183931a4a45240c08c7710a6187c4928fa921621ca20c0c5a90a460a3404785a3065e13f41b2836703020082692c3dd0d1225242c684b51636214c384c7091a492c4e48182bb162534963358655164924b63c38fb0925346bc8498a1921ce2c4a30fd149065e147438e8e40859b0c244a4858d096a0b3408882c905ce46b221cc85320e10c9e146830e859b0c241c989490ba616341668327125212d40a1885305e641c2193ce191a5a3872166c3091292174c34682cd05e624a2166c3091292174c2c6892d059a1a3425a82ed0ef90b3624083430d1a12fc0a183930872385c39d85a91a620c9c17285a31c0a160417982ed1b6a431c82782cd1bfd10e60c8868d085a050c1c984391a5a3b94704813b1a5e359483c8529011e189c30f82f705da07fc6924d2f805a145c18f86f70d82059a496c5d3072610844968d2d07fa3832496c5d3072610840a58e0b07ea24b25d4c5190ace2e8e27885a292933ecc69789492082050c8d5868b1ede2e8c1488c7d1e612e8e0a191ab09761a2c7a7844d1a5e252480d9041099631f417e8e31028641bc7b690bf0162344c18182ef1bf6049451f82051ba125260a191ab12920b947d98b718d1644c24a4cd2f2082050c8d580db072640642d48ba30d120bcc1768b711752188c54789490b260aec70c4ba9872616a470e8e490576164c46a4ba39a5e40648bb8d2f006e03b40a191ab01b641046979019237640ec01b80d717512e2625a8b890c462a3c5d18ef917e940ee1c985a9096a0b8c8bc91770f0a2e2438d86891e6e39242c98a8ea03341040a191ab09761a2c80d84dd0276)))) (q (q (ReplayFast.packedGroup 6 0x158c2af818f03c205640b9808f068e3ed2035c2e9024603e4231845b05a204bc1c0841b071e12a4331806b0ed20f6a035c5c90bf2150c0f3405388b212ec24384d91fbe1a2c34484cb00d601b406d80e301d2039c0298fa902c6044c034836106e20c1c68384c902860e4c17d85830ce6153c392808f004202c467647259d16425c5d18c29079b15140c6418589da13d42b441639fbe1a24345845900d601b406d80e9099612ec24384d907ba039c0298fa90246160c22d839320da1de40f2808f1f6a04dc43c40539fbe0c1c2648fdf0d1201b407480db00d61a2c22c816301ce12ec24384d9030a288c26581130ade18a41c98673221a014c028841b0e4a12d42c68c291d6a0f3470782b9230930a65d18c290c82119a392cb6d16ae2c8c3928b32985335cc70781951b35190669884f70c812e8e6338c5d034e30a227bc4e71745061607480db1259058e7ef86890d1601ac03680e901ce15bc22c80e301b6121c09180f902c6023c27b8c15060e13240a182fb030a30ee3a58672982b056475984ed1ee513de07480db0b05058e2b784c9072616a47458e09144619cc84b91b9236d029e3a58d4713f901b625d84871fbe1a2c2658393023e046c8a980f501f2029c03683011e22129c7cb834722c639bc2778159016f13f42d183070455029e0358487023e03e477e811a80d7116425d848709b23f7c345868909960e4c0358d25016e044c03780670836341c053808f051a0e0478140a7860e0e4c67b80db00de38242d481131a0e019c073819102860e0417d8f03071e39bc0538edb09ee072c0eb8d090952425c6358c5f187630b46278c15041e058a27bce09099213da683c4f509fe19048ab44f78726026404085a9212e34bc6f680bf1a0d02de22c806b01ce036c1c98cf70976121c26c83dd1fbe1a2c34484cb0286048c22d80f9016e3ea427b808f051a02c417d8ced068e3dca676c15b20d121e627f84fb062e21e227bce090ef207962588393212e3e5c328907b16da40448178b4c816f121c09180f901ce3f7c34586890976136426581e50e0e13dc781841b011e02da27bc4ef09ee159a05bc46308b63e5c04c8ba1010202dc733470789da13d42b341e5890e048c07c846301ce3f7c34586890976136473281e5011e0a347b981e7062e0bec20d826504ce0f6a0f2c4870246116c0738fdf0d1207940f481731ca21c1a0f2ce65090e048c07c846301ce3f7c34586890976136426582890836386c1c78ced0132437404081e51d5e0f6a692c13b00d50e3e18b838f1e0534262508e408ef32d643bc8b4499db03e422d84ed17423c0c1c784a880d70e4c7ef868b0976121c265811b22a63f2c035806f06023c442538f97051a0e041a38e6e99b318a45b28a4b22ee353222cc2e71fbe0c1c7058fdf0d121a2c642813b05860bbc22c4b898a9e18a42b7916b04f23d1c6f78b6d147f188c5ac458396ca2d4c5b384b51a49116607380e301b63ce407d8487024612ec26c84cb0992050c1c9813708b23ea403483710b9a02d42c186730a9e1ddc04790cd1a12433a3bbc143016a16a476d8e8b212e351c51f8d068b07036c5b2882d10562e240478f0288b3017406d84c9072615bc886914b08360044029805108b21ddc2c1863f03fe17244968a230ce645ac13c8cd919da08ec6d3492d96a6284c4968b2e9c17121c7ef84bb09b21a243458c8501ce038c06d80fb0586048c79c84cb02860e4c162806708360c1c1c082ef1c1a382c02e84c9072616a404c8edb010238f40e590971a5e45ac6e48ded0462341a548c58d14ee450c5484e3d88b238f40438e418a7a2e842b34e3d88b2078c0438ba102e5386e0968e6f015e28a2706cfdf0d160b141c984bb090e136420d82c31e721a2464280fb0246019c06d814305de0e047048e0b811e02bc5148f029c132e245b24a2989ea0c5427d8317227d19ce50b8a0f0ce62862511c54d0a9e288c5138673145134be2a6871d165619cc599492d80c60fdc2a98efe8753087483c438189de13dc0ad81590ace078a0c0c381075206045af8b8f0c520e4c83e858d125a34bc7244dff85722c2a697ca1b236637ea0c0c18116bd0e562378f40830306041c083a90c5234bc1798dff056a0e52702c00701310e5683e82ed161618d45a8846f0c961db41ca8b1c9bff41f41878e1d05262c2c15c8a109a5f2d7c1d48629070241f40c081431bfe0c0c6fd8e0505d240f406280811a5e332a702c381075241f431480eb030237fc16183031bf60b1c0a182fb1d2240f406580c5011e097c1358e3d199609b43584dff896a0c3c1488a4921162d82696c2b904ee376a394c3db0bfe0f5a390c0811a5d0e065af830507011ac68a5840f01610e5626481270caa0e521c0cd2d0d1a0bb46968b8f0b1a1a341d4907d096a132433f82f316a22c74585842308de049c32a87290c6a03cc1ca838107061ac43908b47028a0cd48be4db5844233ca696c3a920fa12d407586871a5a0b9c5b08b5116163df4237878d0f1e1574398892508623d8406d831b1422046c0378b2c9a5f01340574d2d8d0e0ea42648b6116a2463458e4d259efa11bc8ce418196be0b9417184b505be3a4458e8a490caa0d243bd86e505ee06021d4c0eb072639ac07582fd0f46120c8248527097e4514074811b023e00d422f80f9097e0b943138fd10a02) (q (ReplayFast.packedGroup 6 0x38b46b7820b1b85167e2cf85029bfb07ec17481fc88833afc3a7443f9bfa110421f83b909023eaa825c67f04d617323b0c397069a0c7202bc455055e015a02cc3730ec1015e02c818d00ae119a824c6071dd5410688381668013004400480749a5700b40148d2aa07b1764888503b8bae444281ac2b1223540c61b6856ea05f06540b346cd8d9a1b5480cc17d000607c219ec489067a00840348376a01f1a2c80d50039e5221927fdc0a51feb12242608ff39e063cda381c703073d3f66026908c92df053c4b7432fa2e61e8c29380e9097e120c08d832f0b593f5e074904c9fab32ec1a88e1e9fa7007400780989fa300b435d86f102a6164418e438d871a0f6a7e5c013003202ca7e4ca17142a284c50c8cd3141d13de27b8eea9f871b24759851f06f53f0604481fe9f7707a40f18051031d3ede237847516a13ec6319900e9be311d42a68f251de6191a230c15908c23aca6bfc03302e135de0bb8a10992f36446bf820d041235da505c08903ed10e621c8a0b0aa62cba555caab1546196464b4deb9f6237c42ed8dea9f63177c2ee8e389f473ca41e44f8d824e03cc0a2432589820c92593c3fb08022c9a7c0c5070a660d4c2f085569ee7142c39e8f6d863a3d9e37886c69ecb145c35d81669ebb12ec8214f558b0e07f27a9c14f13693d1e26881291ce13d0e34487889e830b0c79c4f3d894e04ac6cd4f37a0860bf477a43d982523e940a4424582ee09121a0c3d507b20d040574f35808e08d40be4d639aa2358c0cf8d36855318e41544f318b0e07e2791c425085218b21e3c3c9078e111c7cc43cb8cf23ca41e54f1f8cbe1a0a2e7c35106390b5616a85ce9e3b1a2c3c44f178b1207ea77cc71f1e5d3bbe257892c9cbf0f8c7e447d388d6397a0fac46d1eb904c624481f481fb04c407e4185830a1f4a76ec3f11f85131e2638fd28dfb11b47c643df87be1bf276bc09f013a2b7a195d077065605ca75ac6530cdd226e33c844711353abe15b87649d3316bc2df474b899a0e1c205874b0c5d3a460378e7299db15346764e7f87f23eda739c48921060482738c4271fe938ae7158dc1040e379a735c4af1de1399e0348e709ccb461458846f58d461bd272fc4ab086124b632a858f125915962b283749c83381c70c820d1b6d2e5e1c38b969c1b13341c3840b21b6397c2cf859d1c1938fe1c38ffa9c7b1bc43a24e1b80c23c72707c6230c8d16fe1c384071f9d0c96205838721b6133419c85bf1c1a167c1928e5e9c1b140c1bf8f229c1707b41214e09870e102c7f948778a9a21da169c2d30f1937267ea84349b37116c07c8f1e84f309e47a34d2f88a63eea692c54f1ea50b4e79982d29a130094288816699db01741ac40a9968602a45ac4cd98dd61b32633c053145931763198f54987700f47454c2980a6249a60ac19d22090d5e19b83df06ad2e8e0798f42972b148c290873a88b316d422c4b8989e21692548c78f0e62191a52ecf7d14473c3c3bc494789fa1692496c2e10cdd24960268020918b11bc801482b8c460fd2388c5af0e211d9e1d88fc6893312240fa802088c313b4010432b86561102036c31b00da1d9a19ac3350b86104424c849b07aa118434147d592320f7c48a476787be1d9a3bcc4b312491dde19187a28e97115c254472788f2153419b84230e4d1c963928bb30aa628ba392c54f0a9a2882388c4b908123d94317470988121362380c48709b11ba637586c28ce712bc320c475206111662f6871107910fd61fa84588bf31e8c8aa80e9006a046a036c06d0bf118fe18d85f888b312c418d854d08b117e623784b10861160e0378eee8ac741f45af433b8c7e0cea2afc21d1db5116623c84588993027404f88e288b310c438c855d1cf61db473943918b120e421cec62315550e3e23f8edc86cb45dc5b2433d862a0cf21a4c31907390cfe25d847f0d52251a19ac685203509d62c6866a83cb080c6b741818e0204920b1c5190acd044e25a834881d7188c33640a78caa12d4374406d8e1e1c62029c0eb03023f7c182805280d713f42d1822a80a73f7c183806b0976014c16880e701c6036c171812f072639ac22c8fdf0d161a2424384d909961324174806d0226341c053808f03ca09d403483611e06058c0ac916c84eb01741ee8b890ce5079606d892d00d220ac78141639a6230e4320829708ce128416e40a781b613241c98e8b1db60264008910d066a3ea41b886730a9e1dda036c4c900a60e4c1718e6b00d60ba425d82d101ce036c22c848709b20f747ef868b0d12132c0a1812308b603e451b806d011e305405781630ade30ec053416381ce41b47da81852279029e2b7841b0e9628a43ea8f0280db132c26483930b523a2c76d833500da3ea4339909703ca2c2415c88c480db15bc51180a680d70e4c02982e31cd612ec16880e701b6116424384d91fbe1a2c34484cb060e01ac174805d022601bc0338d070702106c781838f011e020404285a900da058c0eb8335067e09d48a1870914810cd61c985a919b1058e1c985a901b604bc26481e302e6394427384eb0b923fdc1ed82dd066a19440b1833f1a5e45ac6f68e3f0466372219fc5911521058e264816316a62d9c5b2842308de3f4a0b1ca5d172901b60c7833f0a860f6a035c487024603e41718e6b09760b4407384d91fbe1a2c34484cb02860ba403583652106) (ReplayFast.packedGroup 6 0x764017815b00a2343c08a8119079a0aac15880d922ae0082246c1c51e41110e37c869d00c910ce7b2874487cf00cc89743cb806a3f721e4c6f501c10cb68aa832c878f1adc3ca86b30e1e027c2d883c6863f145c18f80a99fc2054a051c02f00e501b607b8e75013620d4325806d01ce038c0548829104e2d1c0518aad05e20bac17c8b0b163a2d8431c86590b6e19ec3c8870f0db20914508811122622cb41e1c33707d60f22054c3cb015201b407480db05f20fbc1e18b6a87970bd417582f101520fbc03680e907ce2d545908b0f08d612ac1e543e787de19c423a8fb109162aac1e2c3ef0b6e3e4c33c848d088502a6054864b05f22d3c03680e9168a12ac23583c4879718e484240a98c960be45a7806d1042207c0748b45095611ac0548b2901b60f741fd8b3707960c6421987131e120bc41758b071dee2c621e5c0e301ce024419e40a98c9602a41e582f9169d0f2e32580a900da10040748b45095611cc1e2cb4d0ca6414c31c82f1160d02a603680e91646036c07b8e750136435c39986e50e163c241e2849309220bac17c82f501522db44328ab281530bc41e580a9164a2ad404b906f14a10f2e797886515410f0e5ac8c2716d901b6325883505d60be47f7880100da2cd45b08b4f16d62c945ac8b6d08e62c8c1f38a3f0caa34441f9873516863c047f8877480db192c40080f705ea0be417582f1106a39d404d83c3168e2d745568b2d163a206c0368b5f066e40ac2db80970796292424986e6878703dc7f782f505f20bac178864b1cea026c5918b0308e60f0c5a58b191f6219642009052878720e45588b0f0c720f0a581cfef1646192c40082f505d60bc45528b03162a2cc431c8b290b6e0fbc89f848b0885200617a8800964712ac591483988ea0f9c24583c50e161c3c399879109aa12347c3448b88ea18cc248848b20a520de04b8b3a903720d47f78b5080db10b45a38b5d155a2cec2b18b2d0b6e01b2400c0f71cea04c4846464b81ee20d441b88011cea02947d38829104e3c0c1788b0b0c722d7c7bd878f0e621e34780855d1fde2d442598b5d1f6e41f44628ef11ec20ad416f8a1102361dd4037864b167520067f7881b05e220dc07b8e75014a3e9c41c880110622c3c5aa8f030c7211ac255905308020fec5988e0b167d200640d8ef5100203dc73a80a51f4e209420083fb1e062cac7058b389deb20dc41c8f870f2601e423a8d1109aa2c8e2578b5690730bac41b86531645200640d80f71cea02947d380ad08020fec065883910022a947fa8aa69c17122477a4839903610041fd8f37106e18cc1788e8d10721e3c58187310912382a79bc2eb01ee39d40528fa7162a20547fa8b169deb130479b483987f610041ee881b106e03dc73a809b1dee1e3c3c887310db2382c2288489164e025c31788391481382e41b863305e219c407b8e75014a3e9c2688d071e063cdc77a84c1056a23145a0481b85e220dc07b8e75015a026c3ff881105d6204c77b87910f261b6403c8fef1046344420083fb0196205c40d85bf012e16bc70587da9fdf12fc07484831e6d20e62d78e0a906f3fbc24480f71cea20e40528fa7015a0be441b8ab51e063bd479b830502220c0c5b684bf16d6286451f8629230d3fbe41c8fef05f220da41cc2f910713fbe07b8e75014a3e9c78182f9166a20d45b080f71cea02b45b684af08e62ad47f7827304ee294450c809719ee45027f7c0f71cea20d45b080ad16da12bc1758473014a04a47f78f070eea45065ac8b4307e628fc5b54fef964a2ad4172830105fe07dc7f78a50906b288c41a4b238cb22c8a7d6c46f1f33188c3198fac8d3f1e4434f80cc944712ec428848701ee13441788f371a0e036c0748f13106e20bc4118a23102120d641988351e25192e21a863f0c96036c59682b5090e3bd21e1d0d70b6e1ccc3858f091f320f0a1cdc4790c460e6a1abc31b06ad3e0e25683e11f0504768b984cb02393ed67da8122a27f16dc32c867aa0330f442e6474f88ce0d8c09145cf8a16173a2bbc5350aee08f480c453d9d5a1b3c5dc84e30e9d117622e845108c6115c29e81dd06c615aa877c17d21de1552191c4bd06460ef289ece2f1b8608f46cc4efb8c463bea898c06f1cd9091613b82449f4f03e47d3443b883a10ec20f464f87e2193a08ec11d0c5144862ae8778a21b163c37f4ec593320c6c4cf46dd81ee052222cc0a108b118763118b44823b12ec79d84870f4621ac07491730d521b741d889290a021874762811ca20f366c4d3486190c220c2873c9a71b36269286ec0f90ee1436e3928a1517aa15445da4b8989ce2e22867cfe91f093b1625d80f49b37188c4cf436586ca2d8a1cec39d156503d607a8d9a8aff051c2bf4d6d9ada36f47628da29adb354c6b682071a85411e7038d6f032a366279ec48301d241343d18f07097e046c08f9047006a3cf2548c63315223e22866ce310c8a389a727c0d71c9e0b9c14c4a2394463cba37ec31b0df9431e11b85bc9f2716dc0508f930cf53e8e2d88fa31f3539663858f091cb2111c33d4df18c6637c2547c5930b1a2a3a861c4b90e111fd625a87f4a1630aec793508b8d161052373d06f0dce3a3283dcfcb22c141be32a82e122e141b618082ff05fa37727c1c5b70706110c43245039f06140a834c1cb00e93cee2438f3a80d303e40348e6c9d7f))) (q (q (ReplayFast.packedGroup 6 0x7400b861a901b196432a889c90170c4c18b880989820ef23aac4cb097604bc73847098636330221ec48308791bae0eb8d7e8c3739d417a80b28a131604872444b84a21d52218c6eb0da910567538f18881b14241a883c8873308641f3435b83a6467a01fc2f5055200fa1aac4f91a62434a154c06d113500fe17a803f155905d601f883b08620be407882eb05e20bd423a84af02ea2adc56384050c7245ea0bac0f108620be417a8655156a12bc23a863320b103c6078803f05ea2bc40a88fef11d503c620a82f515ee0bd417c8aff05d60bc417a80f1158a2b0457486590c7211ac82d414784464382078c03f05ea2bc201fc2f5156600fc0a3835505e20bd417c835b0f120c14183843105522ad42d6840d02ea03c455c839915750aa62d6848509a203dc7dc836106ce186c43a417591c20e6447140f19efa1e3c3708731081a03c423e82bb1ca638cc69282a90c42152c0ba914906ce079c5018383140110c620a82f5155d0d6e1aa841505e20bd417c835b161a2be4404880b15ca11bc7cc82bb0e110d6e53b8655007e051c1aa82f105ea0be41ad8ac315d62b6c31a846f0966188c2c68caf0cd6036c3c287810e361cc421888c51a4a191c7298319056a28142a58e9111d90d6e1aa8a770caa00fc0a382f51efa1e342ae8f0106b61de4259862301b619b416f8f5c86b72b4c25d89811f522b7201fc03f05ea2a920a3c03f05ea104c5678a77007e0be417a841315a20d5420a8acd1f121e34780835b159612cc496814686b729dc01f82f905ea104c5688355082a2b347c487910ec616b41ee8409159216c461f8147812e28f201fc2f505f200fc57e82f505f2105401f8af906b6051c56d882b15fd051e17a82f9007e203c40681471e2623b20a3c4b905e20bd417c803f158618d420a8af90a9a100c1ad846d084603c403082bb08962b8c20484dd09b20c042288e331cee1a540a38f2a807f0d6c20a82f105ea00fc5868ac1157e3df4319871f100900fe20a82f5007e2bdc17a8415007e202c4048a771dee1e3c398835b15ea188c72987099e26239a01fca771dee1e3c3988639007e42c41aa403f94ee3bdc3c78f570e621e342ae863906b611b401f82f105ea0be445e8afb0a9a3c9c15a909301ee121c86f8fb901b6017420181f514da3d3425c870915c122f653b8ef70f1e1cc431c835b100a0bd451188e8900b11b42a68e0e90073b747a6435b807e29dc20a82f105ea0be45728abd100a200c575835b1e2623921adc6391dee1e3c39890b115cd00fe20a82f105ea0be42d68789096e0f74180803f15862bf457c854d1fde23b403082bb1c661a5406d9042807f0bd45598a770cb21e241838305082a0bc417a8355007e2aba1aac2f5156100fe2d683dd08fe0d0c7be84790c6615343c78c5d0e623d5c323862122920e3c18c803f06aa0d6c19b805d1f7222f403088dc917b0ae415d88bd11c610244a44a7785d60bd455144159312105453ac4bb201d105609489890d1610540a48a7388aa3f6a538cca314df02fc6414415882a0bd47e589890d16112417e878909764582536cadb15ae2b4c52e8ad8882b2624345841505ea12ec7ed900f08aa39d45218a6b810238148464a4385ca2dc24c4c06d05ea20ec44dc15111b520ee17a8aac8ff30c147ef47f788d6414a3f6c1a71b1d1fae31c863515391fa619b83e90b623ebc7c747e7832a37523f1ca9700a62a02342c4a9074e3e5a19ac68506691c0e1618fcc8893121c3458fda878f3c2438585b107e2226a0a2c7e3107605141e3841310a212ec1688fd71f52036c3818a85150e2a0c6698a7c878f104c1e341458fc6104c41d8145078f134c7b78a9715021fc43f980531e2626120a2c41309763ea479d83dd10a21c0c3f487e714ca2a145438a7b15063c4c4be809f024e0f1c7d1844902891c0e26987030fd60e0c3fb87f915363c4c02989888fd7214426987fd0ff62a74789805313150e0e32983828e07134c3f687eb15123c4c029897e870712d42c683fd070616c472c87028fcb01a484647e394ea1f8c3f2883b09a63f7c42884bb1e7629e41ee8f130d1629dc4bd8a7300a629b4204811d14de29c41e3809f19a6036c64282d114aa3e3453149879da6438a41dca410826290c41d82f9090a12ec7b78fa909b20f744c38a9f15362a2c31982eb070629ac32c8f931699261e52584b505e20be42c68987153a297c54486530c721f5a4c3c2f914a229144c0c6330ca61fd241dc48508262d644c4897d09763dbc7ed84b51f52261c4c28f6b0d1225fc4c583991f36194c4c0878d0c4620ea5acc4130296134c468805311ad2d3617a8a3c968b12e47a44b37a13a41da592c985130e15344bd4b1986e2108258ac0f902452c0e177910a955703c475745cf804e173a550cd9303563612432c0a112fd20e66c38ceb0476368a41ac42b084a128c8b0481b84ce4452018c03101d90f6609483d9100300dc0a04795863632f23bac4bb09b91c4e3c480ee8deb14642f885a48dcf23d42c9890087430ec41d046e58a3a3eaa35bc2532205008e086802300c91ace23382b10799192e29685570e863ab411e873c8ab31cb42de449389061cea248c1a5092105fe75687490d3a05fc2ac82bb00c912462998351004e143c7b9873d0b2243c21e4c02b1d950aae21783c8822b013c08a807081b3) (ReplayFast.packedGroup 6 0x30f42908c45041e0ad40b0842500ba07a443d83510666312244dc30718a9223e1b88efc8ecf0d0c1a8835318921d9c625487b857e30d47ad80bb18a209a460945218276305c085813b056a454c29046ab989a3adc6294521857e30d43558c110276305c21288f90a42070c45f81af189a4364624842f10e2314a290c2bf186a1aac608805102b6109c2158c3d034e22fc0e5887b0a42313c108802f223a232a355c13b182e0afc61a82b5084a116c226805d035a043409088bf11f21aac629842f189221ec0e28c3d00760e842e8487b98a6313432288fe8d57113409d82b508b601740908c17021a06b445f82bf186a058435580b918251aae02e815b084e10ac22b844d00aa0204010803b18921aac2708c4d06f60d4447946ab8852109435581e890e3146c79142bf857e0a7c6208429053a21ea371c0c5182117460648c4a857f21c435f86e3032a109421585d1057e305c082901290e3065421288710a2b141428a8f2318a5220e1998c4e90e340bc764802d0052312460b833310e204ec622487b88560a5a43cc02f084e10ac040892490e70a7c4084871842a08246274863889a2432425c197108f14d487d8cd90b7914862908f22907f139c27485c8907b10042028bb2905310948cc48219b3a391c0d28cca902b005c00e80ae901f0ff42028bb0901b158c5ae480385b644e23cec1c30f391fbe25784751e163e4231fc6230c7d1f9e3038a1a8fbb02041e8805511351196300900c80af119402b47d9804e3dca3dcc5171fa11dce13d87728f3f00b43cf431f805a0c7a3b0c50f0ec10fce25683f28eab145c3dc46f5840e1d52289c57b0de90f2628983c88fa3072489342d584c20b523e7ca2902850d6e019835a8f9b08848704229845240521c8c08d07211f260468f168f87218c0a147c188f2386a3ddc46f1b911dce050916887c70f8c3b944bd8c164542195c4bd06551ee601683208f6f053c0a889a300da23f21e1c67b1e520f0a3d9c54103962c0c88d47a780a626a23d2c4c1097e3ac23cfc517208a054a3cec0510d6d09a613490e88f3714447264755846201ec88c470d91fa240c48088ff11e623dc19b8fa28e0f1c343838d630336068c6ab470d8e1a2a840d381af1b111c3669b8d35036a34ea383c19303321f9a2d0c5a112a20ff449a46db8a22438a30dc26321e5174608582be85070a0c36d817a86ef277c4f6862313d506361bb888a830b014c4344143828617440c24143828606143aa865f031a3f7c224861a831b050c8a382e30319186e1a3868c8287050c40a44db884e21e20c2c7b30286136c30d884b097604a426884270309186e17587b28adb1c343c787e889b71ecc407814305d605443cd435780c20d5a1cdc65f099e0c5c213812f1fcd063609784bb003e45820a1c143031a22240a787c3101e05443d2418d82860b2c27d84ff097606342248851073506360a1818d0f490e6e3328f47073506360a1818d12590e6e1a387c286ef188c43d41ff8c6611d4842417585f20bc44a441438596208427f8427003a13d4276801702ea050c26d861b0e0e132c25d8377228e1a2c84584dd0c4a02c41ee81ff10f204e47e98291064e15b41cd41ffa116003c00e81ff052202620ffc2f705960bcc27d801d03fe1eda1cdc39b0f3e1e9c0a5879c8f4f154c3dc814b0f4d1ee63118def017e342a3cfc14b0f3d0e6e3e687d10f9e0e6c3ec47b789fe13b48a386252116003c27d90bf10c2290c2d581731a9a1f7230dc61b0e0f05d426d90808c370d1c0ba45c790fa188c44944db89b60c4c3d18175104213ec27f84f509da186c2e38347029e2214447887b1116189434685b10c46392a30dc8510ba3053c41444db82ea050c410801d002e02c40a7809f08920c4c3d184ff09da21ec0298869012e1fbc312888b0c460b8468983011a0105d6501817487c31a2c7a4417587c205d43e3879702a21efc84587b90f2e0c4c00784ff09da005c1bb91470f6e01cc3dd8625063601843118cbe891705443df43e19042203c0c682f905e204a426882cb084e21e425f84c11312203424583e10c6644fc3c787930e6201e426d883f1f0620f226dc53f103a42b43d08e7910f5122e406888b10e23e0c44e43e1908e223c3d58873110618d415d83e10c4619ca1e2cdbf1b56083c6a543839b7236941078d44831b04a426882cb084e12ec0c2c2f910f105d6165842702ea132c25d818505f2200a0c2c175228e208427d84ff09ea13b43e087bb0f8e189431181850f6e1c1c2a68e470d12171c3e485b11c8906163e087c70976136c20986890f720e0c3e441758f66203c17c82f109160b2417884f5002e122c0c6882102ea0bd41e281848917186c43582f10596007c27f829b01de0bc4410817509160f161f783c4891720fc2e8888e878b0f140a887aa878b18cc24583c48c37007400b84550c35280e03687b28acb120484d44178c4622f21bbc313001e0c5400b84850aca105c1bb494981ee341a401c12910f11c3e7c485b10f1e1e447ab870f0ec6200a496c14b0f85238e6e18de9040e38b21bbc07106ed23766239079229122f63368f011eb1200e1f884790a9a0cdc401456586260c5424284170ac9226e13480b290770bc458643f388d60fca2e8c82109f6007427a8017007e0bd405085b70ba202cc0c78cf519f20a7c66e480f81ee)) (q (ReplayFast.packedGroup 6 0x1e1c14182628b6b29dc5f585b515fd29de2d991168eab13bc8558262815302a43aa4a2f83323642514ccbb1ade06c4713449d893a0b721c1c383145e08245144a2f945e35a2536cca3041232723f6cdbf0472338a0cdc19b14da446c3f68ddd0326365a3f6c1950fd9066e6b38d5f0366066c64a911b1a7929b65368cb5034e32aa536c1ad1fc928be1c182051aa928a66dc82031bbd07968cd8a2903ca37a2514d05d040a357a1eac315062e0f540a14a239ada288c514820504263522514cd59041a34fa511cd6d1b7a08548af41d583aa3a5a50cc08503f9284e0428dfc941b28346b08db10406374a506ca0d1b42083c6a04a0d841208146a84a059a6634d41028d389407280c6c082031b0d280e10782091af9226e44d8d16924b08d46c0478b924a1e2c6a849498cb207b41698e8c925b00cc0df8e8a924b44dc6a082071ac9226e3b382071a31220e7aa84a890f306cc6b2487180663a2a42fc20b1a411e2e89a8da08ecf347468d82111a291bb608881e88dc709fc52746ab8ba227f2348c4050bdd174614683070ba2191a33dcf391e79191e4b2814b029e22fc7ef8a108c571e247ef80ec8bd30ff483a45d1851a0a4450982f914320bac178803f0b66282432c8a070c7219ec3c8876304de285c64880971419170e2798ebc8a7f1d742f5452180a6285228dc40507f628ba282c03d163613ac75944a1880a217a238cf451921115e08282c8885303e473343f38c460fca213c2c72172046a20fc7370e621cd42ae84730fa60d44323438f9f3a3d142f44123890e048a131d1490f160e3a044c263009a0f44044440d8baa4442059c5d51f29022604480b287930f4420d437d8a1a06c4726437b8296236a1adcec10a7e11ac2388952857f444c681429d8a66110214cc315028620542e183da852f39a433542838a3a146c39d4227808e14cc11a90ee83b31bb46cc41c984be282a06fc23701bd00d60cf8034837b15ec7c2417b87a217fc82541218a86099c0c7410d837e442a06fc53502f500c61199100800b001460d80df0dd6001460d80df006600c4113907718a604346248c4d084a05ac09d81d3182e310c217864516a904360028c1b006214ac0e440df800a306c01880df188604340ea816a821b313444d8c3d182206dc0028c1b0062037c6218039044e1d9c0b58f05027605cc83b875b037a313c60b850518a6312461a85e3081a14cc070ce3d0aad037e60880051836116c22682b501be305c090810d03b23134070876711e507660028c1b0a3e00c40e4c039044e05ca018c4a3094210a4215803105ba0b9c14b41c788b611340914031885210ac14c8c41113630f401886e281c3109422b844d06f60df41d880408063226c61e8c45000a306c7828c4f042600e40ac86eb10f2313460985e30062310c0da80e1037e30d42998235053e0a0a070c89b187a31340da80051836467c3554031989e31140028c1b084a074c1ad80310d92314c60b8c490cd224b206fc4250856116c226803d024603b2018c033084a10ac08b80ec800b109421582bf1886107c0028031182d00160028c130a4202fc61e40358a663cd2002c00518a6107c2148425038e18aa002c1c9040200a42e88c4d0a1a05a4361872f0d723ab420f82bf1886001462480df186a00d40ec80e0806b174462685330332107c01a86c30e5e1ae47568425187a3cd460981c706620d0c1b380d10bce312a0e3c4ef10f103862e88c4d0a6606640708c131e6a226c61e40e1883e00d42e88c4d084a013403a834306ce034462585e11105037e213842b083e00d40ad80510042023c0e440d18a1a06642998556800b072410080290ba2313428681690d821bdc35f86a30d723ab420f82bf188610a4215842f07920d0c0708191038e30d406f800501a23dd4620829d052d174620f81c904020afc621842503be4364624802d0a2e174460b887118a610bc0b486c10dee1a441e4834301c301dc08280e08ba3107c21282bf124a310a28ac4a31f79107e20f85211879107e60885d11822107c05d8c12883f30445018767189a14542fd834312920f4420f45159822280c3b380bb0a2a304a501cc11035202ec6098949140631345028515131317ec8064515989a304401281a90a2a1ae475682bf188626246284a05839208045024a038352009428a80bb18261b0c39786b91d5a143487f8c510fba30d4299873d04f6155a4a4c94914063042502c39307621e7c6244a03818a30f24c4c951186a09943e84951846e30524a4c2bf1886125c226830d1e9d14560e482010a2a39323b3c4250ecd24962158031822e00c23ecc3510fb107260e48521857e0c0c62141c9884a07243148c52839330f415f8c43124a084462781c90356064c0d48c4d0a4230d20e4c1c9084a0ccc62482bf188603bc2128a0f027610bc60b492d885e2d5a492ca4f084a24365268623148d07260e48c4d035631141078425057e243462141c9988a083c15f8c43084a072461a8193121b03bc4fe41c9988a083c15f8c43039227f40d4852198220ab488d42bf857e30d444d8521187a056c4868c13018a21e4608490d8176030c6088c4b10f700bc02881cb223d148644d8c3d034e1484622820f057e30d40ad82b502c221ec11589fd121a07a243dc89b187a0afc61a815b10f63044486c879017e304a43dcc4d1136) (ReplayFast.packedGroup 6 0x8d46e18de9217608641818a930ba103de07b8133883a388c09983f1179904ce1fe8b8f17f903de17a80f71f4e04cc354886710d22f342f78f0315a637a424486988d531abc3548bfc8d5f2e3c354c6a907fa388a354c0f702663e9c17a82f91f7e00fc210900d091238bc0ba85b3111a2bcc7818de90d330c0c08f4521985224ba24ccbd300a63012207cb7b00a62e42058c0bf018a340c8a58cba814f029c29080b109763f7c7ed901b08fe103c357828b18fa0c3a207cf711fb611fc7e38e1f08d212ec80d8fdf136e1a643c18659081e0a2c6f4830f056a1c4c03b8c5d19763f540db8968881f126470f40b1814e148435480b105160dde6f4830f144a0b1c06580bf018a388c6818cbb009a020435840b1814e1484354828b1bd2032c05f80c51c46340c65d804d010200bc058840f06ee3e7a354c9a105f6062e51282c31e820c3c148829303160cee6338a148317062c7e38e1f0f7a1aa20c5c0fb18e231d42448069067639b40c58871208d029e29080a70ef60cd47ef82f70d5f02d4681814b115e1aba3bdc3351fbe3dc47a18fc71c3e0bdc24cc8b1016a340c05f8de905260c0c03b8e07021e32ea053c521014e289405388b313d60bcc4d782bb216a381a196c98f13b202d44dd416592d626bc4c791091ec5029e1bb80a70f7a0bdc2418d031e96455419686a91c3d029e1bb877b024e27245e78c03110e222417b849915de05940538291152927261bb87bd80a62cea354cbcf17da0c6c5df4499816a340c241c09d15590dde3df87bd06ee1e8c24184bf22e603a4783812b025a24a4354849886ef0ddc55149bb8142340a4dbc9d31392278a3c1c9b713751dee5cf8053174d1abe470805311d11a664eb89e7063627322f7cbcd04f62b522ecc9e904f6263a0ecc22f046208cc0ec45218a42176434c8fdf13da26f44f489cf15922b6c53f878313d61d8c1fe85ee8d3317642908fdf13de27b44de89e915921dec7848f7d13d5176629085d91fbe0bcc59d805317fa2e9c6018b910d321dec35782f71f1a027457745d98a423f7c59d8053180a2ff45d38c030d3216343bd8e2d1e12286c797830f05862e42290c5d915c214844de89e915921e0c3b189ed14fe2b6c4e789e907fa409c2f7c2f7131e09ec6f485ef15c7153c2e84ae18bb214845124adb8b5227d47164a25944a014c8134a25829624d2290c7891ee23f6c2298acb1c5a16a45d48f79144a0c9c2928520944b16a45d4832714490fc620e8bc907e2388a569c4211762100c71148b1915a22c418d88aa95a32ebc20d8e229137226c4f34acf817e340a290ce2700ee15c45148520944b436c71345d98bb22b2c7168acf1bd216a43c483271ee23f1c5d480771c4e32ec2b890db1faa06dc0298a24959f16a43c48327236217447b88ba900ee28a2565c7891ee23f1c70f8a7b064e2b2c03b8acd9bd2031465d4a7b959a2b4453d831b159e2f0a568c93702962742567c59314f60c6c0a24acd959a293c55c8591206d2b362c6858f11a2052c4be4acb8ba21e241938f71158b01dc2b78221145117662ec9071209e417c50d8de9061e2b1417790511dee1e343c98f010d6a2b2405f8f8c959327b434c89ce958b417c17d82c10502227a2ecce2d13ea41c482f85d91bd20a142e88303155a16cc71782211527381c6b79047035a1e7465d45d9819602fc2ec8e231a0640347174a7f93d216344e749f593ea2ffc84a8bd093eb2b14549858d14fd226e4fa89f8875f45241d785ac90bf13ac770476791361d9c101885e958f0e246fe4ac58b1e164c5e64abb90e23a2c01e811a8927120c3ad8b3709252ae655c895b0b2624da55cc58f0b2224ea3b2c58d167117b63c786e10ec916c62f68aaf0b622aa22f6c5b30b6e2d222cfc6530caa2eb21f2c5b707ca0284857456d8a9a11e420186330b3e15b419b85ed1eae02ec1ac49f593f627d44eb882b13992ade18283071ba52a8e3148e308eff400c72f41d99c5e0764681471f8c661dfc38f8d24943f07b45b78177143d1fa63228de08ebb0fa42f6c54d0bd910d6237862308691c2e1f8854d08b117b62d885ed0eba1c2c78487e882eb13440ba4a9f8a6a431a206c507081920d62ed8a9e88b7125c41a405788b6015a550c1a51f010df6012837c837b17cc0de4761804e1d821d0c03b07411c5612b87148f83023c2d4474f89121d3a325c4030f8110ce014843288bf069432540f588be03d22bfc4cd0afd2a7e11f910e816714b40594a8f8782090442347878eb623720c1c315062e1e1a081c10303060aca53dca7b151e293a281c6011c450dfe1bf8502953b10945ca8ea8945b2b545bd817714590f5e1eb814295373a9c2d245838912160a4dcc25903c126de4db831b137114fe762899a878f0fc42d883c70a7d07d678781f48ad714742b544359e1a10d24e4c31b13912a5e6758f1b1b452a2e1d383b309510a6618b82988fab1f5448b487390e6339a544c1ad1aa52a166bb8b0a950704cc0558020950316dc1f2907f1f2129f6201856d1eae11f40308f3e88b30cdc22c42798a9e09e253cc75f192129de53c8a7717be16cc56e4a7b951e16445f94a7996022fd253bc5b70b622b92383ce03042235822cfc5b10785116613d84588613100c184419b83361c1a2cec59d0b3d1e1e1ed8142872301dc65a42838722200a131c4b708fe))))) (q (q (q (ReplayFast.packedGroup 6 0x324143ce2d1c4e141c6f485e30072020404c821d1b8615d41278d990fba38bc30990ff0a5a08cc20e8743077e1562127c22f0a66155c39786cc83ab37a40ea8cba8383428c21040659bd232ec71680571bd232ec06484d31976093c1b6835f06860e8470f80270072262471780651b3207047e14065808a2544365869b00c9093e064851f0072108420c89890ba60efc7178573049e36640e08eb2849f254466c8a9e804732ec05380232111075621084192142032605d8d0280af032471140239ade32ec71680570416370c0118a29032e06b46cc8e07048e1f42011ce2d1ade015c1058dc3010a08046828e2f0a2232ec26980230686075471190eb006e00ec6948e1f049e389c21981da849f43ac01d8e1f068602146828e2f0c1e0d7c20e83bf049e1f2489583db05d63d2a127c573045a092c1238d031b32212c87d87b90d8d07561058dc304020f740ea80bd1a0507560428d051daa092c2c48fcf14d5008e716851109a6008c71190eb084200dc01d8d291c3e10cc1ae4023810a34140118e1f007643aa011c1d51c5e38b42eb83dd072e1d845108bb30df2184434e90eb004600dc69440579ade144465d84d3050e388c02b86db06d21ae436183a100761cb4349872f1c4e43ac6e1824f06860fc2127c5751c46134c7bb8421083238c42e98601077e397471784af0cce14b40ed85550b7211cc321905280af35bc65d8c7118ea06445148197035a183c6cc8e07083a10842a0903100ae0ce423382b1049e28da1b4ce1f1c46144465d84d302a61b04361869b0e5e0d74210834306d2024c01b89fd1a52008c71383f183b638bc23283f083b7175487e4023838a076c6cc8e07008a008a1b4ccbb0172340c04085d1013101960a8806486bb174c30786011c4e38bc1a890fc850f35bc65d8c7118ea0f742f78e1f0076186c0c88a29032e06b4372851d06d20d746cc8e07229a150402b8875056215a451b83cd050e30ba30dc03b0a2232ec36d86c30d260b2e1fd840521d60b2c2cb45ef9ade144465d80251fc61d822ecc231045e340c6cc81bf04d1169e100875a8a73149411183e68a43080467944d78bea4032246c4650f3a340c6cc81990a7a1ae40a94483840246921e7c34b06390f26019804d2142075c03a42cb8aea370a0f9c2010b51062e7118e2d0c320e5c0c541d98a463eaa0eac353069a389c0c5c6e51c3d04862d3858103c902c665d8d6f1452065c28c848d1b3102b61a181dd03860d9c7138d991c46178406840a7815a3f7c25d80a70316076426b807719760f3c05884831bd207544fe81210452079409784bb100207ca0eac1a9036606dc6b78e0703aa389a090ce2d1bd208b416589fd07920482241c4830c1a1dd2241c0b11fbe12ec26b8077197638b42418521049e3662290c197034a35bc3e68e26890732ec4fe84831b86082c6b78e971d12389c7ea8a270b262882241c9fd045a174c123824b049a36646818e2f0ae643ec42386c707821aec711860f1c4e124470f8e891a1235ba058c28701610f3e056818b014e07641e78482865b31c463a832d11c5120e7ef84bb09ae01dc65d900f14d60fc605c8d02879f029c056818b03b20a44058cde90976135c05841d99fbe07642d48e2d05d62b2a0ecc1d91bd23dc405841d99fbe3dc456285d0831702b40ec818a879308446b7803903e504867168de91b86238c0f786d30d7a04846b78f8b007232ec04c80bb06ef020468141218db604820ecc29303b10cb60428124857f36642b98846831702b40c581d98e260c3a0c5c0a7031602b207bc1cf03a203da0c5c2eb1fbe3dc414687891f8e387c2d48a7b1c59059629088aa815b02b417580a6809714e4025817c806b00d46cc40ad814e02b4174816506ee0b9c4c78de903b2370c13b896b04e6260c196812f05b631d419380bf019620a468183cf1c4505961458293079205940c583c902ca120c68191131b3228b40298a1502ee103a0b2c2e712d626bc0b281771976366405c82be8793263c080cad500a62bba056c0a705d22b6c056905f020237a451285d882030a342e882ed05ce2ab483890510b6605dc717881b1b3102b656d8fd7064e02b46f485d90bde0cec029828117f902b656d8fd7064e17440568d0305ce0c0c8898221208d02b605684210182388a056c2e7155a0c0c0348295030e17442418d9902ee26ba053c0ad014e04a40808fdb0eea12ec7ef8f6f08aa11fc20881411cea00dc7cf8cbb20f60954844410182020bd40534239817e37a2099c2010131040605680a705e20402090cf8b197504060908de9007e07646e181010d2e186c3098e2f1db20f22080cd03020239d2090c2910526048450591131b8636645568a1f2182296a090cc7118ea340c73a8455007e28dc6cc823b026504060808239046a38bc0908d98879308dc6cc40f79faa389a056c0a718e204a407b8fdb0eea12ec22a847f090a05040a4803701022b441e48099015a15fc1f882f1007e0c9c889913c87e3161c7e040f781ee029a099c7571b8503de09980f705e20bd417c83f11c4616843548b6107fa2e7c2f78b7b15aa1a6478a46a981ee0fc471185a105f20bd441d8ba518022bb477b80cb0d330304063878f1bd2340c65d86e1014a00bc04c8aab0ba10fc65ad82f902520bc45b0803f0b6638bc1e88d03029204040908d990476) (q (ReplayFast.packedGroup 6 0x3a3c08b802a80cb000c3758acc80b3013403a404b8aea08bc80286cc800737a40018106808f15d474286f480470d7471140039c5a37a46b782110a222b3400083930762387c01680031c4e178c0d5879b01521b0c21686930e5e137c2cd85550c462a8a001cd6f005a38b46f482110a2231bc639854b10f636640c9879b0f3e02a435c86c308da3ab43678693207a38bc0238dc3045608bc4fe91190096077c00180231c0d011e1ee805d18de31cc04280891a0608d40238f35009605e429b83590df618f415282d51c0100d61da800080633f542e78e3d03b5008e2ba850f0d721b043618ead0d9e1bdc3498179223207bc190859905460a8403e807f0966195424a4001814e008c0008225006200bc04c8081006a388c0608d02806b0004018802f00690006782803100b2388c6f4802f00020264040835c800300c402c8e231ade37a40178201043e023c6e180651c4e179c0d580ad068601ec70f83130666148c3d2800101763662000c1ab045e000205dc15b00a239bc8b381408003143429980d10e861d1475686bb02fa000472640ad83560f2c70f834b00f5019610f8dc30402434470f80651c5e17c405681911a1902b60ea834321a201ec70f4065805e31c463a806506860d8c1b9807b0322069c0c98e071b3240d408a846680f70fec3cf4065805e01940c8819300ea01446cc406582ae1ae475686cf0aee1b146cc8d030396452a02ccd6f1bd200bc26980591db6370c0328e2f0bea16a202cc4d300b2389c0d583dd0b16080410f8dc300ca38bc2fa900d0842340c1a18367046201ec70f8157063e1e7c35c84ab1a221b3c39a81f10e0a15e41cf406580b2389c28681ab00ca0d0c1b390ff1c3e1d1435d815680cb08cc02c8e270bba06ac20c83cb077e387c72d86e902ad01663028b1880633c1401840578782211a01ac2250c1a1f0404c40319ade015c713850d145200d47118cbb006208946388c7500b20de401d85230f4a3e5c2be85aa80b30d4c26981d503b2203c2fb8e1f1c5e14b42ab87450de20fec2e740578fce00c201ac0310c1a286a018cf05197637a402b8cbb1bd235bc0d4802509a600c4713850d006a0d0c0b3850d03521b0c39780bb21fe340c26b8e2e806b35bc2868cbb1bd206a421085f51c5e076470f8fd521fe1d0c3a28ead0d76054c05d820103ca340c28489511b3100c66b78de90a3218140188201024100c61d08e1f0a2e134c302842106860f740d4858b21c60c7c3cf86b90956344475686cf0e6a02ec3828d03073e135c1c28e2f006225446e18d9904b630e2011c0a7004600d46da802f21d6370c71684d318e231d46b7820b00ca016471180ad1c4e17840d781991c0e36640ad879d1a1e014430883d5022e39bc06c808f149502b62698d6f00b2388c0c8802f21d6370c105851121a2387c0168397015a0d0c18e86f70ea60b2a056d0d11c3e0e5c01790eb1b8615d40ea914b0ba617f46818597179638ba02cc191005e31c463a80591c4e06bc0cc8e071b3204546878051023201d41e683610562119a032ce2d005e43ac6e1820b0a22134c0328e230382389c2f080cf068602b428d86110f3a366406887450e820b2a056c0651c4600bc8758dc304160d0c06e8e1f0a2202b43a286bb1d91033e7138e231c5a00bc8758dc30aea3fe40ea828f0c22452c3ce81b71a05019601790eb1b86082c288857500b2389c032834306ce387c24681531c5e1b0c39781da80cb0164713802f21d6370c21086011c5e14b4032914b00ea340c02884411b31019601790eb1b86070c1478d99013211041bb40598c1e2c6201ac0231c5a029c2698de900b200d4032810680570c740158d2880cb06440178c7118ea157c6e180651c4e067c0da8d991c0e014408a807506c20dbc35940658aea0dc444784210832452c02885d30bf60efc6818d991c5e1bd42188a9e806b38b46f484d3006a388c2f2802f0abe370c471857500ca0d0c0678e270c32141c127851b037e3662067ce231bd238b486881d71c3e146c1cb86150bb20fbc50085c51455019626980351c46075430c818b03ae100451040359bd200bc2af88e3006a0d0c1b88287159d00d6017855f1b8637a4716842108320efc1e48d0300ca1bd471386130da617042e2868f021a00d2032c5d303ae448c44785fb043a0144717913d057d01666f4802318e231d46b780650322069c0d581931c0e389c6cc8051223640d415780591df901967168de91ade008c0538065019e08e21aec0c31a0508e66f481078196388a06ec3970f3d033e1a182110a2231bc63983dd06ce0dc470f8e27005a054c18f85e30d7e1b0c2358d110d461a4c39787330e6e155c2ad873109c614bc29885950c7a309c4628107019e0372032ce2d1bd235bc10880651c46070430c81d587f620f20e0d0d11c3e0e5c200879e80cb134c21084191c5a00bc6f48d6f077e01940e082391a0501962e9821121a217ec70f8e2f02a615cc35c872d153e366402890688047008c01c80650442075419cc1911d15075665d8e2d0f9a389c110803921d602646e180810aea340c0ea8ea51b3208ec248829d8eb6387a0eac9fd037606de14e8d9882e302f47114065804600e465d80a71bd201940c881b702e2389a032c03900ca080476d88e28193080476140659bd232ec269806500ae37a465d81d50686) (ReplayFast.packedGroup 6 0x15ec2fb82570e420be441f85a4805300a40638e22805b00940118003049a30e2014c035004b008c00180011c5a0094713802d1ade08840148cf3197500a60168d6f04420e4c0188d990052012c71140298052370c1c983b11c3e1f6411d80491a05012e55087450de2173c14e404984ae180438a82f9203100c612981bb04d2340c05e8503052900b60148dc30aea0e4c105802d19761e746cc81990f3a366429980291b86082c2ba85070882340c12b804d211a0f4471185e10b2e1d4435e8ec8805b141c1c9837d0d821b0c37b86930b9e165c70f85e10762388a012c023000600040128d991c5a1f340168303152500b63e68d6f0052370c105853b0bfa00b4681853d0d721b6c0a98cbb1c3e07741b5856a805b00b471180c719760774355402d84ae1f346b7853b0bfa0e4c1d883d11c3e172c3cf84e9216d00a61268585008d009601180030bfa000412981c5012e0a52011c003000238bc01180250a7232ec0148e27005a36640d2852d19760e4c1da83b91c46387c7ea85db0a1603842e7402d8006008c01281bb045100a60018023028e00960118e2f000235bc0128e27005236641da83b90056388c70f86f70bb60d2c3a480d0805714341c983b50772388c70f802d079d00a671780251c4e14b46b7850d0046000c00083930052370c1da83b91c46387c2ed802d06960c7437786f70e5a1d2441a85571a06012451440298056008a012cd6f004a008c717800300020e4c30385190da23664014913d076a0ee41dd8e231c3e012c65d845d03ba18bc1818295208e095468183c109ba00c2025c517005a065c022834d1eda43da018ca35080a28ca015c003048e30e2014c0030046181c01285811e31009601182250005008e00180011c5a008c10080250052370c105919680531304100808518e231d41248124804b008c1008e2f1c5a000c0008393197600940148dc300721f3471385070baa00ac19c803080571f347138e89076206ec7118d9906a6117a014ccbb1c5a15cc001800107263a546cc802b1c4e141c2ea81a5006231c463a8028805743840014025997635bc02580251b3100a61d880291c462a3c68140259c5e065c71680230416370c0128511040200ac8208d028057000c0008c7518e200a412587c900562022014c24b010a00a2015c24b0055012e71680231ade082c6e180850a2232ec1008e2f000600041c98c7118ea091c0258e27145200a4018ccbb0062387a025c023040238b41058dc3010a000c12381fb09e213a427081c51a0615a4307817080530edc09240239c5e38b42b9800300020e4c0118e270a5a1754206874d0ea21b3c3968e8f0052012c65d805100ae370c89e86c50b7a340c1df804d04aa423202bc1cf07320864294852b1c62387c3568c3b1a51014601981cf18e231d474a80511b861b14681844b04a2331c03a910901f612242a2404b805238bc0008393081a1d4474787470e9a3ab40018c7118ea173c70f804b1b320694550873d21f6388c116913d1a060e941d682191006282a025c0030376088474440299c5e00041c9840d0ea21af43a686cf1d5a000c6b7837d197600a46e186c51a0601246cc81990aed012612881c3009a42342df914a805300041c9840d0ea21af46b7837d19761d1c3a68ead0baa05740248d99033203443cd90fb02a60d0c0148d031c3e0214694804d06263c0c7d040499ade0df465d80030386091c776804784363ff2011c0230f9a000a011ce2d1c5e000c0008023197607746b785110ae60e4c0238dc30092340c36286d50d2640ec2cb8e230ba6316a024c511009a452c447834306d6388c70f903b005a1bcc18e40479ade14442b9839318e231d410d808509820494116824b048e340c6cc8535008e388c2eb903b078215643a6404783ba183c62d40239ade144471780030046370c0238d99227a01140cb8535130e05f2023c0250a22138468186c50da61af40b440238a22000c000839318e231d410d80231b32065c87186b90d863ab4349910521f640ec1168d031c4600ae3e48a0b0766200a011c0030436071412389fd224a06b41568e06800708e401a80491c4638b40328e270a0e37a42f18003159a00041c98023005636640cf8533008e08044718c2106b9011e061804b1a063aac6e1402b9c5a37a40df82690a86340c885825d1b86238c023402380ca01247118de91c5a389c2f18003159a0004717857300460804471892d1b32067c11b80571a06130412f832c804738b47178573009201947118de91c4e178c566800300020e4c011840d0e9a1cb40158d99033e2a7c1f580b2805701347178033072606fc03a8cc7068600ac3648e1e809301940018acd000238b4713839307660ec41d3804900fa080403f88e280fb141c6f485e3072601f46cc819f0a66012c6e1821d00ff0984864407d837e150c133910a8093387c7168e270a0e37a42f1803318de31cc71786130ae601f46cc80490402238c196807f03a63a2a03fc0851c5e37a46cc82371c4e067c6388c751c0e097c6818227108e200c86683bf03fa0ea47f488dd0d4d012611b819f02aa14b42b983110a0e178c059840d069e0d143a687511d5a1cb4272874701be05f42dd86370cae15540248ee71f0d01f60198e2d1bd201440df807500e20d0c015807b84023a2a015c507016610340da87511c0e))) (q (q (ReplayFast.packedGroup 6 0x3f5c5bf8b99095a39941769011045108b610f82ed056a053c45c89fb1fae18e44fb809713ca439c4ea84ab04530fec3204227829e22e210fc3030452044415a82c91fae025c10f822704622872113cf2f0f1e1cc4116896e843f0ad410f8227046312bc31991850c820fec0a789aa843f0ad4118821f046f18a415a821d04ee439c119c3051bf508c623a8231073a3be47f64231843a3eb44cf422f829e22ea114c111056a0b247eb8228845b18d44628a0e8453025c1768f530452053c4fc4229947e18d433983fb029e275a113c14f1361088e23a8e650a9e13547798444843f053c4c8421d81e617b4797421b936a014c5c04219902a1f3a105c439142a2d8c2a88b3083fb18d440241f993e627ec78a82ef132507c615c88c483df16dc83541df8a9e0ae470941dd837e381a0edc58d071d07668668e0683af299c53285bf14c5067e227819e83a712c437e41cb87162b1a0dfc301156d01460df8050838b03ac78841c3880611620e0c0a1150106de5018a04836b09ec47541ab8a86185a0d3c14f12f1062e093906e8313049c04e818920dd061e3c284012065055e25784a11ddd03fe0f682711aba36840ca8d7c81d7055c07f830109a60b947a182f90c52062c2d48187149e243407590971c91061e17280ff031616a4180877507ba055c7a182f91ee23f7c0c381a70b2606ac0ccc14b033106ae31490e702763f1c7c5830b116238d20d3c1870602055c0c58f710eea0f747a182f91fbe24fc87389e5139627cc2c882ce830f0c041728157031603fc2d48f430c520be47ef9039030e064c0a58ab91c91067e22681251e62271a0c9cb390c462cfa0c3c0ff0602055c17c818b1e8618a4873818713a1062e0ab8f430c520c0417c82e5066a0bdc05a818b149e28f44868d13013a21920c5c15706021dd41ee8f431ee23f7c0c9818b1202164c0ccc8ff11e618ec47c418b8326055c19a82f906023d0c7b880ff0296062a0c9c15705f20c047ef80ff20c9062e4d2899f133a266429f847d096201841ef41899d763e320abc3010f120c047ef818902ae03fc1728b3f149a164c47f901f06023f6c22a82e51ee20bc40038e75217e0bd425d80ff060204ec53582cd203616a20c4cb6902af0c047ef818902ae0c04269818b129e2fec7b88053147e2eec31489e700c2001c665418b831203fc180862916da188c7b882e5120604ec7c5865c8313055c16f818b05ca062442084b50ca63ad43368593121906261728a4f031225320c5c15709a6014c0ab84b105be3bec1728a4f134e0626178817d007e09cc836415781fe2d0c07f8b3906020b7c0ab84bb1fb61374226845520ca39d42bf86511f0e1e3478080cf1681059e208877482af03fc83283011fb6115417280ff1cea0bd453540ff860212e47a484b90602137420482e52116398407f815711fa240447f83010f1218a40b3418784fe0bfc6fd416791e6232c47b88f90a9a09fc38586231c8e37ec46d82890add055e17c830105ca055c0b3814b1fb611a44cc899d12da25d4030827f2219059e17c902282af0be408bc14b134503fe25c830109ba102417282e32116398408b88fd01fe055c0c4411789720c0426e84091cc2052c08b8187134a062c0b389a8831727744fd8a7d1395061e08b8301030e0bf417f803f04f632ac0878ddc822f422c0a589a321160c043c483650c520bc40c382fd05fe045c8b78b628313258c491895b12621c3c4a140d1896603420c3c413000d01268a790f9009105fe06e895e8177163c2c989d0814719dc33c86530cb218e45b94007800e005c0514007814602ec0038015009a01920becc87120105e62a68a9082e3018437f416f914a014c47a41699176014c49e41678ca6052c4cc856d1339055e479890311ee051e329856c81ff25644b088d712be250407f814682ab121c7e64153890e3ee20a3c58f078d048632c82d28233052c4af4117996603146ed41159e02033a086c4030a9a018434a8f26820f131439340ff84fe235a07bc5711c210386070895881d71f8c4c240e1916a014c49b40df93e6014c5eb40dd9276014c45c40d98f4e2d0a068c4b51671033e25980ea818f017c031892e80e30b0c03840c389ce13c42d540bf904e053c3d840bd862a0c5c1eb40bb80224002059c0851e5900ae048802a805b00b454b403196ba0aec47d400394e200c4001404f809e1dc202bc057107102c60b68e8b09d24092056cdb11c06082c6b040a98806203a053c1870312004461540898d063c7c798407f818e328a03ec2071b6101d610081f880cb3dfc73a405780ae338c1178cda80af08c44924051806630da025cfdb08fe18a2024c0ff0565011622884530a92196a01acfdf1ee201da018c0c514dd00b63f68233046233fa015cf031f8900a61088e24804b02fc67e402389820492001c0b919d500060018023004a00a429c82230a4a32ec8708e27000206440d2816f1b32001c35b40018006009401480010a7232ec1c983b90f9a08a470f8e270376073407b850b004e173c6cc8e070dde1bdc37c80450a6605fa014c023000600940008d6f005206440158cbb0f3a36640cc8d0d1c4d00ae6b7857b0bee01740cb8a290162366429d84e11cc63faa014c0250046000c0008029197600b46e1879d1b3235bc11280311a06144c713853300563d9c5dc4031844a) (ReplayFast.packedGroup 6 0x226c51f823700a60ae41ca8b38816f13bc0ac815d016d031e0808a4309a60b944288f430d123dc41148327006a3f1c2b780e103be031c12d425388fe16b439d83dd069108c631c891f11be08c448b423384663c1a118c27b0b1a06463af85b31921017e0c882b700be0e42114c1010ba20c3a0bec23102fa067682a8b5c82fb05f425f823105ca08a404b8129011e0504175809305f200fc0ce902b0252134425f84db16c22cec41383e522ce01940558b46833b0544816819d095e11d412b8902845308a44d082310452052c04b824a845305441188228849b2da45878f2f16d505f60be8231012e0934175825316ba158c58e8b0b11f640245b04253a0aa0d6c129827582a20672129c25d1f62094c589815104af194c843905284a7415c0a88fad11f10936118817d012e0b2c11c4223857a0ae4477417d82fa1744148823105f2025c1118239a122092a111c097062e093a0bec23105ca040418782ed05ee0be4343809702fa092c1298b5d0c52158c15d829d1bb505f61278223047205f41264253881e26ba118c23105aa09d404b825316ba01b412b425384a601b4127425385aa025c03682cf00da094a16ac09719ed09d613a8b5d05f22684160c053106d09d617c824f05f204041728231051a0c3c34382d5012e088c1674239829e26ca111c4750446097420284d50e6a3c041288655029e439c13a899a84630b541188285047208c42e882e50202025c18582c116ba0acc3148563060e3872160c2f902020b9404b830b046217440a7830705810c5e23a825d0446101426a87370e623494188423185ca040411882f705ea025c169830b049e0b3c129c25d04a50c460a7899484ab053c8734253829e09544d4423185ca040416a8097061608c411cc06d05f508c6314830f05f21a1c1298231056608e44068dda861745cc2fc8f07215642a4119425384a60be41274253861e0be4343862906162c3473282531bb6053c15f896686170be4314814f21ce2594696898c85ab025c7eb82eb05da0b2c169c25716b90b2e16582cf829e269a165c25d029e26a432982551362274c4f1863907f61fda12ac65308ea0952160c62921ce387415fc99505722692159cdff16b90ac64fd89cb13e6264c18489f6855f03ac18742ad8c46214a152c99b13022672151c06716290a8618a831702862054394429da00e2d6a14ccd751c2606b4662428f8b663ffc7a28f9c850f1d3c2b7428188de3eb413882b90a9e2c320edc5b307fa076a13bccfb19be065466a42718c66188c3b54269893227ba133d0a500c9097625684ab1671096e49c894b125e15443ca4253850209ec4ff4223971e2cf2080c111020106764b1895f124625548c1893a8203088c08041178cb2094a080c101022e0b044b28101022e0b0416188c2822f044408081170592112408cc965029e2842080c101022e06744fb81190892053c601419d820206744d34253895a45fa0cec101033a0b0c04b8252833b04040ce4253829e052c06e419d8322053c16481170892025c11641018202045c14882e5012e094c12d82c3203e09744d0868b0f120bbc0ce425d80a6419212dc25303220b242248b5d0892095e3de89a084a7094c16181510451094e0c882c9049e12bc32a8475029e094c4d482558c6645fc4cd42538d0e0bdc14c819d22e61e8c78390ab125208ce07483290465067631491071bf609dc4c6410184aa045c1488101012e064408282c902a2094c7b7868b00ee1e2431484c323120ab46fd8ccb033a367212ac1170202095425d900f1ede1124345908b123224543ea89210f12245c19b85530c92246a12ac101012e0944129cba7137a014c5cf4117822e01b417890b484470bc403682c8822f045c11182c3203d08b64f6805317a1045e111822d022e408416082c31192256c140854f09a60374209893100ee15bc0318252822f0954116822305820ad408b8f430b5a095c1ee847d0296268c4d4854f050218cc327864d133a1634204899a822f095411182c1022e095e0a58964822f040412a8257022e19540a591071ea21db4780899f096619ac2c680971335095e0a5899684ab08b411184d30586025c0b7422d845a0544848422d84460b0c47d822d0445089e11389548447044411182c884a733141868ca684470b9411191730f463c1c07490ab2152149c04b80931f5608ce0988e6e8447088c11987f916b908ce11183030c521fe41638a1116b6158c140823284470b1c59182b504a62c345038223161d094e12782b5049b18d40a78b23220e09344d14251829e265a111c4050445093e0a789a4849b1014320423984ee0a04576423789a625c451d805314610406173810082d305a44b04101820204443fc82c8843f2cd45b38b4310562daa10ecb4f16da2ad45b387731685040617582e905ce0bb411b84c1097e087c08882b5020227ac4f789ed1f5a277a080cb5f020208c424c821d0471092e4a988b300a624d211ccb911f5a2e1a11bc21f02220bb41738303012e0b441188457047222cc4c789ef13da26bc7eb82368473036c15a81010496036c15a82c91fae2d7c080821d04722e42125cc0712ae2e4c6028fd70c6a2e8c5f791210dbd08e68158053202e2ce2118c33b12d5087e17482eb02a2087c116c2c30453053c452421f843e041485a421f843e0ad41168911012e)) (q (ReplayFast.packedGroup 6 0x17601a82f1012e016417384af00ba017e0a78151115a22ec8c088a880bb00d4178805d012e0b9402f810105de0a4418782a101f61224034811f029e023c3d88f0280bf2e3c5e6814f13a1017601a82f1012e01741168151044e174c02c803505ce0bc404b805d045a11d47a0825d080a13543998f09029e07e44e0405d812e174c172810100ba108402c868d061e08a4146854f0ade02a471c405d812e174c01a82e502020bc402c868d061e08a4173826f051a153c02e805f08fa0af470984f7209e386432a858d18ba275c0a78bd280bf092c2d0847521aa1ccc7848f7d045d017617880fb09123d0408f80d101b60174134856319a61d94429405d8a9e11d420290d5184e1ce459c87630b1a1a4202cc2f3006b04040be8a4300ba2c3401a809705f20bd402c8b99157e2df45cd82eb04f616cc1fe858d0bd63d140514059820205f452182e50976023c02e8035012e0bd409481410126016402f80db05f22c3407280b716ee46445bf9143171502de05b863319a62dd459c8abd0a9a100c2c685b3071d02de5bc8b8110562e3202fc10102fa290c25d805d006a025c17a82f9161a3ea402f8ac116fe2e7480883e51705017e17c805f160a2604583405f97022b0c3b98b8480b3016442288431e26243a02ccb0d00be016448280e51222241c415890a80bf0be425d8fa9016e242448889071302244a01ac05d006a052c4ca403580ba2c4402e8b0f02fa01740808a43161a00d4269809704360364049832f01f2334c06d805f068e1ed207ccb3900a626b202fd0df01f2017a06cc8a700a6241a02fc1c5102239ba01ac10114862c3417288511e861a244878f7104520c9c01a89050a9e15bc391405d81b22da4080817d1486017404b82f509760b9404980d902ea0414094814101b6023c31a82bb08fa017c0a9800701ca3f1c5998061021a32b45eb831b17e5054e31a84bb05ea0be404b8101148612147d484d921ea06440a9803f07ca2f942da810104f61c7c2e88dd882a72f5c56c827b0b66054a0c8cc0d15fe09ec2da815282eb05d444b88991e26257a0bac2f90c6a05d402c895b11d6258c498893b036a17a20bac4bb1f5202dc475896312860f9449d40d985ca05f425d805d0252050406d809305ea0be404b808f0202290c06c81050382064400380e51f8e017c0ef821d007e05d47978bc103ea2fc20bac58d07fa05d210ecbb510da2f544378ad700c2100c032827b1dbe026c34f41df978e2f6c6058afd17f2018413d831b060e32920c8c1c109760bd417c80970202290c2428fa905d613642cf83dd03be18e410e819115ea0f945f14191896a18e42c687d715be09ec0c8421d812e2cfa0efcbdb18162bf43b98be883830b9425d81290282036c0498097011e040452186350576405c0e080e516a6036c80b810d165503968a385ad0eaa0394133841a83830b9425d81290282036c31a82bb202e0bd417c80970202290c7b884851f52136487a821d03be087c5a481c1155d087e25d82f505f204a404b81011486132c4c0858d043e2a742d88e14843f29dc56e8e1504f608946ec41df967a2a9c2d8827b02a70c1c6ec40d982fa017404982f505f2025c0808a4301b2054c02c892f12b223a44b08939080616340bac27b0b6618e453c415389763ea405b894112b223a43b9893881b30b940be84bb00ba04a40a080db01260bd417c8097011e040452180d900b2054c17588fd02ea12d4669858d07fa08c477b88530f1a1884382825312560c244724175926e2384184892682a724cc49e87a90f562574063882b1efe019454180e5129d01662438fdf02ea016206cc4bb05ea0be404b810114863ea405b80c711ea23dc4c081c111cd031e49e895d11da1dcc4a240599f7e054c78983070702016205bc7e51f7d017602e80c720410176063817d011e040452180b7112e2264604895f0126121c79d80971f6a0f741978bd900ba2fdc06c806901f20a8c5e290df1472154406d8efe81b33c0c0ef40b7818e05f40808a4301b227cc3e287c71172025c4ea832f13ca02dc4e590e707e902de42884bb011e040405b40d9818e05f42698053012e2d0205bc069016e3c0c16840c7818e402c06c817d018e025c08281011486087c19f814b133240a44cd882b133d087e15d86350202290c06d814b133204344d140d982fa031c02f8689012e040452184bb1f52036480e86390ca6052c4e989f10fea276a06cc10102fa290c063809709763ea406c8105029603de152902881b3031c0be805f0d12025c26980d880bf041417281011ee2017c11440c7818e23fc0be8097018e134c0b740c782fa025c063808f0202024c19780f7043e08dc06d8b3f049a2d540fa8b30846f437c07c883103bd087e25d8fa900d2050c0ef882f1e05077e0e2882f1cdd03de04b817d02020cbc0638a4309a603dc05b821f03be036c52e8b3900a6267a0efc10102fa290c04b80c701ee02dc19790df01f2077c40c881d104a20ac416421f865e134c44d8053043e2ce205bcfdf02020b9425d808f14863ea4034814303be02dc78141df8202024c52182e5038a04ac737916309de056427e85a305f60a1411540f79fbe0404197848705ca12ec0478a4309a60ba4168821901b618a405b8f0300d20a8c0ef80f705723f2207bc56f207e2ce40298d9b01ed077e31a80d109a6) (ReplayFast.packedGroup 6 0x24c23580d9149d039631c809308d612ac1f781ef01ca024a055c151119d0296079863901d2024c23584ab210a0fbc049814f02a202944bf806d11a5029604984ab08d618e484283fb02a2053c07080f90982290407b8e630fe21fcc4c288d5015602942448ff281f325f403688d081ef024c255846b0c7242140608151029e3bdc3c886d9119616fc2d78b970b0603444fe824512e5034601f858301a103ce070809314aa1f7c3f08a53029e25dc0798d1102a20fec1f788cd14ae29647d38ffb1f7d03ce3998f091d1a18cc52f40e9812611ac25580e914a610140a784d512ee1ccc7848f15007d03a65278639012611ac20280d881cb00fc0d340e3829e25da070c0b712ea024c255846b080213543998f0905e20bac0638a5303fe297a063cf2f149d02de0a780939492293c52680c70126036c52e8a49149a031c527809301b61de438c8e7b016e051407084bb01c62a64224908b201e236454383571519038e5248a4d018e293c04980db0ef215743b687191cf6188c05b814501c2100c0fe864b100a298446c8447090e33b438140939492038425d80eb028204a4049898b01c6052c46c40e381c2024c5248a4d01d612ec0a081291316014c543908b15321fec3fe80830256031c0a28487190a109c8618a6113fa2a343f580f30572041a049ca4901d612ec0a08129149a031c05b81450686293c071809307c20392049ca4901d612ec0a0812901c6293c52680c7016e05141a1809301cb2c9413840939492051407584bb028204a44508061149a024c063834321161a2c7e38f8b0e1225f2071ca4909760b44526805301ca052c468908b01c5039652480eb016e293452787db09760504041812b018e05141f08c85050209c44fe854d0fe6109a071ca49149e29340638623016e051446a8179119d02de524814508da11e423d8a47016e235a070ca4910a20be44ba814b1195037e163806f03d21d6c24990831caa39cc1bc9195086e10ea06ec1211f110366257917a81a309144fe40c78126291a05bc0e9028a02dc1a1833e812712dc07580c701b2451404987ad01d208cc068409381b212dc075809281b305147a180d91e3a292a06cc0c7149e153420180d911422364319828f16990366030854d0ba60d0c0638a4f01b216a413180dd150e262c2c680071985037652784030a9a031c319828f147a0bd44ba40d988fe430c2a680c7148a29f40e18b4d1315031e23f8a4f09a6014c7a181450686036406390c301ba052c46c814711a503760a2834301b23c748da40d981d2034605b833e818f052c46840b78b5a0ec462340a98426081c6dd8dc10c8a36c2051c8e3040a084c6e740979d7e025c6bc820d1a9d025e10482151b9d024e0749042811f44ac6a3406ba256288a02fc7071ba5017613f887680b300c4585404988ee435201ac1d5014500260048101006a012417982ef148612ec178805900ba3ea4158405d806a0bc402c80090092040452182ef05e6025c4ea89f313f6264c2d9827b13ee277405a85cd01420f8c5718cf080b3025c0808049148600d417782f300120bc410c84d300b201ac0a5817e80b3134c08082f300be12ec04782ef14860bc4173805d112e2bec6048bab17b2027478a865907fa1dfc3c88be70ec6052c7d48fff02fe2f1464280590aa228e202ec10109a60bcc02f82ef14860bc406f805315b20c245db814b00ba037202fcc0f00a62f72004c09701260024080803500920bcc1778a4309760bc417380a9132226fc02f89f8815304144d480a91f5203da054c9a913462634184899881270024080803500920bcc1778a4305e2025c04985d100d622dc45a88bb115a228c2a7863303b5024e004809702020124521803505de0bc4179821905ce02a47a0805d1136024c4c889bf00bf274c02f89f0815322d445d88ad1152017c451409385e232147a080db21ce034444d8a5d10a62ce42c689e08013052c01a810100920bbc52184d305e2002414685d1012e01ac07080930ade059403b855100c60c1c66240938976134c7b884851f521a2426c80c707ba194c049805304f22382049c8e91dae25043bf893880d701241838fde801300d4080804905de290c26982f105ce0bcc04b80a9001203840358168801304040248a43006a0bbc17882f30432023c642800907020162004c0351e82012479d83dd190a038c06d810102aa03ec0498a4305de0bc4179821905ce134c0048631016e167c5b586750f221d8c5908ab116c63ffc02f90da816f0344029872503261eec59c40a9820200d4178804914860bbc17382f3012e086425d84d31f52017406380e100d705bc474892100be24e202ec2e5011e04045218093190a0b1403480e31e061184277815d00d5016624382a31e05012602e8059006a0bc44d24009806a0b9408080090092393c2828354814702a45de83f71799017e78a85b304f611c202ec14f16ba016601a82f1012e016411682f305ce09d47a0825d029e27544fd91811381016604b803505e2016411c803505e2016404b82f304d23df43c6855d00ba3d0402f89c5139e18fc4ef405f8582016602e8097006a040417884af00b20b9c0518f3900bd028e2578475029e028c329863320a60fec20089c28147279c4e683f313ad017604b803502020bc402c805d04d208e407d8f410912047c06d8a5d16a1)))) (q (q (ReplayFast.packedGroup 6 0x4f430f407180e223c2015c2e1024e0372007c00f00550116007804480cb003c0324145801e0dfa0a1c00f0b3904fe00784268273003c7da40f5801e03d2090c00f0cf50476007833c822b003c706410d801e3f12083c00f1e0504060078e6e8043003c01040f9918224bc2a888c681ef12cc15640f385c22822074c20522b5038e6f680e31bad0396277894681c308540708cb1032a326a070c1ad032e365206fc0df035e28ba06fcd3903463582068c0090b51033614c80cd035e06c465a40cd9b1a359a014c0cd1ad600a46f040cd819a083c10a8dec819b35cc1098d56817f002450940bb8cfe20fa035c0091d450186004806b0125005600d8009002a024a024c3010012217c766804900c23c141c983b90e5604ec6db8d4f1ba2371468f8d2b021602ea030cf0505fe0124004809307760b8c09c813b087e018406680bf225230ca066cc63040630c205fc3b507763b3c54d841517421a046f58d7b040637e205ecdd11a3e10bc6e240bb85561ab205bc221037605b2038c2e11201015605d807080930bfc0048093016e426402a816b1d36147c039909702c201245a08b3f08ea42cc39a8f011dde0b8c58b404980e603ac16f800907f202f405f87351e4a429c0248d1108ea23fc5aa80df166102fe3828f011cfe19ba05ec0730012024c16f80bd0e6a1b5c3718216817b01cc1fc800901d63c948538d11166611dc5ab80df120102de07583a30012024c039909700aa05ac74f8e9b0a3e2d7c088875b16ba02f42a680b7165a385c2b2907c817b0024049827f1bd902de32291a0815f03ac4788151163901561d1800900e6425c17f83010012024c6bc8c7918f637dc1018dcf00120b8c02a4099961a16442c78b7e80e327cc2c889d480ab3a1c0428139027e220a00dc22b1446024a006c00d0602003417f801b05fa003200dc01b0f9605640ad819b0012024c0ae815902b60bbc17387ff01fe204a00dc111001200340ac815b03c6152c41980930a020574277882f0c4e04ec00d878b0ece353408586230f3245cc411401b801a03ac00d881105e202fa00dc00d027e03ac4138833105e11d428084ef0c4e12bc16f863505c604ec409843f0caa105c411400d801a002404984fd02ba056427785a5144600561838096801b20cc00480930036057c00a80550ffe09cc006881305ce0bac40887b1015e027403881770f960444149887319d101c60ae815902b6335c66d820919990036004809300aa1ffc139815d02b200340ad801505c207b46c08d431b460a4c3e58177032a065c4088db100e2327a02ac009012605740ac800d00360a2c5118099076a422c1c1882707de100440f8b97102d0046007818f0022015403240738f6e2d6c0758073134602dc47e80bd0012024c175883b05ea0c14895907316c62d9458f82bb018f0b846d840bd8f6e2d6c3c4806196a61edc5ad8073134602dc47e806116ce2d9402e883b16c6036c15d903e816f01cc03689a280e73ecc0308b670f6e2d6c5b18633090e2d940298653167a104c861811d165e2d245a9846d013e0cdc1e18423098e16c41778b0c80c31edc5ad82f9134621447d9405d897603ac821401fa18a389a001c65922e6002404982e11efa1e343c98f010d6a033c08988231612267c59c82b91f1a283c04d8289000603ac5a882551cd5000e00780950056019c001401d8012024c6b381dd041236da00bc2b512ca152c7488998801f02f4004801d0626003c27d84f509da005c3d1886b228e02dc02e87a10902038442b801f00e616942b38c9900c2330a05ec01d0626134c3d180d1016f007425f84fb09fe0bac17c86651e8d0296088830e803b029400e800909f613b42d287c31fa5029600e868b003a059c0a1401d803a0174444818d001213fc2768625028613ec27a80e5003e1694405840710a9007e0a18315003d017644580090126050c18a858f0b262214434801f9c1202da00ec00909f613b400e85a5003e024c02e868d014a216c06340a589f613b42d284ff0c4a050c40583dd080e02f42c78895112221f442c86330fde171c688841f0b5e1cd439f81831e021a8404d8e6b0426033202ec00909f613b400e85a5003e024c0a180e510160e6c1ee840700ba163c448887d109a344432a82e1022a1cd202ec4af00ba224443e884d0b8e344432a829680bb017443f80a5109d0176257847509aa1cd47808eef00ba2122071c6451be9031e27f84ed0c4a02f64308e48803b00240a1800f062a007407180bc803f03a400f80bd8012003c00e8099016f050c266840b016e130405e80c7102903a600f889d110212ac44c8009028613ec27685a511260394405840710ba21846f8401f801e007c00e8017029e0be483340e580123f4a071ce090131038644481850f7d036610a8d5e81a342042458796818f04a417584da816f050c20585c507a9029623581568147028c4718daf041a37da049c0a514a2024c0a782f912e902ae01c8e9f06563a4a052c09302a2232c0528a4701263fbc0a78974814b02dc05282f112e9029605287331e12031c05540a58126344405280e10126053c20283fb07de0bac097897f0f5a25ec3d78985064a25f2055c0a501260bac07140a581d2038404980f30c7202945348a63029e25e40728a6701b20fec53281d71cc616bc04d86790f221b6406880aa81b3) (q (ReplayFast.packedGroup 6 0x21401c82e9036103ee004802b01f605cc274808502d903ee01c802a815f00240e08060805700ac004818704e6031c00b8c391846002405784c1027a02cc08d402b818e07ac018808f00120bdc05f82e91dca45cc01580db829e26944d489a7132e267c001c0031f5900ae4d08b6116ba2d7c0158b1c818f46ac018c00905ea0bac0fc801705ea0bac03682f90252116c268808f0012036c07d8031216a0a4c18786031f7613c427980c30cca3b3a018c08f00da0b2400b82f505d6061c004818b02a22c2c85e8b1d0062031c5af418b811e0b24004801711fe22fc478807104461582089c017217a2c745af82e11b8503fe1538b1c81f7036c00b801b052601b40478009059202b4078811302a2201c15c88be81e30acc50840db80120bd40c3827300da005c035829302223c1406481fb01c60672047c2f101b6112406d808f1ede03c478e868b00121dd481183dd0b260662078d08b20c5018e00480170526183466890610c8e018c07840dba35603ec5ae8b5f011e00241798f4116c22d4416984c105de061c7be878d14ba3ccc06d818b05a22c7207dc14f011f023c4d08f6f011e268434589990f1203ec4b28063134a154c04789a12116266c1fb899f21ce074a047c08f0586469a047d1a70012023c145818705ce265c0f682f3135203ec4b2827d1e82267c4d284ab1f1207fc3c880c108020fec1f786d91332266c4ce8e990485023e00480fb12ca09f44b28009002e0b9c177899702a63a840c381ed038236846ae80ff035a06bc53687b3011d03ee08882f31352072c4d08151114a0b9c7a080fb2262265c4cc8b23134a10040ff41cb802e0444149868b061d03ce0798a1681473c1405140f79206240447f86e701ee23e20dcc28b002e1a2c224830f05de42d20d5c1010281069603689a6830f0024029c053007e2632029c18709a606ac039827f034a1a2455a8ab1156618cc2c78053154e104c55284030eba15345548711071d06960d281868357061c34581a4820f059c7828106830f061c55641a59fbe0dea057cc39010a05b409284e9015e3ae460f4189828200dc0da4187829e0aa44c6413b83960022093c1dd001104860068120823f126c24e41178976422c07580090d1629cc0f4410b94da322a083c005020e08141068c5e820f31641038c6a81e3320c1068c8081c3082466740df915e132445140dd8a8206aa056c0ad01ba350410a8db281bb08241068d64819f02bc60f8c2d04263092057c0af041e085462f40af98d6084462c409f9976332c3348cc88137432c06f809b01c206940dc8d36813703848658c8d0346322203cc09b013e01e4645409f8422084c647409b9952324c1078cb880f30854651404981ce041c86e8138802f0c0417f801701d6012447d807920da042c09d8d2280f3012407591ab001209cc01f404981d6005c0048b5f00f201cc2c7827f060241b415a804905fe37da03cc0eb002e01e45b0806d13420b8c58e812700120b7c5ae82d31f1203743c990bd0d6a0bbc5858f8d0136027c71f8b4680f3005c075806d13420b8c58e800916be0bcc585818905ee2ab200bc2e300f2053c17c801680f301e40a7801680f301b482a806d015e0bc47d8806d00120b7c82b8079091e12bc4a480f080f30bc403684750226045c03c8ef70f1a3c0432c908507ba0b7c0a883ef0802240447b88f3019e3ad41c388f90b160c8a089c15111dd01e60a888f4802f08ac08989a9134e005c07589a105c6265c32a84af05be3d0416180fb133e11ac4d280cf086a1e1406d8079023e435424484011331044e1798017845603ac4d082df134e12bc17189970226005c8b987770c4226648478473030d005e4d380eb13420b8c4cb8655095e265416f899f08d626948738717019e036c3c2878100f21c6c3988d110fa6427c3b788bd03e2100418c8016845b18848b9825482270024171899701d626844cd84ad134e269423a81130f0a01e41fd84d4845703ac8d540ab801202ac18742298b4e0ef2100c3b50ee905961008164844f080450c415f8402057a112c2011da1039610080e4811f0804047409384022aea004c0090125030e10080c2844308047d2419f8402067a10fc201171102c610080b0843b0804630408984020222059c2010165029e10080a6839708040e5421b840227d210cc20110bd008e1008022842f08043c3420384022a6a0fec20111b907ee1008e9e83f3080489541c9840207220dec201037907de1008c3a83eb080434241ef84020f9a0f4c20107b1077e10090ce83bb08046fe41db84023cc20ebc2011415075610087c8838b080483b41c384023e120c0c2010301070610091a8836b080476d41b1840245620d3c2012245066e10090c8832f080485d41958402425a0c9c201202906461009078831b08047fb418584023e2a0c1c2010eb105fe100866082fb08047284173840205ca0bcc221012505d6100829482df08040fb416d840207ea092c201024904260178037197204246934169860e0002007c095001d059e0028167040a080c612416798b2082460f40ab839a03bc1828201015608045f08e511432028a0b2c037026e3b3c7cb41619c06191471240e381c605841068e2b0fd2374a0b0cdad1b4219146d3415f810a008c630415b80123a6c0abc4e9017d05561828df682a700247518060828f) (ReplayFast.packedGroup 6 0x1d6176800905ee01d202dc20100c50116006800301d60c3c04384b90112016c05b87cd008a3d3a02dc68100b501c67208e490c8a390a02dc087011200240f7807109720be426782f71e9e13740ba87150376016c01c810103e9022604384b90112002407584dd076a025a043c037010e3f6a044c2ed0012065c17b8088810f113400484cf016e1f3401c8045026612ec34080868107114c7ed4021809a0082027c04f020101c60bc852100e2071c01c8425085603b400b851480e305e40e6849702d6128c0fb814080df30c461984a880b305cc004401d9862083c6314019890608a2009c003060e002400b80a3002607cc1da83830772070c2be821f014a06f40b38c1d02ca00740ef8c470a8e395c6a380192259007600481f30772029421e81de8033179c2ed806e802701c4009800d0012028c1838017000602940b38c1d01f6006400e84a7010604ac080813701ea04fc2148f69050e082c6a34019860e005c038801300320024051800302ce307428c8d4701f6003400480a503e60eac05381650952046c080806700b2082a053c67d0d1901c600c91aa80df0f140378de4803b02941014019802600240518307002e000c10f801d1a8e00640b1401d803a002418380a503e60ed4380854b0032464a037c2091ab500760048307141a0c1c00481f3076a0e0c03980711a8e179c79d801901f201dc087810a802700240518307002e000c05280d1076a004c1d7807300321c04077801d014d004e051800301a204441838009002e028c1da809501220ee4001806f1a8e0034056800f0026047410540ada04e44b42a7889e814f01fc6a340a5877607ca051c3070602006a02ac0551572053410d40a1801a003a013c3510b9e009c221409d998632dc1068ca08137087425d81aa812713a475c408f811e0fa41ff8b46811f2cb41f68b2880ff15c40a580f8803300640044071801201be10f8eea80b7114422a805a80d303ec875405980d2003a01bc003001203ac02c803b00de0c340f98073015a06d425d803700e20b44144807e80df0164001800901d6023c25d8fdb1ee21dd40318451083601bc056408f860600ee01d8fdb08a203ac3ba8f710976000c004841b00de07cc00d406f801201c405f826104be0e3201dc003001203ac34481f3003606d401d8037188e0174182800903e6006c0da8037016603ec03782cd01ed0166001800901d60ad402c84bb061e07cc344801b016606240da8079026e00ec07d810f188e03da02cc30700b101fe07d802f03e6091c1138c77013603cc0ca8109117d01c60fc812f031101be02a814b1571016602c80638012000c0f94059801203ac02c8249012d016602c806280570754401802a80b3002407584bb00b23f6a031c00901d6025a02cc18905b2067a018cccf0172322a016c217001100ae0ea81db1dc605ba00fc00300e6153438e82f920c1007610f81628033104c0f9400380120064001868b1d42005c14980a48033000c7b7868b2116132c0478009002e08740dc811714ea12ec7ef877508b6061c8468019216a06141878063050607e200cc09d01422672001c01d000600ac0188009002e006400d80c91d4207ec08882e9030e09cc071824f16b900660018031002e0024015802d003a04bc8d58fd7011e003478283330032039c09e82e9030e09cc00f80c3043a08840c781b700b2082411d8cce80b309cc67080c104820e0c2fa8daa803f04541da80b5070603040708ce08033002416884c1023e08940c6400b8032002c099401d852600c40048303003a024c8d5401d860e0c0c149828b011e007400f912500620334323401f8056005c181800900620c1c1498647003e325c047806e803b0a2c04782932212007200fc28b030e0a4c018808f150a05dc188401d860e0c0c149826f005600c40048017003a00543238607003e06bc0d18d3c805b005c0b48009002e00b47508111000600c4174818704e646ac09086291bce08b4406402d802e00ac00480a3000600c400d85f30c120e0c1748187005a09cc03f402d802e061c390802c800700ac018808f0012005c0018059014e01c408880a30d0e180c30480b105f6078c1c182650182032c67540a381460792053c01700b2000c305800080e3000c0048193006201c408c40598012016407980b10062023c06382fb051601c60158031011e002400b81e5060a2834037c0a701e1016606380b1002e00ac018808f05f60a2c0018009001a044418785f30c1212f41c1826d00b2003c0378b2705a501660588017005600c404780c705f60a2c0888009141a01c40a88058818f002417b802b0d0e044c01880c705c20942063c00905ee00ac343811300620b3a058cf05000700ac018808f0012005c058828b05ee006c2d381fb23561e8c06d8031011e2d845af8b1d16ba000c5a840b1805600c4047801705f61a1c058801b0156054a058c031011e0bec343802b0012005c14983031d4202b432382b3014f053c15f402b8012029c13e872b0056005c181830502aa37a410a815b1abd029e015811100620462015c00900560a2c14980b1011e029c0ea8187018e00c400b800d187202140cd81f9008e05fc27484f9060e0b6407d90eb09820484007874b0c5a01a405a8331077a183c3238c1904ee200c04e90e718fd03ee0178037023500ae004802b01f6))) (q (q (ReplayFast.packedGroup 6 0x1141708000808b053c4cb806d02a223c201fc151029e0694480403d802e01c40228e40806f084c06c4029802202aa002c029000900ce00b83b5003500c600b849f18ae01ba00ec017003a31c2012c0170001002e00b80311bc6009400b803f0062378c0058e2907a203141358fd91971002e00b800b197200c40628de28017005c0188de3004a16bc01b800900660564005808100c200f42df90ed05ea3f2a01ec017229600ec7cf40378012005c01b80310036097c00b8037007a020400d8de318d631b40eb817f02be1da409a8a8b0166031465c403f8062005c0568e20807b005c71080870bbe00c46f1400f802e003a01bc017006200946f14031802e0c1c716402b84b200aa017c011005b005c1874029802e30c41048c708047005c6b88e230412371a010c01718d1007e00b80968033005c0a0400b805e020401040078022002407580871fbe3dc4009801904fe002c5b48e81013e001c80f400b8012002c75c8037012200443ba8409002600647ed846901d63f7c22d8f710976021c3c4801f0996008c04b812505ea408c830858f0eba18747244023810e000c5b68903166a2d3c38e858f02e10066008804a8027004402d400b802200240098217004607dc077803d003e006403980eb0a52149428f84e909ce132c315830f0856035406985210512172473e81230eea3dc40058a8b07ba10245d082eb21ce052c06f870c8047004c0068023007200b2011c01f01d6004c004821709d6003425c8b451e9e114c01c809b00ba0b44750810d015603bc081828905f5006607580130012085c00491331d41004e00c8063001a139c2758013002212e4004807b09b9006600884bb01d63d2422d80eb099600fc00a40138286018a008c017060e004c0418029005e002400880850032033c0598c2300460bd409d84c1006202fc2c384a9028e0404001804902620222024c077082646aa01fc4e9024e022c04680090056200c25482f7174100c618280308077019c0504031802200a401880330012055c0b94031802e0c1c01480110026002461180cf007600c4015403b860e004400b825903c60bd400980bf0b12161c27884e90052021400480cf1846020c0188147095204ac059813f009a46aa018c4c1016500a601480170012004c1838019019e308c008803100121bb408881e105d20b9c2a0815f031d00c601483070032004400481f9022226e2014c011002e0c1c00c802905ea0bac0574029860a004400b8013060e00640428009017e161c2c4804900621a2c0398c77005200ec209807e8063005c18380130032004404280bf0b0e1624024800900f2227c02f804f042a084c6a881a11a6a00fc01840498012033c6118083023634bc09e813710c60122027c04f035221e2027cdd7035a3562026c68b00e900fe00481c905ce060a00cc0090022024c05f40118032005c1838305009e0bc417a8013003600240088ea10192079a008c01b0072020c00884e71d710066027812900260c1c00b801b0106002400c86dd00c201340074019809e0c1c00b801300360144003800900260c1c00b801b034e0c1402782eb007e0bc417c82f5025200e4041801901fa01940a4805701221154231807d042608340298ce11afa09046d580990bfe169c1ba4099860e00242e1829b1b3e0a7c04c407d860e005c027803f00ae004c004807d040a339411a8d82803300e40308fd909820e1c203801880fb013c1838017002600fc17a801b007200246d48d8b047608f46778df300c23f640bd83d309820062027c017060e0c1402780130012027403e4053860e0024029820d1b41027618380170026006c00481fb002e0c1c009804f060a00240519173013a09545ae40a3814a028a03ec07d204d0276004807d803600e40e280c90151014e00480171c0601f40df404f80260c1c00b801b0012013c10b805301de07da029c00900260c1c00b801b042e014a03ac4130acd014e00b83070026006c0048eb900260c1c00b801b013a013c0048191060e005c004801b0a3e02a43458073003e09fc5b48b6b0b1e378c1e382e116962c847af82e900c202ec6778df31b5208fc029404f802e004c183801b0072020c0168009014e01d400d8039010600b400480a700ba013c31480c90152407a056c0cb1bc502a607180a5015203a40b040a78b5a0ec40fe40a39c56028c6fa40a59c56084c1028dcc814708346d640138e560c1c00480170026134408382f90006028a009c72b1e0a004a051c0630776002409482eb1d9e2e84101409d8082104c352408f811e021a04dce830282035c8b04089841615bc014405f80be06cc544401f8d12007a043c00300e5013e24384bb01d6132c0a091531ed2046c07d804e810705640ae801a80f70ed40f9406180720882013c821199638dc0138e46808b08346e88dcb0c8a011202ccc711862085463c4045841a19a405e8bf6805b0024075809a803f00b4181801e805b00b4022805b01d60bb417b8060808b00e402c402d803e0c0c00f8009008a00b401c807581de01ea022c4e900b603ac05f801a803f020c02280eb09d201d402d801f012e002200fc85100720114157878905ee016c07584e900ea0be4004867109763dc400f8133001604b48b0401f8a3e14a400480eb211605d40e7801f013a3a040ec8071041a372a00fc01f203d) (ReplayFast.packedGroup 4 0x740058044803b00dc48e4017805200dc6fb40158002198c32f84a501220254007800905d20bac16d8015009e0ed477480e5060605d4011883f068246ac0478489002e04e2002c001098204bc007800900220014174800302ea00740248181009d001604884c10002002400284f100420a4c17481e302da00cc06e402189e2002410f801f00420a240b64005800213040978009003200841448047003e0eac00240218012078c00e80490056013a00cc4c1000204bc004838909f213a400285810042014c0a24005800a00c4254400f80d6004400781110059003e00380090032003c0be80be801f000417591ab002207440e78293039a000417580091d3a00941c981bb02b204147eb800f0b4e010c013825510190096000800900c600947eb80412276108401a804a804b409c02a80568033004400480011d3a04bc17581cf004a07340e880390032046c82684c100c606d4020803d204d005e00b803a80af005c0384053802e0162028c0170311005600b8014809f005c0f2404d802e1df2025c0171c75012600b8c64808b005c6b7401b802e006a01fc01705b900a600b8de88003005c004803f01fe000401480111ade07946f48ec7001708440054029802e002400080291d41000600b8307007e002407f8000807f004400b803f0012)) (q (ReplayFast.packedGroup 2 0xc10c82d1002a0132003c00f000a0c0c00d4005801e0024002801f000e000401782eb001a130403491aa801b003c0038001005e092402384f105b604bc0ae800900320142002c0130002018c395812f000a00fc0018014800b018c1dd800105a200bc00680091c9e0b5c2798219000a0a4c824400b802e) (ReplayFast.packedGroup 1 0x22003c004800100160c0c00240018e56001c009800700c613040048001025e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25388 : (runProg 6 (evenMask 217) (s25388,get4 s25388 0) p25388).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4372 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z5332,Z1095,Z1095⟩,⟨(R u8 Z2067 8),Z5865,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2876,(R Z7704 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4688 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1220 8),Z5484,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2270 107),Z6735,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u95 Z3252 95)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u95 Z1655 95) 96),(R (R Z5587 u26 26) u90 90),(R u96 (R u95 Z1655 95) 96),(R u96 (R u95 Z1655 95) 96)⟩,⟨(R u113 Z2519 113),Z7143,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨Z1890,Z5686,Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7492,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4444 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1133 70),Z5382,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2101 u72 72),Z6304,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2946,Z7783,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z310 8),Z4922,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1368,(R (R Z5509 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6813,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨Z615,(R Z5009 u124 124),Z615,Z615⟩,⟨Z1756,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7234,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3718⟩,⟨⟨Z997,(R (R Z5242 u26 26) u90 90),Z997,Z997⟩,⟨(R Z1968 u6 6),Z5738,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2776,Z7568,Z2776,Z2776⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z5434 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2206,Z6406,Z2206,Z2206⟩,⟨(R Z3047 u124 124),Z7844,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4943,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u96 Z1444 96),(R Z5530 u126 126),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6868 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3495⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5039 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u107 Z1828 107),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z7413,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩,⟨⟨Z1019,(R Z5266 u126 126),Z1019,Z1019⟩,⟨Z2006,(R Z5811 u124 124),Z2006,Z2006⟩,⟨Z2819,Z7603,Z2819,Z2819⟩,Z4240⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4624,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u95 Z1189 95),Z5453,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨(R u107 Z2238 107),Z6480,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4971,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1528,(R Z5570 u126 126),Z1528,Z1528⟩,⟨(R u49 Z2491 49),Z7095,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575⟩,⟨⟨Z883,(R Z5055 u124 124),Z883,Z883⟩,⟨Z1870,(R (R Z5646 u26 26) u90 90),Z1870,Z1870⟩,⟨Z2666,Z7444,Z2666,Z2666⟩,Z3828⟩,⟨⟨Z1036,Z5299,Z1036,Z1036⟩,⟨Z2051,Z5842,Z2051,Z2051⟩,⟨Z2852,Z7655,Z2852,Z2852⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4406,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R (R Z5341 u26 26) u90 90),Z1100,Z1100⟩,⟨Z2077,(R (R Z5869 u124 124) u126 126),Z2077,Z2077⟩,⟨Z2880,Z7750,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),(R Z4700 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1232 96),(R Z5491 u124 124),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u107 Z2277 107),Z6779,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u16 Z576 16),Z4995,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 Z1662 96),(R (R Z5592 u26 26) u90 90),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u49 Z2524 49),Z7164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3677⟩,⟨⟨Z984,(R Z5220 u126 126),Z984,Z984⟩,⟨(R u109 Z1924 109),Z5694,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z7507,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4452 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1140 70),Z5389,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6330,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7791,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z343,Z4926,Z343,Z343⟩,⟨(R Z1385 u31 31),(R (R Z5514 u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2328 109),Z6825,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5022,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,(R (R Z5618 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z7264 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z1001,(R (R Z5246 u26 26) u90 90),Z1001,Z1001⟩,⟨(R u70 Z1976 70),Z5749,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2784 u126 126),Z7574,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4520,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u95 Z1176 95),(R (R Z5438 u26 26) u90 90),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨(R u43 Z2223 43),Z6422,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3074 u64 64),(R Z7851 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4950 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5552,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩,⟨⟨(R Z772 u80 80),Z5043,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,(R (R Z5634 u26 26) u90 90),Z1847,Z1847⟩,⟨Z2626,Z7419,Z2626,Z2626⟩,Z3799⟩,⟨⟨Z1024,(R Z5282 u124 124),Z1024,Z1024⟩,⟨Z2021,Z5818,Z2021,Z2021⟩,⟨Z2835,Z7623,Z2835,Z2835⟩,Z4252⟩⟩,⟨⟨⟨Z176,Z4632,Z176,Z176⟩,⟨Z1193,Z5460,Z1193,Z1193⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,Z3176⟩,⟨⟨(R u78 Z498 78),(R Z4976 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u96 (R u95 Z1600 95) 96),(R Z5575 u126 126),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,⟨(R u113 Z2507 113),Z7108,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩,⟨⟨(R Z908 u26 26),Z5199,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1877,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1877,Z1877⟩,⟨(R Z2676 u124 124),Z7455,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3854⟩,⟨⟨Z1041,Z5303,Z1041,Z1041⟩,⟨Z2055,(R Z5851 u124 124),Z2055,Z2055⟩,⟨(R Z2861 u64 64),(R Z7659 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4422 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z5347 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨Z2887,Z7761,Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4712 u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u96 Z1242 96),(R Z5497 u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 Z2309 45),Z6788,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3326⟩,⟨⟨Z589,(R Z5000 u126 126),Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z7170,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3686⟩,⟨⟨Z989,(R Z5232 u124 124),Z989,Z989⟩,⟨Z1939,(R Z5699 u124 124),Z1939,Z1939⟩,⟨Z2750,Z7522,Z2750,Z2750⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,Z5396,Z1151,Z1151⟩,⟨Z2176,(R Z6346 u64 64),Z2176,Z2176⟩,⟨Z2999,(R Z7796 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u72 72),Z4931,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1395,(R (R (R Z5518 u26 26) u90 90) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6844,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨(R u109 Z657 109),(R Z5027 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1781,Z1781⟩,⟨(R u49 Z2578 49),(R Z7292 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩,⟨⟨Z1005,(R Z5255 u124 124),Z1005,Z1005⟩,⟨(R u70 Z1982 70),Z5791,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2795,Z7588,Z2795,Z2795⟩,(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z5442 u26 26) u90 90),Z1180,Z1180⟩,⟨(R u107 Z2228 107),Z6438,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩,⟨⟨(R u1 Z414 1),Z4958,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1483,Z5558,Z1483,Z1483⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7078,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3519⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5047,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1853,(R (R Z5638 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2647,Z7424,Z2647,Z2647⟩,Z3813⟩,⟨⟨Z1028,Z5288,Z1028,Z1028⟩,⟨Z2032,(R Z5830 u126 126),Z2032,Z2032⟩,⟨Z2839,(R Z7632 u64 64),Z2839,Z2839⟩,Z4292⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4644 u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,Z5475,Z1202,Z1202⟩,⟨(R u43 Z2246 43),(R Z6598 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨(R u43 Z522 43),(R (R Z4980 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 (R u95 Z1604 95) 96),(R Z5579 u126 126),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨(R u113 Z2511 113),Z7115,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨(R Z933 u90 90),Z5207,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,Z5659,Z1882,Z1882⟩,⟨(R Z2680 u124 124),(R Z7478 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3861⟩,⟨⟨Z1065,(R Z5307 u124 124),Z1065,Z1065⟩,⟨(R u8 Z2059 8),(R Z5857 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2867,(R Z7681 u64 64),Z2867,Z2867⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4436 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R (R Z5351 u26 26) u90 90),Z1122,Z1122⟩,⟨(R Z2097 u72 72),Z6296,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2892,(R Z7765 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4724 u124 124) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1305 u90 90),Z5505,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩,⟨⟨Z611,Z5005,Z611,Z611⟩,⟨Z1731,(R (R Z5601 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z7198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3712⟩,⟨⟨Z993,(R (R Z5238 u26 26) u90 90),Z993,Z993⟩,⟨Z1964,(R (R Z5705 u124 124) u126 126),Z1964,Z1964⟩,⟨Z2759,(R Z7538 u64 64),Z2759,Z2759⟩,(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4468 u26 26) u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R (R Z5415 u124 124) u126 126),Z1158,Z1158⟩,⟨Z2201,Z6384,Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R Z7836 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4935 u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1422,Z5524,Z1422,Z1422⟩,⟨(R u109 Z2357 109),Z6852,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5033 u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u107 Z1815 107),(R (R Z5626 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z7402,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩,⟨⟨Z1009,Z5260,Z1009,Z1009⟩,⟨(R u70 Z1988 70),Z5798,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2808,Z7599,Z2808,Z2808⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4608,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u95 Z1185 95),Z5447,(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨(R u107 Z2233 107),Z6458,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z455,Z4965,Z455,Z455⟩,⟨(R u95 Z1506 95),(R Z5564 u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R Z2483 u80 80),Z7083,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5051 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R (R Z5642 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2652,Z7430,Z2652,Z2652⟩,Z3823⟩,⟨⟨Z1032,Z5293,Z1032,Z1032⟩,⟨Z2046,(R (R Z5835 u124 124) u126 126),Z2046,Z2046⟩,⟨Z2844,Z7649,Z2844,Z2844⟩,(R Z4308 u126 126)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4668 u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,Z5480,Z1208,Z1208⟩,⟨(R u43 Z2250 43),(R Z6698 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z4985 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 (R u95 Z1608 95) 96),Z5583,(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u113 Z2515 113),Z7134,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩,⟨⟨Z957,Z5211,Z957,Z957⟩,⟨Z1886,Z5679,Z1886,Z1886⟩,⟨(R u49 Z2700 49),(R Z7485 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3868⟩,⟨⟨Z1090,(R Z5311 u124 124),Z1090,Z1090⟩,⟨Z2063,(R Z5861 u124 124),Z2063,Z2063⟩,⟨Z2871,(R Z7686 u64 64),Z2871,Z2871⟩,(R Z4364 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4398,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5333,Z1096,Z1096⟩,⟨(R u8 Z2068 8),(R (R Z5866 u124 124) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2877,Z7737,Z2877,Z2877⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4692,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1223 u32 32),(R Z5485 u124 124),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2272 107),Z6739,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3258⟩,⟨⟨(R u107 Z558 107),(R (R Z4990 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 (R u95 Z1656 95) 96),(R (R Z5589 u26 26) u90 90),(R u96 (R u95 Z1656 95) 96),(R u96 (R u95 Z1656 95) 96)⟩,⟨(R u113 Z2521 113),(R Z7144 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩,⟨⟨Z970,Z5217,Z970,Z970⟩,⟨(R u45 Z1892 45),(R Z5691 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7497,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4446 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1134,Z5384,Z1134,Z1134⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6312,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2958,(R Z7786 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z340,Z4923,Z340,Z340⟩,⟨Z1369,(R (R Z5510 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z6820,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨(R Z616 u80 80),(R Z5010 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1768,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z7237 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩,⟨⟨Z998,(R (R Z5243 u26 26) u90 90),Z998,Z998⟩,⟨(R Z1969 u6 6),Z5739,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2781 u126 126),Z7569,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4108⟩⟩,⟨⟨⟨Z88,(R Z4502 u124 124),Z88,Z88⟩,⟨(R Z1172 u31 31),(R (R Z5435 u26 26) u90 90),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u43 Z2212 43),Z6410,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3054,(R Z7845 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u8 Z363 8),Z4946,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u96 Z1445 96),Z5531,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6874,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩,⟨⟨Z724,(R Z5040 u126 126),Z724,Z724⟩,⟨Z1837,(R (R Z5631 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7414,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3793⟩,⟨⟨Z1021,Z5277,Z1021,Z1021⟩,⟨Z2017,(R Z5812 u126 126),Z2017,Z2017⟩,⟨Z2821,(R Z7604 u64 64),Z2821,Z2821⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4626,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1190,Z5455,Z1190,Z1190⟩,⟨(R u107 Z2239 107),(R Z6490 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z486 78),Z4972,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z5571,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u49 Z2495 49),Z7098,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3585⟩,⟨⟨(R Z905 u26 26),(R Z5056 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1873,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1873,Z1873⟩,⟨Z2670,Z7448,Z2670,Z2670⟩,Z3829⟩,⟨⟨Z1037,(R Z5300 u124 124),Z1037,Z1037⟩,⟨Z2052,(R Z5847 u124 124),Z2052,Z2052⟩,⟨Z2853,Z7656,Z2853,Z2853⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R (R Z5343 u26 26) u90 90),Z1102,Z1102⟩,⟨Z2078,(R Z5870 u124 124),Z2078,Z2078⟩,⟨Z2881,Z7755,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z237 65),(R Z4704 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1236 96),(R Z5492 u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u16 Z577 16),Z4996,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 Z1664 96),(R (R Z5593 u26 26) u90 90),(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨(R u49 Z2525 49),Z7165,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩,⟨⟨Z985,Z5221,Z985,Z985⟩,⟨(R u109 Z1925 109),(R Z5696 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z7508,Z2734,Z2734⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4454 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z5390,Z1143,Z1143⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6332,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7792,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z344,Z4928,Z344,Z344⟩,⟨Z1388,(R (R Z5515 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R Z6828 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3437⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5023,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,(R (R Z5619 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z7277 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨Z1002,Z5250,Z1002,Z1002⟩,⟨(R u70 Z1979 70),(R (R Z5750 u124 124) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2785 u126 126),Z7575,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1177,(R (R Z5439 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u43 Z2225 43),Z6426,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3075 u64 64),(R Z7852 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z4953 u26 26) u90 90),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1466,Z5553,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6883 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3505⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5044 u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1849,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨Z2628,Z7420,Z2628,Z2628⟩,Z3800⟩,⟨⟨Z1025,(R Z5283 u126 126),Z1025,Z1025⟩,⟨Z2022,Z5819,Z2022,Z2022⟩,⟨Z2836,(R Z7626 u64 64),Z2836,Z2836⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,Z4636,Z181,Z181⟩,⟨(R u95 Z1194 95),(R Z5462 u126 126),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u43 Z2243 43),Z6586,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z503 78),(R Z4977 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 (R u95 Z1601 95) 96),Z5576,(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u113 Z2508 113),Z7109,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨(R Z930 u90 90),Z5203,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1879,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1879,Z1879⟩,⟨Z2677,Z7456,Z2677,Z2677⟩,Z3858⟩,⟨⟨Z1042,(R Z5304 u124 124),Z1042,Z1042⟩,⟨(R u8 Z2056 8),(R Z5852 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2864 u64 64),(R Z7677 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4426 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R Z5348 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2086,Z6118,Z2086,Z2086⟩,⟨Z2888,(R Z7762 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4716 u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u96 Z1245 96),Z5499,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2310 45),Z6789,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨Z593,Z5001,Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5597 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7172 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨Z990,(R Z5233 u126 126),Z990,Z990⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨Z2754,Z7526,Z2754,Z2754⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1152,Z5398,Z1152,Z1152⟩,⟨Z2177,(R Z6348 u64 64),Z2177,Z2177⟩,⟨(R u43 Z3005 43),Z7825,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z349 u72 72),Z4932,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1410,(R (R (R Z5519 u26 26) u90 90) u126 126),Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z6846,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩,⟨⟨(R u109 Z659 109),Z5028,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z7398,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨Z1006,(R Z5256 u126 126),Z1006,Z1006⟩,⟨(R u70 Z1984 70),Z5792,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2796,Z7593,Z2796,Z2796⟩,(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨(R u107 Z2229 107),Z6442,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z434 65),Z4959,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1490 u31 31),Z5560,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨Z2435,Z7080,Z2435,Z2435⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5048 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z5639 u26 26) u90 90),Z1856,Z1856⟩,⟨Z2648,Z7425,Z2648,Z2648⟩,Z3816⟩,⟨⟨Z1029,(R Z5289 u124 124),Z1029,Z1029⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,⟨Z2840,Z7643,Z2840,Z2840⟩,Z4296⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4648,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1204 8),Z5477,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u43 Z2247 43),(R Z6599 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z4982 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 (R u95 Z1605 95) 96),Z5580,(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R u113 Z2512 113),Z7116,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩,⟨⟨(R Z934 u90 90),Z5208,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1883,(R Z5661 u126 126),Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z7479,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3862⟩,⟨⟨Z1070,(R Z5308 u126 126),Z1070,Z1070⟩,⟨Z2060,(R Z5858 u126 126),Z2060,Z2060⟩,⟨Z2868,Z7682,Z2868,Z2868⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4438 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1124 70),Z5358,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2098 u72 72),Z6298,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2921 113),Z7766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R Z4728 u124 124),Z300,Z300⟩,⟨Z1306,(R (R Z5506 u124 124) u126 126),Z1306,Z1306⟩,⟨(R u109 Z2316 109),Z6802,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R Z612 u80 80),Z5006,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1742,(R (R Z5602 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z7215,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3713⟩,⟨⟨Z994,(R (R Z5239 u26 26) u90 90),Z994,Z994⟩,⟨(R Z1965 u6 6),(R Z5706 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2760,Z7557,Z2760,Z2760⟩,Z4080⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4480,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1160,(R Z5416 u124 124),Z1160,Z1160⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7839 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u8 Z359 8),Z4936,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1423,Z5525,Z1423,Z1423⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6855 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3489⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5034 u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u107 Z1818 107),(R (R Z5627 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7406,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩,⟨⟨Z1016,Z5262,Z1016,Z1016⟩,⟨(R u70 Z1989 70),Z5806,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2809,Z7600,Z2809,Z2809⟩,Z4232⟩⟩,⟨⟨⟨Z139,(R Z4612 u124 124),Z139,Z139⟩,⟨Z1186,Z5449,Z1186,Z1186⟩,⟨(R u107 Z2234 107),Z6460,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z459,(R (R Z4966 u26 26) u90 90),Z459,Z459⟩,⟨(R u95 Z1507 95),Z5565,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R Z2484 u80 80),Z7086,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5052 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R (R Z5643 u26 26) u90 90),Z1863,Z1863⟩,⟨Z2653,Z7431,Z2653,Z2653⟩,Z3825⟩,⟨⟨Z1033,(R Z5295 u124 124),Z1033,Z1033⟩,⟨Z2048,(R Z5836 u124 124),Z2048,Z2048⟩,⟨Z2846,Z7650,Z2846,Z2846⟩,(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4676,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1211 8),Z5481,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u43 Z2251 43),(R Z6700 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u107 Z548 107),(R (R Z4986 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1624 95),(R (R Z5584 u124 124) u126 126),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u113 Z2516 113),(R Z7136 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3652⟩,⟨⟨Z958,Z5213,Z958,Z958⟩,⟨Z1887,Z5682,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z7487 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩,⟨⟨Z1091,(R Z5312 u126 126),Z1091,Z1091⟩,⟨(R u8 Z2064 8),(R Z5862 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2872,(R Z7687 u64 64),Z2872,Z2872⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4400,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,Z5339,Z1097,Z1097⟩,⟨(R u8 Z2069 8),(R Z5867 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2878,Z7739,Z2878,Z2878⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4696,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1229 96),(R Z5486 u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u107 Z2273 107),Z6746,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3298⟩,⟨⟨Z565,Z4993,Z565,Z565⟩,⟨(R u96 (R u95 Z1658 95) 96),(R (R Z5590 u26 26) u90 90),(R u96 (R u95 Z1658 95) 96),(R u96 (R u95 Z1658 95) 96)⟩,⟨Z2522,Z7161,Z2522,Z2522⟩,Z3672⟩,⟨⟨Z981,Z5218,Z981,Z981⟩,⟨(R u45 Z1899 45),Z5692,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z7502,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4448 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1137 70),(R Z5387 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6314,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7787,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z341,(R (R Z4924 u26 26) u90 90),Z341,Z341⟩,⟨Z1374,(R (R Z5512 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u109 Z2325 109),Z6822,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3418⟩,⟨⟨(R Z617 u80 80),Z5011,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1769,(R (R Z5607 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z7253,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3721⟩,⟨⟨Z999,(R (R (R Z5244 u26 26) u90 90) u124 124),Z999,Z999⟩,⟨Z1970,Z5743,Z1970,Z1970⟩,⟨(R Z2782 u126 126),Z7572,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4504 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1173 u31 31),(R (R Z5436 u26 26) u90 90),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u43 Z2213 43),Z6414,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,Z7846,Z3067,Z3067⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4947,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1447,(R Z5540 u126 126),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩,⟨⟨(R Z750 u31 31),Z5041,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1840,(R (R Z5632 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z7417,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩,⟨⟨Z1022,Z5280,Z1022,Z1022⟩,⟨Z2018,(R (R Z5814 u124 124) u126 126),Z2018,Z2018⟩,⟨Z2823,(R Z7617 u64 64),Z2823,Z2823⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨Z165,Z4628,Z165,Z165⟩,⟨(R u95 Z1191 95),Z5456,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R u107 Z2240 107),(R Z6492 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u78 Z492 78),Z4973,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5573,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u49 Z2505 49),Z7103,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩,⟨⟨Z906,(R (R Z5195 u26 26) u90 90),Z906,Z906⟩,⟨Z1875,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1875,Z1875⟩,⟨Z2673,Z7449,Z2673,Z2673⟩,Z3830⟩,⟨⟨Z1039,(R Z5301 u126 126),Z1039,Z1039⟩,⟨(R u8 Z2053 8),(R Z5848 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2856,Z7657,Z2856,Z2856⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R (R Z5344 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2080,(R Z5871 u126 126),Z2080,Z2080⟩,⟨Z2882,Z7757,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z239 65),Z4706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1238 96),Z5493,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u45 Z2300 45),Z6783,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z579,Z4997,Z579,Z579⟩,⟨(R u96 Z1669 96),(R (R Z5594 u26 26) u90 90),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨(R u49 Z2526 49),Z7167,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3683⟩,⟨⟨Z986,(R (R Z5222 u26 26) u90 90),Z986,Z986⟩,⟨(R u109 Z1930 109),Z5697,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z7509,Z2748,Z2748⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4456 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5392,Z1148,Z1148⟩,⟨Z2155,Z6334,Z2155,Z2155⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7793 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z346,Z4929,Z346,Z346⟩,⟨(R u95 Z1391 95),(R (R Z5516 u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u45 Z2331 45),Z6841,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3439⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5024,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1779,(R (R Z5620 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z7288,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3737⟩,⟨⟨Z1003,Z5252,Z1003,Z1003⟩,⟨Z1980,(R Z5751 u124 124),Z1980,Z1980⟩,⟨(R Z2786 u126 126),Z7576,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1178,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1178,Z1178⟩,⟨(R u107 Z2226 107),Z6430,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4954,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1471,Z5555,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7068,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩,⟨⟨(R u16 Z784 16),(R Z5045 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1850,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1850,Z1850⟩,⟨Z2645,Z7421,Z2645,Z2645⟩,Z3810⟩,⟨⟨Z1026,Z5284,Z1026,Z1026⟩,⟨Z2025,Z5828,Z2025,Z2025⟩,⟨Z2837,Z7628,Z2837,Z2837⟩,Z4280⟩⟩,⟨⟨⟨Z182,(R Z4638 u124 124),Z182,Z182⟩,⟨Z1197,Z5473,Z1197,Z1197⟩,⟨(R u43 Z2244 43),Z6588,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z509 u90 90),Z4978,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 (R u95 Z1602 95) 96),Z5577,(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u113 Z2509 113),Z7113,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩,⟨⟨(R Z931 u90 90),Z5204,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1880,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1880,Z1880⟩,⟨(R Z2678 u124 124),Z7457,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3859⟩,⟨⟨Z1044,(R Z5305 u126 126),Z1044,Z1044⟩,⟨Z2057,(R Z5854 u124 124),Z2057,Z2057⟩,⟨(R Z2865 u64 64),Z7678,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4428 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1113,Z1113⟩,⟨Z2089,Z6154,Z2089,Z2089⟩,⟨Z2890,Z7763,Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4720,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1250 u72 72),(R Z5500 u124 124),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 Z2312 45),(R Z6792 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨Z599,Z5003,Z599,Z599⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5599 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7189,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨Z991,(R (R Z5235 u26 26) u90 90),Z991,Z991⟩,⟨Z1949,(R Z5703 u126 126),Z1949,Z1949⟩,⟨Z2756,Z7527,Z2756,Z2756⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,Z5399,Z1154,Z1154⟩,⟨Z2178,Z6350,Z2178,Z2178⟩,⟨(R u43 Z3009 43),Z7828,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z350 u72 72),Z4933,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1413,(R (R Z5520 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z6847 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨(R u109 Z660 109),Z5031,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1784,(R (R Z5624 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z7399,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩,⟨⟨Z1007,Z5257,Z1007,Z1007⟩,⟨(R u70 Z1985 70),(R Z5793 u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2797,Z7595,Z2797,Z2797⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4600,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u95 Z1182 95),Z5445,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R u107 Z2230 107),(R Z6446 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z437 65),Z4962,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u95 Z1503 95),Z5561,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R Z2456 u64 64),(R Z7081 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5049 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨Z2650,Z7428,Z2650,Z2650⟩,Z3817⟩,⟨⟨Z1030,(R Z5290 u126 126),Z1030,Z1030⟩,⟨Z2043,(R Z5832 u124 124),Z2043,Z2043⟩,⟨Z2841,Z7647,Z2841,Z2841⟩,Z4298⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4660,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1205,(R Z5478 u124 124),Z1205,Z1205⟩,⟨(R u43 Z2248 43),(R Z6600 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z4983 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 (R u95 Z1606 95) 96),(R Z5581 u124 124),(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,⟨(R u113 Z2513 113),Z7125,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3637⟩,⟨⟨Z936,(R (R Z5209 u26 26) u90 90),Z936,Z936⟩,⟨Z1884,Z5674,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z7482 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3863⟩,⟨⟨Z1082,Z5309,Z1082,Z1082⟩,⟨Z2061,Z5859,Z2061,Z2061⟩,⟨Z2869,Z7683,Z2869,Z2869⟩,(R Z4360 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4440 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1127 70),(R Z5360 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2099 u72 72),Z6300,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2924 113),(R Z7768 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4732 u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1360,(R Z5507 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨(R Z613 u80 80),Z5007,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1754,(R (R Z5603 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7223,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3715⟩,⟨⟨Z995,(R (R Z5240 u26 26) u90 90),Z995,Z995⟩,⟨(R Z1966 u6 6),(R Z5707 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,(R Z7566 u64 64),Z2763,Z2763⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4484,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R (R Z5418 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2203,Z6402,Z2203,Z2203⟩,⟨(R u107 Z3042 107),(R Z7842 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u8 Z360 8),Z4938,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1433,Z5526,Z1433,Z1433⟩,⟨(R u109 Z2360 109),Z6864,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3491⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5035,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u107 Z1819 107),(R (R Z5628 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z7410 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨Z1017,Z5263,Z1017,Z1017⟩,⟨Z1990,Z5807,Z1990,Z1990⟩,⟨Z2810,Z7601,Z2810,Z2810⟩,Z4234⟩⟩,⟨⟨⟨Z141,(R Z4616 u126 126),Z141,Z141⟩,⟨Z1187,Z5450,Z1187,Z1187⟩,⟨(R u107 Z2235 107),Z6474,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4967,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1517,Z5566,Z1517,Z1517⟩,⟨(R Z2485 u80 80),Z7092,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5053,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨Z2654,Z7432,Z2654,Z2654⟩,Z3826⟩,⟨⟨Z1034,(R Z5296 u126 126),Z1034,Z1034⟩,⟨Z2049,(R Z5837 u126 126),Z2049,Z2049⟩,⟨Z2847,(R Z7651 u64 64),Z2847,Z2847⟩,(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4680,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u8 Z1213 8),Z5482,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2252 43),(R Z6709 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u95 Z3241 95)⟩,⟨⟨(R u107 Z551 107),(R (R Z4987 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 (R u95 Z1652 95) 96),(R Z5585 u124 124),(R u96 (R u95 Z1652 95) 96),(R u96 (R u95 Z1652 95) 96)⟩,⟨(R u113 Z2517 113),Z7141,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3653⟩,⟨⟨Z959,Z5214,Z959,Z959⟩,⟨Z1888,(R Z5684 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7489,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3874⟩,⟨⟨Z1093,(R (R Z5314 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u8 Z2065 8),(R Z5863 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2873,Z7693,Z2873,Z2873⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z5340 u26 26) u90 90),Z1099,Z1099⟩,⟨Z2076,(R Z5868 u126 126),Z2076,Z2076⟩,⟨Z2879,(R Z7740 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4698 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1231,Z5487,Z1231,Z1231⟩,⟨(R u107 Z2275 107),Z6760,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u96 Z3299 96)⟩,⟨⟨Z568,Z4994,Z568,Z568⟩,⟨(R u96 (R u95 Z1660 95) 96),(R (R Z5591 u26 26) u90 90),(R u96 (R u95 Z1660 95) 96),(R u96 (R u95 Z1660 95) 96)⟩,⟨(R u49 Z2523 49),Z7163,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3675⟩,⟨⟨Z983,(R Z5219 u124 124),Z983,Z983⟩,⟨(R u109 Z1918 109),Z5693,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7503,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4450 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1138 70),(R Z5388 u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6316,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7790 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z342,Z4925,Z342,Z342⟩,⟨(R Z1383 u31 31),(R (R Z5513 u26 26) u90 90),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩,⟨⟨(R u45 Z634 45),Z5021,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z5617 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z7261,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩,⟨⟨Z1000,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1000,Z1000⟩,⟨(R u70 Z1973 70),(R Z5744 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2783,Z7573,Z2783,Z2783⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1175,(R (R Z5437 u26 26) u90 90),Z1175,Z1175⟩,⟨(R u43 Z2222 43),Z6416,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R Z7848 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4949 u124 124),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u96 Z1456 96),Z5541,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6879,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩,⟨⟨(R u95 Z764 95),Z5042,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1841,(R (R Z5633 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z7418,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3795⟩,⟨⟨Z1023,Z5281,Z1023,Z1023⟩,⟨Z2020,(R Z5815 u124 124),Z2020,Z2020⟩,⟨Z2834,(R Z7622 u64 64),Z2834,Z2834⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨Z175,Z4630,Z175,Z175⟩,⟨(R u95 Z1192 95),Z5457,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u107 Z2241 107),Z6550,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3163⟩,⟨⟨(R u78 Z496 78),Z4975,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u96 (R u95 Z1599 95) 96),(R Z5574 u124 124),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u113 Z2506 113),Z7107,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩,⟨⟨(R Z907 u26 26),Z5196,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1876,(R (R Z5649 u26 26) u90 90),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R Z7452 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3831⟩,⟨⟨Z1040,Z5302,Z1040,Z1040⟩,⟨Z2054,(R (R Z5850 u124 124) u126 126),Z2054,Z2054⟩,⟨Z2859,Z7658,Z2859,Z2859⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5346 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2081,(R (R Z5872 u124 124) u126 126),Z2081,Z2081⟩,⟨Z2885,Z7759,Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4708,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1240,Z5495,Z1240,Z1240⟩,⟨(R u45 Z2301 45),Z6784,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3322⟩,⟨⟨(R u16 Z582 16),(R Z4999 u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R Z1677 u80 80) 96),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u96 (R Z1677 u80 80) 96),(R u96 (R Z1677 u80 80) 96)⟩,⟨(R u49 Z2528 49),Z7168,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩,⟨⟨Z988,Z5230,Z988,Z988⟩,⟨(R u109 Z1931 109),Z5698,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,(R Z7511 u64 64),Z2749,Z2749⟩,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1149,Z5393,Z1149,Z1149⟩,⟨Z2175,Z6336,Z2175,Z2175⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7795 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),Z4930,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1394,(R (R Z5517 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z6843,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5026 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1780,(R (R Z5621 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2577 49),(R Z7289 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩,⟨⟨Z1004,Z5253,Z1004,Z1004⟩,⟨Z1981,Z5789,Z1981,Z1981⟩,⟨Z2787,(R Z7577 u64 64),Z2787,Z2787⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4544 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u95 Z1179 95),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u107 Z2227 107),Z6434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4955,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1472,(R Z5557 u126 126),Z1472,Z1472⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7070,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5046,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1851,(R (R Z5637 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2646,(R Z7422 u64 64),Z2646,Z2646⟩,Z3811⟩,⟨⟨Z1027,Z5287,Z1027,Z1027⟩,⟨Z2026,(R Z5829 u124 124),Z2026,Z2026⟩,⟨Z2838,(R Z7629 u64 64),Z2838,Z2838⟩,Z4284⟩⟩,⟨⟨⟨Z187,(R Z4640 u124 124),Z187,Z187⟩,⟨Z1201,Z5474,Z1201,Z1201⟩,⟨(R u43 Z2245 43),(R Z6597 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z4979 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 (R u95 Z1603 95) 96),(R Z5578 u124 124),(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,⟨(R u113 Z2510 113),Z7114,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩,⟨⟨Z932,(R Z5205 u124 124),Z932,Z932⟩,⟨Z1881,Z5658,Z1881,Z1881⟩,⟨(R Z2679 u124 124),(R Z7460 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3860⟩,⟨⟨Z1064,Z5306,Z1064,Z1064⟩,⟨(R u8 Z2058 8),Z5856,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2866 u64 64),Z7680,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4434 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1121 u6 6),(R (R (R Z5350 u26 26) u90 90) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2092,Z6182,Z2092,Z2092⟩,⟨Z2891,Z7764,Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4722 u124 124) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1304 u90 90),(R Z5503 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2314 109),Z6794,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨Z605,Z5004,Z605,Z605⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5600 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z7190,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨Z992,(R (R Z5236 u26 26) u90 90),Z992,Z992⟩,⟨Z1955,Z5704,Z1955,Z1955⟩,⟨Z2757,(R Z7530 u64 64),Z2757,Z2757⟩,Z4056⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4466 u26 26) u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1155,Z5403,Z1155,Z1155⟩,⟨Z2200,Z6364,Z2200,Z2200⟩,⟨(R u43 Z3015 43),(R Z7832 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4934 u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1421,Z5521,Z1421,Z1421⟩,⟨(R u109 Z2356 109),Z6851,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3467⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5032,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u43 Z1789 43),(R (R Z5625 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),Z7401,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3760⟩,⟨⟨Z1008,Z5259,Z1008,Z1008⟩,⟨(R u70 Z1987 70),(R Z5794 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R Z7596 u64 64),Z2807,Z2807⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4604,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z5446,Z1184,Z1184⟩,⟨(R u107 Z2232 107),(R Z6448 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z440 65),(R Z4963 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u95 Z1505 95),(R Z5563 u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨Z2482,Z7082,Z2482,Z2482⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5050,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨Z2651,Z7429,Z2651,Z2651⟩,Z3818⟩,⟨⟨Z1031,Z5291,Z1031,Z1031⟩,⟨Z2044,(R Z5833 u126 126),Z2044,Z2044⟩,⟨Z2843,Z7648,Z2843,Z2843⟩,Z4300⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4664 u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5479 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u43 Z2249 43),Z6693,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z4984 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 (R u95 Z1607 95) 96),(R Z5582 u126 126),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,⟨(R u113 Z2514 113),Z7133,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩,⟨⟨Z941,Z5210,Z941,Z941⟩,⟨Z1885,(R Z5678 u126 126),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7484,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3866⟩,⟨⟨Z1089,(R (R Z5310 u124 124) u126 126),Z1089,Z1089⟩,⟨(R u8 Z2062 8),(R (R Z5860 u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2870,(R Z7684 u64 64),Z2870,Z2870⟩,(R Z4362 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4442 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1131 70),Z5368,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2100 u72 72),Z6302,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2928 113),(R Z7781 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4921,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1362,(R Z5508 u126 126),Z1362,Z1362⟩,⟨(R u109 Z2321 109),Z6809,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩,⟨⟨(R Z614 u80 80),Z5008,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1755,(R (R Z5604 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7226 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3716⟩,⟨⟨Z996,(R (R Z5241 u26 26) u90 90),Z996,Z996⟩,⟨(R Z1967 u6 6),Z5727,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2772,Z7567,Z2772,Z2772⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,Z5424,Z1164,Z1164⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,⟨(R u107 Z3045 107),Z7843,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4939 u26 26) u90 90),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1434 u26 26) u32 32),(R Z5529 u124 124),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6867,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3493⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5036,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z7411,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩,⟨⟨Z1018,(R Z5265 u124 124),Z1018,Z1018⟩,⟨Z1996,(R Z5808 u124 124),Z1996,Z1996⟩,⟨Z2816,Z7602,Z2816,Z2816⟩,Z4236⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4620,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u95 Z1188 95),(R Z5451 u124 124),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨(R u107 Z2237 107),Z6478,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4968,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1519,(R Z5569 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2490 49),(R Z7094 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5054 u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨Z2664,(R Z7433 u64 64),Z2664,Z2664⟩,Z3827⟩,⟨⟨Z1035,Z5298,Z1035,Z1035⟩,⟨Z2050,Z5839,Z2050,Z2050⟩,⟨Z2850,Z7654,Z2850,Z2850⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4684 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1217 8),Z5483,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2269 107),(R Z6710 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u95 Z3246 95)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 (R u95 Z1653 95) 96),(R Z5586 u126 126),(R u96 (R u95 Z1653 95) 96),(R u96 (R u95 Z1653 95) 96)⟩,⟨(R u113 Z2518 113),Z7142,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩,⟨⟨Z960,Z5215,Z960,Z960⟩,⟨Z1889,(R Z5685 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7491,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3875⟩,⟨⟨Z1094,Z5328,Z1094,Z1094⟩,⟨Z2066,(R Z5864 u126 126),Z2066,Z2066⟩,⟨Z2874,Z7695,Z2874,Z2874⟩,(R (R Z4370 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25388 ok25388)
