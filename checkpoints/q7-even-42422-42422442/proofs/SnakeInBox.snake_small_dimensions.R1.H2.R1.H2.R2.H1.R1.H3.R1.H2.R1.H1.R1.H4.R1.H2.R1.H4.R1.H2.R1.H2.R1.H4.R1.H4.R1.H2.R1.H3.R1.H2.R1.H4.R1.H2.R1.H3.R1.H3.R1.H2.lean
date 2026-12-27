import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s27046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 9298113855443775946768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12349472928) (lf 116009886548010) (lf 12349472928) (lf 12349472928)) (node (lf 7315693605) (lf 8707691955289546227748) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 9297933719155262193694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 765699906710355976) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1098971775351881770) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10805715087) (lf 1008913530458210348) (lf 10805715087) (lf 10805715087)) (node (lf 3288719405) (lf 927836086473179180) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 738668408241160206) (lf 1990867) (lf 1990867)) (lf 16443547861)) (node (node (lf 119309428007049) (lf 6715299469142098378768) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524279021593) (lf 9298086854736732602422) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728715) (lf 801734202898137130) (lf 1728715) (lf 1728715)) (lf 211114555015264))) (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 9297915701458217795608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 950360687853895722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 7231889380094826070054) (lf 7047274535) (lf 7047274535))) (node (node (lf 1269899) (lf 1116999919636250640) (lf 1269899) (lf 1269899)) (node (lf 1053936882281627786) (lf 9298077834343338311710) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644899552838074382) (lf 6789149491433807593480) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1071953475719888944) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559497) (lf 138551552344110) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920813158002606098) (lf 9298059827641410191404) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974937) (lf 7674638246268285353998) (lf 974937) (lf 974937)) (lf 66528306077753)) (node (node (lf 1319067) (lf 756683905322778640) (lf 1319067) (lf 1319067)) (node (lf 12416524441) (lf 9150512904345811009594) (lf 12416524441) (lf 12416524441)) (node (lf 16980386013) (lf 1062947379332612146) (lf 16980386013) (lf 16980386013)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 9297978751853001097240) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 116010422599730) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 9002839861568947552294) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1417361) (lf 878296495940796446) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 819747494782418984) (lf 11879686315) (lf 11879686315)) (node (lf 5436465225) (lf 828737102253850632) (lf 5436465225) (lf 5436465225)) (node (lf 7315529777) (lf 8707718984583891894322) (lf 7315529777) (lf 7315529777))) (node (node (lf 1253525) (lf 1116994973108994106) (lf 1253525) (lf 1253525)) (node (lf 16443187365) (lf 1008906378532012078) (lf 16443187365) (lf 16443187365)) (node (lf 1777753) (lf 765699907515662356) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 720663361889681550) (lf 900799095143514128) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1126004372998078618) (lf 8265096220299510841420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709823844512) (lf 1098982773421408318) (lf 123709823844512) (lf 123709823844512)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 8265096191712208519192) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1098994320709419076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 8707655929791062081578) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 878304193193394216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 9150485872852442087464) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858316945) (lf 8781587002582412951560) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724936101522781798484) (lf 1062957271447273532) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671546503) (lf 954876383787122766) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 1008922871206674478) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 828752502127525924) (lf 16711950553) (lf 16711950553)) (lf 139105000128732)) (node (node (lf 1843361) (lf 7600959357463881646096) (lf 1843361) (lf 1843361)) (node (lf 12819325087) (lf 950360685572194312) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 6789167521225479897124) (lf 1892547) (lf 1892547)) (lf 3162419)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 711652307095502872) (lf 11342749829) (lf 11342749829)) (node (lf 1630403) (lf 950352990869733412) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1044925280483246116) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 734170311808974864) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123400) (lf 1134993975837835294) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 87970057519112) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590605) (lf 8707908131370195288106) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015049) (lf 1135014320024813612) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 1135001672419229740) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 6567788565847425204238) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 7969822190145161576584) (lf 7600743184681767469072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1405189058262794264) (lf 9298167919530025418806) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1663131) (lf 882798996190953514) (lf 1663131) (lf 1663131)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 9150359763266782461976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98531217785703672605851654) (lf 950373881993625642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 792724797909237798) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 756694357796782104) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 8265096195010743402526) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 9002758780282980319240) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976913) (lf 8707718983484380266544) (lf 7449976913) (lf 7449976913))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 16308953267) (lf 9298077842039919706156) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038938879508502) (lf 7674674275065304383502) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905775456441)) (node (node (lf 1810581) (lf 7527028265980833103888) (lf 1810581) (lf 1810581)) (node (lf 34638710399027) (lf 9150593969139103825978) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810645) (lf 1044936279357980728) (lf 1810645) (lf 1810645)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 9297996766251510611992) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147973) (lf 116010825252920) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1044926379994873894) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1679493) (lf 927848736225869854) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 1134999473395974184) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 8781478916191355863048) (lf 53331750395977) (lf 53331750395977)) (node (lf 663601) (lf 1062950674377441336) (lf 663601) (lf 663601))) (node (node (lf 14295408773) (lf 918844288233209928) (lf 14295408773) (lf 14295408773)) (node (lf 134152768077988) (lf 927843783054671918) (lf 134152768077988) (lf 134152768077988)) (node (lf 5973385241) (lf 7674584206371291693076) (lf 5973385241) (lf 5973385241)) (lf 2056379)) (node (node (lf 855771350710796430) (lf 1116971880478523408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 173726931304492) (lf 9298167931624653324364) (lf 173726931304492) (lf 173726931304492)) (node (lf 876645) (lf 1062977066146562152) (lf 876645) (lf 876645)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 9298167903037351002136) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1099005866588143720) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 8707664936990316838954) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 1008913530189774888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 25841409253391) (lf 9150503887250951602216) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085556937) (lf 9003074032256896827400) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114419) (lf 1062977062656868412) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 1135020368882270286) (lf 1253401) (lf 1253401)) (node (lf 135802505322675) (lf 1135030259721961518) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711884953) (lf 1044925284241702948) (lf 16711884953) (lf 16711884953)) (lf 16846348479)) (node (node (lf 15100813457) (lf 9298059812248247402512) (lf 15100813457) (lf 15100813457)) (node (lf 1564831) (lf 936823495659749384) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 8560054952304818077732) (lf 1925283) (lf 1925283)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9297870665461944008728) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1062965521542905892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 8560145024297365651492) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 107212047761424) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90068884532267570048622626) (lf 8264979101420431556638) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15906611405) (lf 6125057697579801018376) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598572) (lf 7010564485504485965872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805715081) (lf 112163272884270) (lf 10805715081) (lf 10805715081)) (node (lf 11879686313) (lf 9297978762848117375020) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 8560036925811680657422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023667)) (node (node (lf 1302683) (lf 9297843639466133225488) (lf 1302683) (lf 1302683)) (node (lf 16711622839) (lf 8265042167208377647162) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 1071950180540858410) (lf 6510321749) (lf 6510321749)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 927825091356901400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 1098994318964588586) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8560081975002093977638) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 878304192119652376) (lf 1187979) (lf 1187979)) (node (lf 59926403964965) (lf 9298275992726942973982) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416623758) (lf 7674611221371986198536) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 909393) (lf 8781695110963702595632) (lf 909393) (lf 909393))) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 8265096202707324796972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 936826793187835918) (lf 1777815) (lf 1777815)) (lf 1121531563521933496)) (node (node (lf 10551960982613777399830) (lf 9150341744470226436112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 67624059232299) (lf 8265060189303468556360) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 104464342564924) (lf 794719) (lf 794719)) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 9298059816646293913624) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1071972722139840568) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 8560172046994641551398) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 25840603766799) (lf 1116999920575774750) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218149) (lf 8264961092519480180776) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395921) (lf 1071931485487333384) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 8560172056890246201400) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 1117002671837872200) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 1135017065582231598) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 8707628896098669903892) (lf 8120901705) (lf 8120901705)) (lf 8389566573)) (node (node (lf 88521357598865) (lf 9150404794865009737744) (lf 88521357598865) (lf 88521357598865)) (node (lf 173731159187500) (lf 9298167932724164952142) (lf 173731159187500) (lf 173731159187500)) (node (lf 106994141370981130044981282) (lf 6272640672762163413028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121808009) (lf 7527028273677414498334) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 720654014831771656) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 8781478934883053535274) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 1135014319756378152) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049810447) (lf 9298113868637915480104) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322191048) (lf 87970460172302) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104933028069) (lf 1099008059235991612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252196339615170568) (lf 1117015863829921888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925158) (lf 9150422830154240180278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 801732003874881574) (lf 761883) (lf 761883)) (lf 16779231422)) (node (node (lf 417827) (lf 9150503874056812068880) (lf 417827) (lf 417827)) (node (lf 12819308705) (lf 950356287928270862) (lf 12819308705) (lf 12819308705)) (node (lf 8929278100447367282850) (lf 7674638258362913259556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 6862945483724127797272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 950367284655325222) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 8707908128071660404772) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 954852740864573456) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 9150485867354883948574) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 882802288551755824) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14027071633) (lf 123158389325870) (lf 14027071633) (lf 14027071633)) (node (lf 97318323159184) (lf 9297996777246626889772) (lf 97318323159184) (lf 97318323159184)) (node (lf 9003002018649834406036) (lf 8707628892800135020558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 12550660251) (lf 8264852992934283558928) (lf 12550660251) (lf 12550660251)) (node (lf 2039993) (lf 8265060181606887161914) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 1062946279820984368) (lf 8389369941) (lf 8389369941)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7600878297068635340824) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 950367285326413872) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 8560090982201348735014) (lf 8121032777) (lf 8121032777))) (node (node (lf 1679499) (lf 1116982327987077144) (lf 1679499) (lf 1679499)) (node (lf 59927477755949) (lf 7822194198753371848744) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412365) (lf 8560081958509419560968) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 8707691962986127622194) (lf 7315726417) (lf 7315726417))) (node (node (lf 1243039678052057092) (lf 927848738104918074) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12013838485) (lf 9298167914032467279916) (lf 12013838485) (lf 12013838485)) (node (lf 2023623) (lf 8707718964792682594318) (lf 2023623) (lf 2023623)) (lf 1121530463204868280)) (node (node (lf 88521357615247) (lf 7822194185559232315408) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 9298167929425630068808) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 129753110380604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 9298077831044803428376) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 130856044576828) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129196200) (lf 7010555475006696325162) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113809185431691) (lf 107213658374184) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189349391) (lf 8264979106917989695528) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436416017) (lf 7674728314962298044424) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 1044939574134423612) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 954875282128011340) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 954876376337989678) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 747687708834709540) (lf 14564368585) (lf 14564368585)) (lf 68727329366077)) (node (node (lf 1319065) (lf 8264979093723850162192) (lf 1319065) (lf 1319065)) (node (lf 34638576082975) (lf 9298276029010826690656) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 7010510435711887654948) (lf 1876163) (lf 1876163)) (lf 3244331))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 9297915704756752678942) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928820162629) (lf 7674485120582419595272) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 936842186350624810) (lf 1941613) (lf 1941613))) (node (node (lf 1225023082331250702) (lf 878304193461829676) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 91277957943850287122169870) (lf 819749693805674540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229187940496) (lf 1062937482520002574) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712114405) (lf 8560226106682844512324) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094462601) (lf 1135043458626453624) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 9298059833138968330294) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1044926383753330726) (lf 1810643) (lf 1810643)) (lf 1024121)) (node (node (lf 1466531) (lf 9150512881256066826256) (lf 1466531) (lf 1466531)) (node (lf 12752191664) (lf 950352989795991572) (lf 12752191664) (lf 12752191664)) (node (lf 7047258181) (lf 7010564478907416199204) (lf 7047258181) (lf 7047258181)) (lf 3473723))))) (node (node (node (node (node (lf 90117) (lf 3326269) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 9150593946049359642640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 116010289201200) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 855774093315112996) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123428) (lf 837756396002197534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480331) (lf 792721504474628104) (lf 15906480331) (lf 15906480331)) (node (lf 110016824868412175078228012) (lf 8560145027595900534826) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11879456911) (lf 1116987276527599660) (lf 11879456911) (lf 11879456911)) (node (lf 26941189333009) (lf 954857684640055340) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 7010501416418004992014) (lf 1728659) (lf 1728659)) (lf 9298276040563618513108)) (node (node (lf 6789122479188201341064) (lf 6862873421732043227152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1405154423445192728) (lf 9150539923744552026166) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2056403) (lf 828755800662409258) (lf 2056403) (lf 2056403)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 774702701878804504) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 116009885728810) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 8560054953404329705510) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 1134996725959720976) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 8265069173412979130398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 747672308961034248) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 1098975073886765104) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 7822338316140471222316) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729111) (lf 8560081961807954444302) (lf 729111) (lf 729111)) (lf 8121032761)) (node (node (lf 1269909) (lf 6715371526736136437776) (lf 1269909) (lf 1269909)) (node (lf 16711622825) (lf 9298086856935755857978) (lf 16711622825) (lf 16711622825)) (node (lf 1843421) (lf 101165807665208) (lf 1843421) (lf 1843421)) (lf 3522833))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 7379535382582227583000) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 950367285460631602) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 855775192826740774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1679505) (lf 107212987285534) (lf 1679505) (lf 1679505)) (node (lf 130304007577771) (lf 900812289283047464) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223439) (lf 7010591485112017682440) (lf 6510223439) (lf 6510223439)) (node (lf 860241) (lf 9003074055346641010738) (lf 860241) (lf 860241))) (node (node (lf 14295441557) (lf 1116999922454822970) (lf 14295441557) (lf 14295441557)) (node (lf 16443187349) (lf 1116992771199516718) (lf 16443187349) (lf 16443187349)) (node (lf 6510288981) (lf 1044923084413141012) (lf 6510288981) (lf 6510288981)) (lf 16980598971)) (node (node (lf 855771900802187414) (lf 927820693310390288) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1126004372998013082) (lf 9150539935839179931724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709823778976) (lf 1044942876427747396) (lf 123709823778976) (lf 123709823778976)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222823) (lf 9150539907251877609496) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560226109437932765320) (lf 1062965524495695952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 9002803834970951778346) (lf 7181262891) (lf 7181262891))) (node (node (lf 927820697673220230) (lf 900827139132686376) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34637904994319) (lf 9298059825442386935848) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 9002947931467330224136) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936103172250566740) (lf 1044949469739221052) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282224791) (lf 1008919579315667022) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1117009263874179118) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 90170691387428) (lf 15101272217) (lf 15101272217)) (lf 139105000063196)) (node (node (lf 10805780625) (lf 7822320286348798918672) (lf 10805780625) (lf 10805780625)) (node (lf 1564859) (lf 116007604027400) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 765702100633337892) (lf 1892515) (lf 1892515)) (lf 3195187)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 15369314469) (lf 7600770210677578252312) (lf 15369314469) (lf 15369314469)) (node (lf 1663171) (lf 950356289404665892) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1062939679261163556) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 878288798419763216) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 8264961087021922041886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629957) (lf 936836692550746120) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 9003056036550084984874) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773263) (lf 102265520603182) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288702993) (lf 6863008545114027376684) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 6789149494732342476814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2040055)) (node (node (lf 7969822190145161560200) (lf 7822104113566684741648) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515703) (lf 9298276005921082507318) (lf 1515703) (lf 1515703)) (node (lf 2056347) (lf 936842191719497770) (lf 2056347) (lf 2056347)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 9297933715856727310360) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893181639) (lf 1044951123436044330) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 7010555472807673069606) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 878294296514854936) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350187) (lf 9298113863140357341214) (lf 33538393350187) (lf 33538393350187)) (node (lf 1071971074416656582) (lf 6494019600652427411464) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449976881) (lf 8707746005082144538672) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 8265069181109560524844) (lf 12550824083) (lf 12550824083)) (node (lf 1777875) (lf 8560117990604973473806) (lf 1777875) (lf 1777875)) (lf 136905641238713)) (node (node (lf 120957017735316) (lf 7600815242275805528080) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638710399019) (lf 9298167921729048674362) (lf 34638710399019) (lf 34638710399019)) (node (lf 16980353229) (lf 1062950677867495480) (lf 16980353229) (lf 16980353229)) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 950367285863284792) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 1062940778772791334) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1679533) (lf 954870333990141982) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 6863008542915004121128) (lf 11879686309) (lf 11879686309)) (node (lf 5436448841) (lf 936823494652952584) (lf 5436448841) (lf 5436448841)) (node (lf 13577299093589848621104) (lf 1071957873766400056) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1745045) (lf 927851487487967304) (lf 1745045) (lf 1745045)) (node (lf 134152768077972) (lf 1008908577555300398) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510288969) (lf 8560027921910960783380) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 10805829785) (lf 1134986279256440848) (lf 10805829785) (lf 10805829785)) (node (lf 1423205656064114732) (lf 9298276018015710412876) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 876647) (lf 1099005863165591656) (lf 876647) (lf 876647)) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 9298275989428408090648) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 1071986467847127148) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 828755793951522858) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 1116985077504344104) (lf 1187857) (lf 1187857)) (node (lf 61026049810471) (lf 8265069178910537269288) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724066449) (lf 7674512145478718750734) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 1071984262045827132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 1135043453861691438) (lf 100617327796375) (lf 100617327796375)) (node (lf 9150593986187708924056) (lf 1062939682751217700) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16846282943)) (node (node (lf 303139) (lf 7600977371862391160848) (lf 303139) (lf 303139)) (node (lf 12819325111) (lf 1044951121154342920) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 8707628904894762926116) (lf 1990851) (lf 1990851)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 6346436649659320827928) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 950352991003951142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8707718976887310499876) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 878304191582781456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 9150422816960100646942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 6493992579054663139336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 828759092486406192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879456905) (lf 113262784528430) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 7600896322462261133356) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470204565) (lf 6789167509130851991566) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 1269907) (lf 6198817656675055681552) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 9150485882748046737466) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 1098971778305130538) (lf 6510321741) (lf 6510321741)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1008889885857529880) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 950357389721616432) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 8707655927592038826022) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021451) (lf 927848735823216664) (lf 11611021451) (lf 11611021451)) (node (lf 59927477723179) (lf 774711497971826728) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071970524325265550) (lf 8560054936911655288840) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909361) (lf 8781713125362212110384) (lf 909361) (lf 909361))) (node (node (lf 1220629) (lf 900822190994817082) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 9150539918246993887276) (lf 12416606373) (lf 12416606373)) (node (lf 1728711) (lf 1044913185855340558) (lf 1728711) (lf 1728711)) (lf 1121531563521802424)) (node (node (lf 10551960982613777399822) (lf 9297915697060171284496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576115755) (lf 8265069196502723313736) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 107762877497404) (lf 778319) (lf 778319)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 7822338305145354944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 116011630624828) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425576) (lf 9003074048749571244070) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 43432789811215) (lf 1134996726899245086) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907620) (lf 9150404808059149271080) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448785) (lf 1098953083654209544) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 8707908139066776682552) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 1135017068199903304) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930803) (lf 954875276826345518) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 792714902304587796) (lf 5973286937) (lf 5973286937)) (lf 8389566525)) (node (node (lf 10805829785) (lf 9297978747454954586128) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 6494001601647080685604) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289445) (lf 7822176178857304195102) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 6789041405042750504968) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 9002839863767970807850) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 94562496659500) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637770711055) (lf 9150593959243499175976) (lf 34637770711055) (lf 34637770711055)) (node (lf 941365585509941392) (lf 855771899660582926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028053) (lf 8560172060188781084734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028832560988168) (lf 1117015865977405536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 9297996782744185028662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 828753601639153702) (lf 680011) (lf 680011)) (lf 16779165886)) (node (node (lf 1351843) (lf 9298077826646756917264) (lf 1351843) (lf 1351843)) (node (lf 12819243169) (lf 950360685974847502) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 8560081973902582349860) (lf 1876069) (lf 1876069)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 7822176175558769311768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 1044951123167608870) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 6494019617145101828134) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 954870333050617872) (lf 2885804043) (lf 2885804043)) (node (lf 129205167038635) (lf 9298059819944828796958) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 936845484885508144) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 136350381572142) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 6789194530728616263694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 12550627475) (lf 9150296708473952649232) (lf 12550627475) (lf 12550627475)) (node (lf 12416524441) (lf 9150503897146556252218) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 97867272781874) (lf 8389369933) (lf 8389369933)) (lf 3293449))) (node (node (node (lf 1122437) (lf 3473751) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 950373882396278832) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 828753594928267302) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187973) (lf 1116999920173121560) (lf 1187973) (lf 1187973)) (node (lf 59927477723173) (lf 8264916056523206393896) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465229) (lf 8707655911099364409352) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 1044932977064640562) (lf 7315726385) (lf 7315726385))) (node (node (lf 1243039678253408260) (lf 954870335869190202) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443138213) (lf 9298276000423524368428) (lf 16443138213) (lf 16443138213)) (node (lf 1630359) (lf 7674728318260832927758) (lf 1630359) (lf 1630359)) (lf 8389615675)) (node (node (lf 105014166282391) (lf 8264916043329066860560) (lf 105014166282391) (lf 105014166282391)) (node (lf 138001528610987) (lf 9298276015816687157320) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709622460577) (lf 130852622024764) (lf 123709622460577) (lf 123709622460577)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 8265069170114444247064) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 134154579509308) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 7231916403891613597738) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113809185431687) (lf 819747502097350696) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 9297996775047603634216) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223377) (lf 8560172030501967134728) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300565) (lf 1062953972912341052) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282175639) (lf 954875284275494988) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1008919572671741998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 765702107344224292) (lf 16711885013) (lf 16711885013)) (lf 139105067245805)) (node (node (lf 15100813465) (lf 9150422809263519252496) (lf 15100813465) (lf 15100813465)) (node (lf 34638307647519) (lf 950350789967396872) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131)) (lf 3457325))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521225897) (lf 774706000413687838) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947140) (lf 8559928836122088685576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 1044928579018129450) (lf 8389501005) (lf 8389501005))) (node (node (lf 10035389090457605750792) (lf 900827139401121836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91277957943850287122137102) (lf 837764092583591980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 696403) (lf 1071944681774759950) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 8707908145663846449220) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954912905) (lf 5829855753602429288464) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 7822338321638029361206) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 1062940782262845478) (lf 1810635) (lf 1810635)) (lf 8389599329)) (node (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 12752191648) (lf 950356288330924052) (lf 12752191648) (lf 12752191648)) (node (lf 7047258149) (lf 828752495416639524) (lf 7047258149) (lf 7047258149)) (lf 3178813))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 9298167898639304491024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 14161281084) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 882795691481989156) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 1008893184392413214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 801728703729385480) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 8707718980185845383210) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940559) (lf 1116999921515298860) (lf 14026940559) (lf 14026940559)) (node (lf 3288719401) (lf 1008900880973807660) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 8707601871202370748430) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 7969822190145161576596) (lf 7379382255796850196496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405189058262908968) (lf 9298113876334496874550) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1728667) (lf 93469226270762) (lf 1728667) (lf 1728667)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 7822194189957278826520) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 950363986388828202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 6567833615037838524454) (lf 16040927463) (lf 16040927463))) (node (node (lf 1663115) (lf 1135014318145765392) (lf 1663115) (lf 1663115)) (node (lf 1053944578863022218) (lf 9150512888952648220702) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967695) (lf 7674593206973476683784) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976937) (lf 7674701315354766327856) (lf 7449976937) (lf 7449976937))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 8265060173910305767468) (lf 12550856883) (lf 12550856883)) (node (lf 680007) (lf 7674647253467540111374) (lf 680007) (lf 680007)) (lf 113643491687329514818043960)) (node (node (lf 1319061) (lf 6862945479326081286160) (lf 1319061) (lf 1319061)) (node (lf 16711622809) (lf 9150539925943575281722) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 882806692772347960) (lf 14832804045) (lf 14832804045)) (lf 3178773))) (node (node (node (lf 1351813) (lf 3440993) (lf 1351813) (lf 1351813)) (node (lf 57728185999399) (lf 8264979098121896673304) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 1044951123972915250) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 882796790993616934) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758734481) (lf 900827138461597726) (lf 13758734481) (lf 13758734481)) (node (lf 11611234469) (lf 1008898681950552104) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 7674674271766769500168) (lf 53331750412305) (lf 53331750412305)) (node (lf 860209) (lf 936849882932019256) (lf 860209) (lf 860209))) (node (node (lf 14295441557) (lf 1135009371618508858) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 1135007169977434158) (lf 16443023509) (lf 16443023509)) (node (lf 5973385289) (lf 1062937482922655764) (lf 5973385289) (lf 5973385289)) (lf 2056435)) (node (node (lf 855771900802187406) (lf 954842291477266448) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1126002723126591642) (lf 9298113888429124780108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709555343520) (lf 1062957274937262148) (lf 123709555343520) (lf 123709555343520)) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 9298113859841822457880) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 1071972723750453328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 7010564482205951082538) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764490) (lf 927848736896958504) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 61026184060943) (lf 7822338313941447966760) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858284177) (lf 8707908112678497615880) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104933028083) (lf 1062963868517138492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 1117005968225271886) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 1135023662652096558) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 855774099891798052) (lf 16711885001) (lf 16711885001)) (lf 1139548161054703836)) (node (node (lf 123705863905425) (lf 8265042144118633463824) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292319) (lf 936823494854443016) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 7010528450110397169700) (lf 1990891) (lf 1990891)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 8264852997332330070040) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 116009483075620) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1071946878650122276) (lf 15638241477) (lf 15638241477))) (node (node (lf 6198790635083801870468) (lf 756694357259911184) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 9150404802561591132190) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738501) (lf 1044923083607834632) (lf 14832738501) (lf 14832738501)) (node (lf 139104127393965) (lf 9003074050948594499626) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114909770817679) (lf 107214866432046) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288670225) (lf 8264961094718503436332) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 747675607495917582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 7600959380553625829434) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867216195738) (lf 1044928582776586282) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 819738698689396760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 1062965521945559082) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 7231916401692590342182) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 107212584632344) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 9150593953745941037086) (lf 59926672416811) (lf 59926672416811)) (node (lf 936862535504150670) (lf 6789167505832317108232) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 909417) (lf 8707800048277673082928) (lf 909417) (lf 909417))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 16308986035) (lf 9150512896649229615148) (lf 16308986035) (lf 16308986035)) (node (lf 1777863) (lf 855761998687207438) (lf 1777863) (lf 1777863)) (lf 136904835801273)) (node (node (lf 1302559) (lf 7822176171160722800656) (lf 1302559) (lf 1302559)) (node (lf 33539064487979) (lf 9298276008120105762874) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810637) (lf 1071957877122252856) (lf 1810637) (lf 1810637)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 8265042148516679974936) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 1044951124375568440) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1071947978161750054) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648376964) (lf 1008895937332641822) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 130304007577765) (lf 7379517376979811090472) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 1044909887320457224) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 1098979471933276216) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 134152365310100) (lf 1116994970222805038) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120967257) (lf 6494019607249497178132) (lf 8120967257) (lf 8120967257)) (lf 16846250171)) (node (node (lf 1319071) (lf 7822239221555506102288) (lf 1319071) (lf 1319071)) (node (lf 173731159187514) (lf 9298113889528636407886) (lf 173731159187514) (lf 173731159187514)) (node (lf 942183) (lf 1071986464424575084) (lf 942183) (lf 942183)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 6346436652957855711262) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 1099008065611399276) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 8560118005998136262698) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 1116999921246863400) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637770743823) (lf 9298086847040151207976) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556881) (lf 792721504877281294) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549875) (lf 1099005860212703292) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573011789929414664) (lf 1117009268907638868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 7379535399074901999670) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 765703206855852070) (lf 778333) (lf 778333)) (lf 16577847487)) (node (node (lf 319523) (lf 7822338300747308433424) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 1098994316682887176) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 792723698397610020) (lf 1990819) (lf 1990819)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 756688303369289752) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 950356289538883622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8560226089090658467876) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 9297996769550045495326) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 738665109706276872) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 8707691961886615994416) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14026940553) (lf 116559171977262) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8264979109117012951084) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 765690006005432334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023655)) (node (node (lf 1269899) (lf 711647909048991760) (lf 1269899) (lf 1269899)) (node (lf 1515689) (lf 9298059835337991585850) (lf 1515689) (lf 1515689)) (node (lf 8389402717) (lf 96767761154096) (lf 8389402717) (lf 8389402717)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 1116976278525034520) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 950360688256548912) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9002803832771928522790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758505099) (lf 1008895936929988632) (lf 13758505099) (lf 13758505099)) (node (lf 33538393350181) (lf 6862963506918730334248) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 792708305234821128) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 9003074054247129382960) (lf 7449747505) (lf 7449747505))) (node (node (lf 1243006692703223812) (lf 900827140340645946) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606357) (lf 9298113870836938735660) (lf 12416606357) (lf 12416606357)) (node (lf 2023635) (lf 1062927584633257998) (lf 2023635) (lf 2023635)) (lf 9187586568371679461560)) (node (node (lf 10551960982613777367054) (lf 774698303832293392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124558541550600218) (lf 9298113886230101524552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778271) (lf 114359947362364) (lf 778271) (lf 778271)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 8265060162915189489688) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 127557509644348) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 6789194546121779052586) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43433863553039) (lf 1135014319085289502) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349415) (lf 9297978760649094119464) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223433) (lf 7674701293364533772296) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 9003074058645175894072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1135017070347386952) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 1008918473160097838) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 8707655917696434176020) (lf 8120901657) (lf 8120901657)) (lf 8389500989)) (node (node (lf 10805829777) (lf 7379535378184181071888) (lf 10805829777) (lf 10805829777)) (node (lf 34638576148527) (lf 9298167936022699835476) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 6567788577942053109796) (lf 1925349) (lf 1925349)) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 8264898036627138740254) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 639585917903945736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 855777391849996330) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005488064806920) (lf 107213926809644) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 61027123585063) (lf 9298167911833444024360) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229322190992) (lf 936836692953399310) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980582645) (lf 8707908142365311565886) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 1135030262339436640) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 91270203015206) (lf 614427) (lf 614427)) (lf 16510730430)) (node (node (lf 1368227) (lf 7822347307946563190800) (lf 1368227) (lf 1368227)) (node (lf 12416589985) (lf 116008006680590) (lf 12416589985) (lf 12416589985)) (node (lf 7315726437) (lf 8707655926492527198244) (lf 7315726437) (lf 7315726437)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 8264898033328603856920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 950356289807319082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 765703200144965670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 5033517067) (lf 5033517067)) (node (lf 837764100167843978) (lf 7822338308443889827870) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465358) (lf 6494001586253917896712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1044931877553012784) (lf 7449731119) (lf 7449731119))) (node (node (lf 97317584773257) (lf 136352529055790) (lf 97317584773257) (lf 97317584773257)) (node (lf 11289668611578869858322) (lf 8265042159511796252716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 778329) (lf 792711603769704462) (lf 778329) (lf 778329)) (lf 8121131113)) (node (node (lf 12550627467) (lf 9297870661063897497616) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 9298077849736501100602) (lf 16711622825) (lf 16711622825)) (node (lf 15101305045) (lf 855781796473192498) (lf 15101305045) (lf 15101305045)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 8264961083723387158552) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 1062965522348212272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 8560118003799113007142) (lf 7047028777) (lf 7047028777))) (node (node (lf 11611021445) (lf 1135014318682636312) (lf 11611021445) (lf 11611021445)) (node (lf 11068532865974057410602) (lf 9150359772062875484200) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535523155985) (lf 7674647250169005228040) (lf 44535523155985) (lf 44535523155985)) (node (lf 893009) (lf 1062947375842558002) (lf 893009) (lf 893009))) (node (node (lf 10268876947) (lf 1008908582051905594) (lf 10268876947) (lf 10268876947)) (node (lf 16443138197) (lf 837769590141796398) (lf 16443138197) (lf 16443138197)) (node (lf 2023575) (lf 8560226076996030562318) (lf 2023575) (lf 2023575)) (lf 2072827)) (node (node (lf 105014166282383) (lf 9150359758868735950864) (lf 105014166282383) (lf 105014166282383)) (node (lf 855786745484361882) (lf 7822347340931912024140) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709823844560) (lf 1044939577892864062) (lf 123709823844560) (lf 123709823844560)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 9150512885654113337368) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1044951125180874820) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 7674638261661448142890) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 878301994170105896) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994343) (lf 7822320299542938452008) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724936103172250681444) (lf 1071961172301299772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671546515) (lf 1008918479804039244) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 1117005965339246638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 792723705108496420) (lf 14564368537) (lf 14564368537)) (lf 139104664527069)) (node (node (lf 1319057) (lf 9297996761853464100880) (lf 1319057) (lf 1319057)) (node (lf 1432179320012849198) (lf 950352988990685192) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1925351) (lf 6494019616045590200356) (lf 1925351) (lf 1925351)) (lf 3457327))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289417) (lf 8264916051025648255006) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802504260) (lf 7674512142180183867400) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8389500973) (lf 1062942977796046890) (lf 8389500973) (lf 8389500973))) (node (node (lf 1225023082331250696) (lf 954870334929666092) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1450033) (lf 900814488306303020) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 6125057700878335901710) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 8781713156148537688168) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136297) (lf 9150503894947532996662) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 1071947981517602854) (lf 2056413) (lf 2056413)) (lf 1024097)) (node (node (lf 10773096719422698307588) (lf 8265096187314162008080) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12752126112) (lf 1062965520469164052) (lf 12752126112) (lf 12752126112)) (node (lf 7852630117) (lf 7010591500505180471332) (lf 7852630117) (lf 7852630117)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3244351) (lf 90119) (lf 90119)) (node (lf 11611218085) (lf 9298275985030361579536) (lf 11611218085) (lf 11611218085)) (node (lf 1614019) (lf 129756533358700) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 936838887815741476) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3342721) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118005452542083208) (lf 1116979577059917854) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432133) (lf 828750301493657608) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 8707800044979138199594) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520417992841) (lf 1135001675037114412) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288719377) (lf 1116987273641312300) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045589) (lf 6272640660667535507470) (lf 64327672045589) (lf 64327672045589)) (lf 8121147447)) (node (node (lf 7969822186296669536392) (lf 7526956208386795044880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511308765289750265880) (lf 9150593966940080570422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056395) (lf 855777398426681386) (lf 2056395) (lf 2056395)) (lf 3219847))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 8264916047727113371672) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302198343) (lf 950367284923760682) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 878288798956634136) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 9298086841542593069086) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 8560036922513145774088) (lf 131405532717199) (lf 131405532717199)) (node (lf 909421) (lf 8560145030894435418160) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 9150503889449974857772) (lf 12282388627) (lf 12282388627)) (node (lf 581655) (lf 828740400788733966) (lf 581655) (lf 581655)) (lf 136905775554793)) (node (node (lf 1810593) (lf 7379454313390888255504) (lf 1810593) (lf 1810593)) (node (lf 1531963) (lf 9298113878533520130106) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 936849888300892216) (lf 16980353237) (lf 16980353237)) (lf 3195157))) (node (node (node (lf 1613957) (lf 3473761) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 9150422813661565763608) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1062965522482430002) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 936839987327369254) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1417349) (lf 918841536971112478) (lf 1417349) (lf 1417349)) (node (lf 130303739125925) (lf 1116985074618056744) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465169) (lf 8560117987306438590472) (lf 5436465169) (lf 5436465169)) (node (lf 7047094321) (lf 1044936275599523896) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220741) (lf 1135014320964337722) (lf 1220741) (lf 1220741)) (node (lf 101167016476820) (lf 900822184887795758) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120901717) (lf 738671706776043540) (lf 8120901717) (lf 8120901717)) (lf 2056427)) (node (node (lf 855771900802154638) (lf 1008885487811018768) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 9150593979034708475980) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 1062963872007028816) (lf 843877) (lf 843877)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289447) (lf 9150593950447406153752) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 1062977069569114216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 8560090984400371990570) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764486) (lf 1008898686447255592) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34637770743847) (lf 8265060171711282511912) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573265) (lf 9003056017858387312648) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641320661) (lf 1071971067906097212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6715326495144419672198) (lf 1117005970372755534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 1117015860944044078) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 936838893184614436) (lf 14564270233) (lf 14564270233)) (lf 139104597410012)) (node (node (lf 15100813465) (lf 9150485859658302554128) (lf 15100813465) (lf 15100813465)) (node (lf 1564855) (lf 950373879711924232) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 7674611236765148987428) (lf 1925315) (lf 1925315)) (lf 3277107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 9150296712871999160344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 950373881590972452) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 7674701308757696561188) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 878294295977984016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 9297978755151535980574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480325) (lf 1062937482117349384) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 801737494722134064) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114910844559503) (lf 109964249595950) (lf 114910844559503) (lf 114910844559503)) (node (lf 11215841098488869093392) (lf 9150404810258172526636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 7674593210272011567118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 3959676955) (lf 9150269686876188377104) (lf 3959676955) (lf 3959676955)) (node (lf 12416639129) (lf 7822320309438543102010) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 1062942981286101034) (lf 1810525) (lf 1810525)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 900803493190025240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 1071972721200316458) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7674638259462424887334) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 9298167906335885885470) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071971074416656526) (lf 765686707470549000) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449944113) (lf 8707908134668730171440) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013756563) (lf 1116999922186387510) (lf 12013756563) (lf 12013756563)) (node (lf 16308920467) (lf 9298086849239174463532) (lf 16308920467) (lf 16308920467)) (node (lf 2023641) (lf 882783596854083598) (lf 2023641) (lf 2023641)) (lf 1121531563521933528)) (node (node (lf 10551960965571011592206) (lf 8264898028930557345808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064422427) (lf 7600977402648716738632) (lf 33539064422427) (lf 33539064422427)) (node (lf 2072797) (lf 1098979474886524984) (lf 2072797) (lf 2072797)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 9150485864056349065240) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 1062965522885083192) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 9002866883166711824422) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 7822239234749645635624) (lf 15906250925) (lf 15906250925)) (node (lf 6510223437) (lf 1062924286098374664) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 8560145035292481929272) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 1117002669690388552) (lf 2080579607) (lf 2080579607)) (node (lf 134152767963284) (lf 1135009369000722478) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510288921) (lf 765693304540315668) (lf 6510288921) (lf 6510288921)) (lf 2072701)) (node (node (lf 15100813471) (lf 8264961079325340647440) (lf 15100813471) (lf 15100813471)) (node (lf 1423205656064114732) (lf 9150593980134220103758) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 942187) (lf 1099008062188847212) (lf 942187) (lf 942187)) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222821) (lf 7379454321087469649950) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772262603) (lf 1099009165123027054) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 8707691958588081111082) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 1134999476013858856) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123585067) (lf 9150539916047970631720) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085524113) (lf 828750301896310798) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 1071986461069115452) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988180) (lf 1135023667417153620) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 792724804620124198) (lf 761931) (lf 761931)) (lf 16779231470)) (node (node (lf 352291) (lf 8265060158517142978576) (lf 352291) (lf 352291)) (node (lf 12819308721) (lf 950352989393338382) (lf 12819308721) (lf 12819308721)) (node (lf 1597603) (lf 7010555471708161441828) (lf 1597603) (lf 1597603)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 6715371531134182948888) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 116009617293350) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 8707800041680603316260) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 927848735286345744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884532267569981440010) (lf 8265042151815214858270) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 7674584199774221926408) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 855780690384879664) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879587985) (lf 116561319460910) (lf 11879587985) (lf 11879587985)) (node (lf 11879653521) (lf 9150422824656682041388) (lf 11879653521) (lf 11879653521)) (node (lf 8117540287063797563540) (lf 8560054940210190172174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023607)) (node (node (lf 1532059) (lf 7822131135164449013776) (lf 1532059) (lf 1532059)) (node (lf 1515673) (lf 7822338323837052616762) (lf 1515673) (lf 1515673)) (node (lf 6241820749) (lf 936845490254381104) (lf 6241820749) (lf 6241820749)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 1134990677302951960) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 116010288382000) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 6789203551122010554406) (lf 1908841) (lf 1908841))) (node (node (lf 1417355) (lf 1008913529116033048) (lf 1417355) (lf 1417355)) (node (lf 59926672416805) (lf 7379472340983537303592) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 7674638242969750470664) (lf 44535523156041) (lf 44535523156041)) (node (lf 893033) (lf 7010591508201761865778) (lf 893033) (lf 893033))) (node (node (lf 10182981044251920580612) (lf 918841538850160698) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187379) (lf 9150593961442522431532) (lf 16443187379) (lf 16443187379)) (node (lf 1728663) (lf 1071934784022216718) (lf 1728663) (lf 1728663)) (lf 1121531562716496056)) (node (node (lf 86441664369572064459407374) (lf 7379472327789397770256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276715) (lf 9150593976835685220424) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 127554087092284) (lf 1843297) (lf 1843297)) (lf 3408159))) (node (node (node (lf 2617434119) (lf 3260777) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128457) (lf 9150503878454858579992) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 129756532932668) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 792726996932493354) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 92369915854888) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994347) (lf 7379535391378320605224) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750363153) (lf 8560145008904202862600) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 936853181466918972) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 927853686511222860) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 1117004865827602478) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 1062930883168141332) (lf 15101272277) (lf 15101272277)) (lf 8389369917)) (node (node (lf 15100813471) (lf 7822257235954015617040) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148511) (lf 9298276022413756923988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 747687702123823140) (lf 1990885) (lf 1990885)) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 9150341752166807830558) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 7010402333927667777544) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 882798990016872490) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851336) (lf 837764099630121004) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 61026049777679) (lf 9298275998224501112872) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229322158224) (lf 1044923084010487822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641205973) (lf 9003074061943710777406) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520954929289) (lf 1135030264486920288) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 855775199403425830) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 137455464202430)) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 104465954111648) (lf 1044951121556996110) (lf 104465954111648) (lf 104465954111648)) (node (lf 7852597349) (lf 801730897652367396) (lf 7852597349) (lf 7852597349)) (lf 3309881)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 9150341748868272947224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 950357389318963242) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7010528451209908797478) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 1008913528579162128) (lf 1171595) (lf 1171595)) (node (lf 1053944578930204834) (lf 8265060166213724373022) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929432590) (lf 6567788562548890320904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 1062946276330930224) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817673) (lf 138549404860462) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289920815357227327522) (lf 9150485875051465343020) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 729159) (lf 7010555459613533536270) (lf 729159) (lf 729159)) (lf 8121131065)) (node (node (lf 10805797013) (lf 6346436645261274316816) (lf 10805797013) (lf 10805797013)) (node (lf 16711622809) (lf 8265069188806141919290) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 1044932980823097394) (lf 15101305037) (lf 15101305037)) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 9150404799263056248856) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1071972721602969648) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8707691956389057855526) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13758505093) (lf 878294296917508126) (lf 13758505093) (lf 13758505093)) (node (lf 97318390292645) (lf 9297933724652820332584) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 8560090965708674318344) (lf 53331750412361) (lf 53331750412361)) (node (lf 892977) (lf 8560145031993947045938) (lf 892977) (lf 892977))) (node (node (lf 1220755) (lf 1008913531397734458) (lf 1220755) (lf 1220755)) (node (lf 12416491669) (lf 927841584031383598) (lf 12416491669) (lf 12416491669)) (node (lf 1108004269683425430) (lf 8707908115977032499214) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980599027)) (node (node (lf 105014031999119) (lf 9297933711458680799248) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004372998078634) (lf 8265069198701746569292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013430876934635680) (lf 1062953976402378814) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 9298086838244058185752) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1062965523690389572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 8560081977201117233194) (lf 7315742763) (lf 7315742763))) (node (node (lf 711647915559436422) (lf 837761900606865448) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189316623) (lf 8265042157312772997160) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 8707800026287440527368) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724918087124272316500) (lf 936856480001851452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 1117004870861127756) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 1135020364117164078) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 801730904363253796) (lf 15101272265) (lf 15101272265)) (lf 139105000128748)) (node (node (lf 15100813457) (lf 7527172381168909221904) (lf 15100813457) (lf 15100813457)) (node (lf 12819325111) (lf 950357387037261832) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 6567806592340562624548) (lf 1990887) (lf 1990887)) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 9150359766565317345310) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432139) (lf 738678308946083848) (lf 14027432139) (lf 14027432139)) (node (lf 7315497005) (lf 1071950177185005610) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956873) (lf 1008900885470511148) (lf 9731956873) (lf 9731956873)) (node (lf 26941189365777) (lf 918828887084220460) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 6272631653468280750094) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 9003074085033454960744) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349897) (lf 684626311284719632) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 8265069186607118663734) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 792727003643379754) (lf 1810587) (lf 1810587)) (lf 991329)) (node (node (lf 10773348923201055662114) (lf 9150539902853831098384) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 104465954111648) (lf 116009483894820) (lf 104465954111648) (lf 104465954111648)) (node (lf 7315693637) (lf 7674674287159932289060) (lf 7315693637) (lf 7315693637)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p27046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1d3829c9ec318640f98f7f1ece32c40f78ccb1ec20f347bbc7d50f0a1fec1e44f6199620eb47b04f679962042c65b8f3905b23d9c0318c789ecf32c40858cb703e63ce416d822d0c5e3382428c87f0f951f3e3c587ce8f2317443c888508f07199c334858c879b0a9c1e646df8be200ac11385f100561c640b28376879b0a4432f82d119bd042e165810b04b607cc7bf8f7718fa186467182cb0216096c7b2860f08c63dec7b38cc519ba1c842f985d31ee232c47c88cd9006e100c0f9822b045a013c0318c7901360f347c58cd506ce32f409286cf001e1b7c7c687829ee3096c0f98f8f041e174c2ea8f709f23096c16581f303de07c46588cbd1f1e083c2e985d504560c9414f4f8f8022004c11685dd05413e2e1d58cca879b3ddc165810b04b63d9466c8f8b19c63d9c66281f3008a083c307861519ba337c39083cd19953e3643f8868879b31f428486030eb21b8c436878b0ffa0f327c5c10b04b63e1e1658f8583e618647bf4f818cd60a82085c10b199511a6092831c837f0b9c7c28cb0821706fc66a810b19c611a41d48f61867632f2234c2cb037e3e04658810b19c63e1c65282cb1ece33140df8cd506ae042c671861903da3ddc63e81f3002602a41078c79046609cc19d805519ba32f423481251ec13e1e0f9829d1cb60cec0cb83c09f0b0bd41798f569f030b2c7b38cc5037e335465283570216338c30c81ed1eee31f40f982e707560114107823304e60cec66e8cbd0c42049410d8f619ef20c7242bcf7d0ff506fe022810b19c6332c0df8cb10c3232940f68f7718fa0b2c7b38cc503e6083c11982730676337465e8621024a0d541d6831d0fc61e1c3e68f61043506fe0858ce30c3232947bb82cb1ece33140f98045041e08cc139833b19ba32f41aa80a318fa32f4092862103da2f9c150829d0bce19d433883a70772338418e87e30f0e1f3410d846905ee013c63c802b026214ec0df84ab01d1042e65282cb03e6042c42b8cdd04e63e0242bcccb0ea60b2c7b38cc50e4217dc7bb8c7d048a188442b8641086a3dec371886f0f1a20447c28f869f13101c026861b08413e1e1658f4f0c2a1a4c33286ad19c13e167bb8c7d08ee3e1466c8403006e10527c2c6b7091e337a7bdc5050a12336442fc407009a186c211485785963d9c66287210bee0d5c66a8f7b197a3ddc63e81f310aa1e1c42f886b0dc61b7428285090b9e3364203804d0c36109423b8ccb091e337c34182b30d4a32c467080a30f570edc78b410b994a3ddc63e82cb1ece3314085823304e633742fb87210c421eac282850919b2101c026861b084610d432088570f1a1fd41c247ab994a042c1398cdd05963d9c66287210bee08cc66583850fe61e1c43587530dc5042e7bb8c7d05963d9c6628f6519b2100c30180370a123e1466e87211f0e1b8c3a7810b0f961e14406841508ee19ec34a8cde8217331412281ed08d2015463c810b06311e3e3c787aa9f0f091443587870fe60e127c2c2cb1f0707cc7c0c60f1eff01141074f7d90fe1f527bdc1ed1eee31f41658f67198a0494367835506421f843c288691ef63d9466c86030a121c7c36f4f7b85963d9c662835503da1b3c7bb8c7d024a0c843f087850fe208cc1398cdd0e420e127bcc7cd11021f8a7bac1f1048a0d547ba4f77834a322a7bac4691ee700241904f71845a3dbe00d82a09edb14c41bb4f6b8ab23da62d485189ecf09bc0f98f6519b23d9c009802d009231f41998341197a338c66581f1024a1b3c28481390f4a1e143f08323074e0eb414e8cb09ecf09bc7b28cd903e6083c19f8333068217542f9861518fa32f46718ccb19be049428481f10d9e1d6437088690f0a1f8419183a7075a0a7c6584f6583e6013430d820e9ec70d046714f6185ce33547afc3f319153d7643987c28217042c6454f5b8c0200d41024f598cea02bc1514f5798f2338405486998ce20a8234ac6950baa1a627aac1ef00aa0ba410e4f538f3e3d4644287b481cf3c4c3b040e581ca006c07349e193c213642658f5093c33d4c7a884bb13c13d4e26984c7175d3d464f584c113bd3d3e35b8cde9e9b014c310821c9e972af431e8b1e9e930a24140860f0ca13d1e252810f01c93d1629581951e8702bc2c64f418da2182c3814f3f83be139c2e14f3d8a56163279dc2ab075a2bea32dc65b14de18ec54c481f90ce207a79ccca5196e0b546584f378abe13bc2df465b8c7a18e453b46598cb6174c32c4c99848208d464c4f358ac21702799c4df08da12b2229c1910381112622984490a7d3cc633886a29cb719cc1504e2d9c5a0ba416f8e5a9c5b38b416c8e208e9b0f143a5c74d0e9617c2234c621043d118e234852d08c53cbe20385130c2e1092796c407090e186c0a58424941703445054f2b8cde19b42c64f298ace061a505ca0901aa282a793c193032a00aa792c88310613c8e0f981f5050d1da629f87690b193c86215846d09ba12b278fc42b09613c763a487729e3713a478cc59f0b793c5e33882a49e2b05cc1dfc7b5110a1eb20c5c29d0542065c33986750b19060e0c5853103050ef61df858b07793c4e30586509e23030c06086929e1f1a14786c6890be13c2e343868b0be115b60cc81c28a3b13ec28e856d0a1d3c260c881c29e0f054c0d84f0599c2337c3558cb69e070284052858c9e0307bc17783ab0521) (q (ReplayFast.packedGroup 6 0x182466c80471efd1e364ca8cb68f0f1e1c338878b8cd63c123c3c0a305491e160048c9703d632dc15a8c7d006a07f43e188730ffa1cc239cc7d50f960a4414785cb000e0872398c3a707911c9e3e188730ffa0f2236dc2a5196117ce2ac853e86d718ac0fa8009192e07ac5f3820503fa17cc30286070466338c66c86530caa1c9c224836b00ce08ba2e8c069045d0cbe0258f2e82171cc42978738813b199434840098012042c65b809d04c21b1466e419b833a066c015400b80c608c2004c009066632f47cf832f0fb21e2c3f280090016042c79c878d1ead0cbe652809d001209d466e86210016042c79c8cb11f3208cc19783ad19950cbe0f78291051e173c003800d043a3de419140098016042c79c8ca5196207bc7cc809d04663314004832f197a0d5410d87cd0f0e1f5c3f18ccb075a3d8c2e78290865f0274119800b196207bc652810b1e720024662832f19aa0d5c10d87cb0f0a1fec7cc833b1f163e8a197c0090016042c79c8ca519623e6404e823319960cec671832f19be197c3ac82090f0a1fec1e8432f813a042c144860f065e19947cf86910ed623cc349432f99c2042c3598cb6841307bc3e587d5043a001c1494009813a081c04e82090012042c2e5800b1e7232c40f78f99065e0a447c58cd507ce2be2197c10b198a002404e8ca500163ce465881ef04661f543eb87850f0e1fc43e683850432001c36d8cbd06761c7c671400983e6027408582890c1e32943118ce10c3e331465b8355197a0024014832f0be219944ca40098016042c79c8cc5013a0a2430785c70b96173465281f30ba231f41aa8cbd19960cec671884d074e0d440048cb103de3e6419886d310ba1e143ea8293013631e4200875302022c2406688f38b561d8242eccc5194a0d5465e8ccb0676338c3fd885c909b002c65881ef1f320a443ea87850ff621a41e5884d1efe1d4c370485d9f3221723c6c3a70f191b6e005810b1e72329465881ef1f32027411985cb0b9a18841498cdd0fae1f6413a87870f1633143e687e506aa3dcc10c4009813a081c04c80270016042c79c8ca5196207bc7cc809d03e6082c00483a7051e1f543ec87850f161fec3f286db0b9a187c311862119c2337413a8cc51ec632f419d832d1996338c2f886651f3521363ac8cde8db702640058cb103de3e640858f3900120e9c14787d70f0e1f34652809d04663d5404f8c788ba30ce419f8cbd06aa3312004cf990016042c79c88f30132008c6528cb103de027411981f31eae331479d8ce10cc2188c14987d50fae1f643c287870f161e943fd87cd109a086c10e835106aa00040048cbd06720cec1988c7d1996338c36685d107a21b6c09c4f3b8216002c79c8ccb001632c47cc809d0416004c0858cb717ce3cec65e8339067631f4671875316121d7c3328f7f0d262c0c24784910a353d5e0058cb1021632dc1998ccb1e7632f21efc0a30539002e051800b1f4e3292005cf5719aa3e7c0058cc503e60f7c1aa8cbd076e0a747ab8cd5001633141ef8355197a0edc1a88f9f03e6008c19885e5053d0f7e0518f5719aa3e7c7cc810b196e07cc14e82a10ce2338417083df15f13d5e7cf800b198a0274119810b196e07cc7d087850f963ea465281ed05ba0d5c10d82190c4601547ab4fa981463e9e04e826119ba3e7c0858cb703e61aec7d2cf8119bd3e8e6658ce30ea60f2a7d0c0a30ff6042c7d08fa30ce23c127d1c7fb1f3e3e640f982a3074e0f246654fa1813a082c7cf81f30cd60a8c348874f1f320e9c1e58cca9f3f081c04e4f9d83360f027b1c1ed06aa0c7a005cf630ce2002a7b1c09d04ea33740858cb7109f1abc670400b8016027410383a703e60a7a3d9c6d119c5002e00587b28fcf1854348400b80161e323f0c1bd19151e3604e825d194a07b41a0833f19c631f436781250645002e04e825d194a042c65b81f300160b7c1708c7919c202a433882070541002e7b1809d04ba32943f187870f9a07b4119827519ba188410e805518f202a400587e70f1a213c3f087850ff63e640f985f70d9e174432e82a1058e332c7cdccdf0eb20f3a7ccc2a7021632dc0f98ccb05560ae46588cdf1f2f028c7c04f7f8a0a142466c8f7b880e3d9e24784248917100c30185090829120624584810b1902760f9809d054e3dfc04e810b196e185466f82b919953d8643f87e08f670ccc65e47958f2a1eca4cac6bf19bd21b637081390ecf1e3c438475f8ebe15f43b3485d8ea60f4242bc407084920f631286548f2f1c7c36e47938c4a194a1e6c811041b218c437409d99963d8467180451ef60b141688cb11ece337c0f78759013a31f419c8cbd075a0f3442b83ca813b332c0228f7b05a23d846718cdf0eb208342fe82c51962197c0f78f6717d22f9443685050a12141c66c8407084a11dc062868310ba1e143ea83cd05260eac1d783b1013a026c66a857718f2322c41e883f037a1e5c3c9879f0f6e03dc0d9899490db01147bd82d1041a3d846718ccb19be1d642fe810b196e1aec7828cdd0c4a194c38d86e310da3e563c587fd07a13dee0858cb703e6083c307861519ba1aec66f4f6199963d841628f7a9f27018c1164f91845208ac00d85dd05493e3e1158f8d8c5633727bdcf610c3207cc107834506820cec0098c7d198a32f40f88f7b07921fec3c28f8f0fc232941aa84689ef7) (ReplayFast.packedGroup 6 0x6fc65883ab0db62bec67082ed0c5e31e4031822486d708cc0fc8139005a1f0c43987fd06d6204c658436b8246337404c81f9053e19c43528ce08437199c1b041bf8cd60a7a091c23304ce329466581f9013206fc02b8cc506ae002464b81eb027200b43df887f0f96048c10d8cb10c463384338829e8627335404c8057198a07e40048c9706d608dc1288313194a3374658878718f20bb4665813907562bea1b5ccd5013207e41b58cb1199604e41d58ab486d702640fc83de8627026402b8cc503f2002464b8237053e32942ee83128273002409c8c9686270a7400d822c84131984104429783f2002464b81eb0e7208ac00e80630bbe18bc1988c7919c20e9c04d866105e20a5a102c66105e2026c149409983f20ebc65282050f0e3374031836b058232c41538057198a002464b8ccb0e720c4c04c822584620d4442e409980c61ce41b5802d0f7e21fc3ea85df044a18bc67086610db6335404c80230fc102660fc8009192e07ac19883a7052a02643f0473986d600b43df887f0faa07e411682290c5e0d9c39c47878c56099c7c9436b80ae33140fc8009192e08cc1288f8d045908161d78ca5040a0b0465881f918f20dac17682f119aa33841b3862f109a08c4119826700d21a8c66e84ad08da332c7a782a7005a1f0c43987fd0f0e0f421b5c2c11962026c1d78ca5054e002464b81eb19960dac3c6802d0f7e21fc3ea82930cc233843178311109900b60048c9703d600b23c6c2a70012325c0f58cd507560a3c3ec88730f8607fc30082cf19bd0dae02b8cc50012325c66583af194a08141608cb1054e07e40f5823304a23374315884d19aa0eac14787d90faa21cc43f87c30ff60dac1e58039059e336466f84070c1a1d643d985f0875f0b046588057198a3d7c1d745c780aa0ba40f587d7043a171c2e581ff0f1a213a3ebc1eb0f961f3443f88810f7e1f5c0ff85c9109d0ebe0048c97046e0a9c0f58cd506ae332c091887f0f7e00b60ff83af03fa1804671802d19bd23ce7ca87c28fff218c3ff4861935e1df44d9485d83d617ec39181ff0fd70e143e088810fe508161608cb1054e015c6628009192e07ac32e82cf19be332c3008205194a08dc0ff87bf10fe1f2c3ea800719aa0824670884f18f2040c3f58c8a909f026c17482928fd706f434f80e484130bac3118208800f0d5c00342058012325c66582cf19be180432e85dd058232c415381eb0fd608140ff80030466213466a83ab1eee0a52426c1f906ce08aa3f5cccb0cba0a9c0048c9703d61efc43f87d5109a0a541d387ea909b1f0c43987fd19960b3c66f85dd054e07e404d8c7900c608c41b38cd510270eac3aa83ca8fd719740048c9703d60a541d58cd506ce1e121b5c2a700ae33140048c9703d608140fe85fb046e33741b58ca48fc715943278734892316bc3b044258b4e1d82091c7cb0faa001a02bc009192e015c66f81230576332a091c05719be002464b833719c6181409183a703d6332c3ac849108491f863f080de892300242488c968f1b3df43df405782461e340cb80568f1b1d2409146839082204a02bc057059e1a0a3c3c74f0d1e18443a98ce28d0707e47cb86828d9b21443df46838246015c1f783c2892300d419a8c7c891b07ac1024425840a0f3e3e188730ffa0f3a1b0c483092216321afc263045d088631086408247015c0fc8009192e332c0918139855e0aec6588cdf014619ac3d541238012325c19b8ce30c0a0cd463e80351996015c0fc81eb040a1efc43f87cb0faa1b34091833106a20d7c1b08cd5194a001c658812f85820f7a003c2e707560a4414785cb000e0882091c009192e07ac3028035040a1f1443187a903f2048c0978139005200540118be70a0a142466c84250d0632c2212c2c10f563d642ea8673084a12342c646838a1233640048c9703d6181401a82050f8621cc43086830c1a184c7a78cdc8d07142466c8505005200540048c970c0a10947bf847719be1d6432f86828d9b0cdc671833518fa332c02b86cd0f0e09ec3c647ab85820a8a3c3c33518fa332c19b8ce30d9a002464b81eb0c0a00d410287c510c621bc3c3878d8e3a3372398c42d00551b363668009192e07ac3028035040a1f14431886f0e611e1e36685df0bae002464b86050ca61c6c398c7530db90ec620185090825015e65b8009192e015c11a8ca504660d840fc824d1f1d015e65b805719960ec43e188730ffa002464b82b50e61015e02b8361196e07e43c385df072a08aa3c3c1f906c20cc400e8229046209ac317884f19b91e160fc85dd0bca08c400e83308e73338466a86db8cc23c02331c1f90cc5141e0fc85070cc7006c01182310bbe0cc2283c1f90a0e08c400e8063066231e42f282d90db5141e2ee862f054a338416d8cb080af32dc0fc8ca500ae0b7c79c82e105ba31e46708cd501521eaa02bccb700ae21fc3df8ccb0763002464b82b5075e0cdc671402d8c22002464b802d007200d466c8c7d080e144c7b343af83d618140ff4057994a32dc1bc831b03f2002464b81eb0f961f5419a833718fa332c67182b50f0a1e1c658873907620eac1d7878d0ea6002464b81eb006a07f43e2886310de18145f48be50fc60a4c2e585cf0cc6086c10e86dd0dc2015c383850706b615dc3f58883107d1f8e0048c970c0a07ac003821d0b9a18843708cdd0a12))) (q (q (ReplayFast.packedGroup 6 0x3eca671c1cd19c53dc639e8f8e86d707dc1b54f5983ee3d6215fc2bf1ee13c6e2af8f1a9f871c2c39b45198ab616a427e814b0a313f0633d8daa9f7f06bc2ba849a8a331bec28c48d982a2105e2a785b102e6236420b4fbd8b5e2fa637a8be89f7700ec0464fb98bbe194a3c2c7150f093dce2d484fd02963dca7dbc0b100553ed6215853e889b113429f4fb38b3e13a42df44438f66110a7d8c1570ad93ebe2da814f03613eb637a87329f571d0439f85f09f53162c3b2481d90f620727d3cfa7088526de03a89b68fcb21cc3f24d6f842635ba7d3c827103102fe05f802a8a1b13ec2864fa58cca3d9a7d1c42708891f7643387dd05f53e8638587329e0f0d24783834a9f3f1ee43f6835c9f37053c0b74f9980de05ca7cbc4fb0266143a783c049041d22162da83db1e0d202e07e87a390161e8a413c885104d3e060fb8f80875f13f41d7486590ce21927cac5310a7a1cca7c7c70b0ee13e362d587629f17084c1ae4f7f90ce1f720a2c4fd02893de60cc81c886e311b42c6436f86de14f41b84f778afa15fc1e04f738dfe14627b5c15b071e05040c24f69894a039255fc73d157b1c5c1f38770957713f47b54ab78ace0612509c4fb081e142a3f4c8850fd1267e2b185c08f6b1ed455e899f0ef22afa4cfc7b5157a16bc7b48abb03c2170c330852f0abe158c55b8a130e7a1d843b1876f0c22199432c86930c7213b44cf80951edf01c46464837910a20dc2944f698f6a1dfc55e4f678e221c542f84cc5839a33127b1c7611ebf1d8c33286110d25331666283e90a7a1dc27abc4fd1ed13d3e2d781aa9057219c4154f3b8e7a1dc279cc07102e5109637f84249e5f0e5c0c14f05872e1002780c3e90e922ad43b84145828a1462671c19102c53386280858c99bf1cfc3b04ab980e205b22a5c54b09ae16e255ac53d0adb0f842b64a6d8b161d823f6c87b0fd9236642287af90f61eba43fc70d0e1217c23ebc5af0e861d823dac7d70e161e5c55a83990e6614c42b4855b0ac215945098ab915762adc2c885b109aa21fc20b8843110a1ed40e68a6d029e236243fc5b119ba21fc536818f029e06c4427841690ff337443f8a6c99bb0fa40e1858b0ee132f60a883d7197933660e68cc4909b16c40c785b9108622140a783d9109933161f48f08909f213c3da4cbd8a9e16c40c78be7036132de3a387450be132c61788ea0994b1d241f68776992f13f42d28518991713f428c4c7d8c121a4228ac4fd0a2900b6332802c97d31cf43b04be7877e05ba04bc42d0a7d025604a8011012d2f9639e85a10ec12ace31289958c121952424c6e90df217c23ebc7d71092073453648498f2e2ad43eb85b5100a07640ee8abb1426267c0a788d90f6a221442184db082e1df42c8884891b3063c2da81b110ff0f6455947d78fae1bd43be8abe90df16bc3b1485d8ad20612427c885108521363da81b082c70f940b181c290932ae43798abe9063076c2d181aa902705540ac802a900b15843e147e1828206aa3e1c1e10f8508961f582248faf2aec3eac5a31e691f2e21584668f87168c2e047bd888e1ece418888310351e5e3a4870b0f1b0f8c3b8478b9062220c3db47878ac219823c2c6250edd1ce60ad81848e4f034c07d46db89fa1bdc79585f08d331b9437885f08cc721243de46618b421702319c15b0e2e0dca30fc70b0ba31bec283c55b0e65105e2a785b8840300e410043df8ab216a428b43af8b4a105c28b432581461a62189c0770f9621fc3cc42978c6618c429f42258e921c5c3b8420983ea18cc2e842058c12194a04cc72b00af182c329402d8c121a4a003c00900ae081465283af005a1efc43f87d50f96331464b81eb062632c404c8cd5000e332a04cc205194a0ebc01687bf10fe015c6628009192e026465b8249062632c41048ce105023ce446c8ab30f9607e40f582d30cca089410e861f0c4233743b686090be2194c32a86d10aca1cca112c22518f2015c6628009192e026465b8249040a0ebc1898f39005a027c3e088810fbe0c3c075804f0fc10a4e021802a844b08146528225075e00b43df887f0f96015c6628009192e026465b824903f207ac16f85c700aa32c410e862319c2028c78b4205844a0ebc01687c510c621bc3df887f0faa026465b8057198a07e40048c9703d60a5c66a83670a0e1e143318325054a31e4658809b040a0a4c67085c90b9e197c3178cdf046208ac00e806905161a8c1988609095a1b442368ce30d1e1d3c3cb432580c6002c1458228852f332c1898cb1013232dc112832506a2141c1d7802d0f7e21fc3ea805703f2002464b81eb07560a5c147828b0136002c63c43af813232dc0048c97056a332a1b5c66b01460b241514325813232dc1898cb105ae002464b82a9005a1efc43f88051f160f72189c0a3044a02640fc8f170f160a92112c009192e026465b83a719960ad4393802c801718ac005402d80ae33140048c97013232dc124802c815b02b42c640999ebe0262091c6110ec102660918009192e332c1578cb1024602640fc8009192e028c66582bb1f49048e091832502460e9c11282330625089609183a7044a0c4e66587270059089602b8cc503f2002464b823704a23e3c65241398c5e19c47b78230824733541898ccb046607e409c802d0f7e21fc3ea8057198a0024091828719ba026464b836b19be) (ReplayFast.packedGroup 6 0x2c2c3858b0d07ce416c1fc87710eea14c43a383770c5e40f442483192093192c08550338722416a585c797162a401c3dd87a1160a2be618380d101f523062378a25118215ac819877d0b2228ac59084d5039a07743cb85b9150226fc4218f512092053c82e8b0b109a2be282ed051200e2bea460c46f144a40cc3be90350b2228ac59084d5039a1e5c2dc88c115022c644218b111ea2401a82dc70f1f420f9c39b87710eea1be482cc625196d23f629e81c891f70e4447ac7710eea3e8439b87470e8a189430585f091830f9c38b879707221cdc39987710eea189430587470caa0fe4133836f03f2212447a88fb11fa230447c84d520ab1644426505187b603440da503b996e1dba237d03b20aa289482885650efe11ba82ad03b0aca415482bcb390ef22cda82ad03b0aca40d63bf9034a0a70f640d9503b944a40ec481c90320a3289c81c81cd14fa053c47f8901157e41347d28b0d0dae0f4c1f883e307e62c1458a80d1060e06d43dc87bb10721fb47bf86f5166e0dfc38387251d2640fe1ad86ad075a0be2481c77f144a413437a846f88de2ccc81f84db0b22406c481504f8c8e19342f84903957e24144818b0f1f4a0f4c1f18fc9031e2c5a7d2d04d0e7a16bc3b186111e763e943b9504d8e7a1242825c611208f19942f8503b944a40ec819904b14562ce43bf8591039a077459d8a81137e1e5c26d9046a0971df43bc8901144e23fc81c8b37039a1c2c3cb8a7d0e6e2c540a7864f0c8619240c787b5207a01bc58683d706f63c547e45049844a411e58c884d1611411638b86a12079410e3a483c0a007034c801849ca083193c39b503f839a29fa81ec3e7196e1dc2237c1dd1379086e23785ad0926068410d4a25a07a28942a78b30a07b15242a18a26a07740dc3bf8779167140e60ee89baa06f0e6459b90358efa2cea819cb350efa2cc243dc06f10f540c640a87c8904b1a8434f85f088fb142c412847ca05f185c20e502d8e921dda815c42b095540a6023841ea04f14f40c25025808e408e30b84228933109c24c50218b5e3ea280fc06304613ea67d48f4ea03b16b479381aaa037213c2dc50198e7a405e385876ea02b02140c450138c9617c2808c61b10ad403e26885b8a01b02e406f4f41868e3d041a7500b9056211a804c04710ad401e1eb818f1f91401629a858ca00715d40d75001885613d2440c55711011ef602e82828a1b103c2cb87bd0a193ffe023842082db053c069816d10531ebc4144ffd813e03320e1c53d038520762b28fc2888b109c0698829103a11127fdc55f0b813fe61a181aa9fef1cf43b14ff58dea042a433c14f01a6219a7f9c3ed1fdd3fc637d839d0e653fbe3a487709fab065c3a48fd49fdb1dc43b783d30d3606d424e8feb90561eea04bc061012d3e5e24480cc910f1b5c7cb481f8cf211f2389c88708c90ca638983290da91ece78180cc8a5314a440f8444888f177c381415f888e1ecc285413182be04c2414c7b91052219a7f4c03b019a006c0474fe78ab23dca253cf2b094e11d27f2c42b09593f8e7d587609fbf15647ef4fe182a20dfc0b94fdf834a0eba7eec041083d3f6e30886909fb311bc2c6486b82ca21aa7ebc5610b7920ce4218f51035d11ee207850d08f6209641288329fab1dbc251858c8887165c20784430a193f4e0a58702864f05740154131864e04c27e8c5a10b853f3e2d185c29f9b15d424d4fbf8c5e08c27c8cf2b0d45220e441851a9eb71cf43b94f4d8b3a155c2de4f2d8c72111a64cc73d0edd1266235849891b30ce41308374910f14e439b48839f120d3a440c59d0b8121ee1bd88d890f30594439c05f0a7d106e20d851490d7057c0154821897619ec23d8499104e208236dc6e70db5219e2d98fbe90c71994349418b83ee062a426c54f109916c60228f2c8a9716c42a542018c0e080242dc1f71f2106fe0fb81be8f5707dc3d5435f83ea0d7a09cc1f7027111a611f8c9883e307c42344841848e3d3241fc1eb1eb506ce2da81b2843307b410c432183e20c8218fc1f1063d0c8e0f88322863b07c418e421d83da0872147c1ef051d0a560f78294852307bc148441188061042209c4030825105620184148a2313ec28841ff83d607fa24dc5b30935143e27d850e8a1713ec28541b78b6a06da0d7c5b5035d06d62da81b4894316cc250449f8b66127a24cc5b3093112762d9849c840707ac10141fd83d607f2007c873001d20ee440886a901f220440747a791021e9a3e0c8810f81209643388248fb7219c3ed47a190ce1e823c4c87b0f1120e643d88788aef220c2bb48239106208a404c809110d205e404885a902b202440a4429908210a23cdc8410f351fd643187f48f53218c3d44577907e15da294c83b0a511e2641c85288853205c214400f8f12003a7e5c621043f07b410f4fc982a606c62da81b09f8f153c2dcc5b10b713f160c881cb8396055c0e143df89fa0f7a245c0370915002e0fa800a9f2707d47c9432583ee0c9272dc1f71cb53c5e0fb8f16883b101c20e4423880e108a36ac5010da904c62818130841f07cc107422f83ea08ba118c1f504610a760fb829c845b07d4116422b83ea08aa114c1f50451146e27e851a8a2f13f428b4475881611d220fc407083d10862038420854b07dc152429f83ee0a7a151c1f705450a860fb82a0866307e41984fb38abe)) (q (ReplayFast.packedGroup 6 0x18e44a645c79f5e3f2445744819ea2210c512877f12d90f3e849808086a718dc0108019080e23b404684650c72238a0bdc23b03f61cf43b9866500060c6c79d87150e2214e429a852f1ee20fd41a383490dfa1d7434990a1063e05ec0ec81330c6e1cf455f8cc5033e07842c6848108161194786865b1152236c47588e711be0dfc65e417b82f6023218fc01f00423d9a16bc1fb0e7a1dcc006866500060c6c79d87150a6a1a8c16b8319072a0d1c1a483fb0dfa1d74349846d033e163216bc2d7022e36c216bc2af022e361a006c00306361cf43b98f3b07fa0fe41ca8397063e1994191800d0f6a424c04082d71cb237bc1578e9685af0b5c6f282ab1c050c8e30a90a1041d0c7e3b1875f0b4e0d04237831f0646384c15c8e0286470ad415b8eda863f37bc75482bb1d2d0c7630a820e85af0ad4154836b1ce9003611d82411bdd000e39e85af0ec60b2455f8f3b0e221c5439e85af0ec63a942e48f71040a1d84862868b0d1a1bfc3b986652142215c153874f000600347118e1f1c3a37447178e20801b0c6c1de8763054e1d3c00682d71bca39d42fd823b11e50b5e1ac85cb0752378c11d88db11ba3c2a006c31b077a3a0c85d87ce80070c6c1de8abf1e761c4438a873d0b5e1d8c75285c91ee208143b090c50d161a3437f87730cca428442b82a70e9e003416b800319fa1b0c147c28f1c21000e361800285230eb41d98e428007394472480031bb5003618d83bd0b921994153874f063a003485d85cb051e0d6472880031c910a3e76c8ef30007181c001400d8bf6000c1a987bf1efa3d8400683b31c8608ec2e38d2d094a1a8a006c2910b9e0c7c191800d051e1a8c25283cf06b208ec2e38d2c879f390c1768d0c86a717ec24681ff007208ec7224291852a0a4404d86a3094a34b41738d0c80070eb41e58e150ffa1fec7ae8f7d091a000c14a431d8b921994153874f1a920eb41e583cf0ffa1fec3f28f7d052a0a44006809b063a1a8c25283531a0535267018dd719fb0ecc3e7c3590b97248c4928f0a8b9307d411780211e150f3e2e785cb075a0f2c3fe87fb0fca1f3c7be8323063e003414786a3045612941a98dd91a06084c7aa435386b20bb467e42d79d4a431415383cf05ae173c2e48e071c1e0eb41e587fd0fca0c8c18f812506a635241a18dfe8b93173c2e482a71c2a3b7c76b8039076612343df8f6104560c7c1ac8e469c2b173c2e483ad07961ff47ae87e5091a001419143cf9df23b8c70a80390c0e123485d83ce9d4b0e5418883f89c5f0ea41e585fb00721ff47ae848c85af0a9c16783f9072a0b5c3628ea485af0ecc86383cb0ff63df414882d705ce08ac71750c78d8a3a6a862c2cd06820fe2861c77f127d43063bf88d0a17f009c7b350bd8efe24f285dd0bb07660ea473d50bb9db20eb474150b98f46212a85bd007109f150c427507f862a41fa85ac665062e1a4c10286a31cf613843618e78a167137c2de50b183ce1982857c2a70f6542b68328652a1571dfc49540818ce20a7a03ec08100fa00aa6e9c2471ba542a64a1892f0a9a2472853c77f168142963bf8b6ea1471dfc58650a1802e00647b3501f8c5e407a4c3c4db099e261a84fc49d0adf15bc2dc509d8ee61dd438a8cb68ae715cc3c4509b8bc2179c35150998baa1a8a84bc2310e2a18bc3bb50958b521452849c3bd0782067415050918afa15fc1e143af8ab20eba847c3e907f942363048284a1173d9c3ba5089813e038a221c4d708851e363a4878ca10f161c24950858332071206dc43101b612b2841c31720fd3ede05d8fb6a10307348405031a0621042840c5af210105760ae8f08a10306440d5507f83ba0ff2786c6651e1941f63cd8858a0f7129427a507988d61272836c15120d90c9e0b0832697cf167c5f350758a8e1544525505d83861704732c52f0a6233720e1c57f0afa0fa40e185b387d21dc2277c55f09de1712294c5b3084e14a25f3c4ed0b8521f62f2869290ef198c3f748759e2a401a41bd05d036d20d60cb81aa88fb165c207847c82db109c0b6482f8e8e1dda3cac57d0ee115361ea828d1cc9147615482b7056a39f2288c2af05623a7a21dc12702cd10de2a6907482e313ec21b882f106a3c9441b879510ee05c421d872488f7053c5f38fae888701c420b44398b2e11ac22186b708f510de27d851d0a2210e40b887ad0f2a20dc43e8436887310e421f883710ea1c920b6c07102d941de0a98151141d41d62a3855514c1112e22b844b0a7d41ce31486270a7d41c6838906f0a9a15542a88a4ca0e3150c2a48545149941be531854f17a54196305906491e723cc0ff506d829e2a3220cc2c91f01052620c814907bd213e4278a24936f01bc4db506b8c5608c2834c7971629419e1df90068de316842b086f0a0cb18243af50638e7a1c2c3b0876f0b56218a830c30701f5417e33882a08fcf19ac3f35057a06a415a82ecfeb093d3e661c08f98a0b7028c150503da09a16bc39e87630c22065c1f18f1d07863cec33281f70a6a3d9c81cc40b0b1940de30c8702886f10dc3924f638df2042a512c5910b7111be0f0846e92071cf41f88f630ee51bc639e870b1ee21dbc1f88fa10e6e1d8c37886e50c4a411a237ca25120611ba585c6451f5523063bf8b3288df11bc4608901144e23fc59c9039163a07340ee807109b229f43bc9037166e) (ReplayFast.packedGroup 6 0x1b344924baf8c0a2b2e36786dc958308b401085f09207014c4814a2580ba18bc116492d80a6087a492c05505ee240a491c3950505240e311821c91e705ac51048ed8a862892475c35515a9237640b87d291b718bc7c948d78ad21cda0bac175087522be03480630959201e2b181e703090db629e876f0ee218bc1b682308fcb133c3f247fb897613045d847e5898613545d745cb8cca1a3a28ac55b0b4e1bcc28a404188aa1834020842288fb151423e45c98c12184439741298252029c015454d81460a921afc0410c1a115421043538cd61854163869285af18ec31c8ade80071cf4001886e852325cc49588e912320a1631d837d042638f2001c5af000607641cb83fa8287050c28b400d91da1dfc474400380061cf40068fa508163cec29a858d0e2a14e42978f710b921dcc66284070032102c2f380270bb200843498ea5040a0a1418a808d0d46037c23284f909590a160d083fc80071cf40068fa51e7617643b9868d000640f42e540038d1a1cf40068fa51e761d8400c85d9000614f42978f71157e0a14107833b084a0d041a283bd07f60fe42e48271030e11bc854877f125624fc2a68918850b1cf40068fa508163cec29a858d0ec2008400187150a7214bc7b88abf03420fec1fe835f066e030c1ca8397215a0a441a98d9e801b1cf4142800d0ff6005c01280cd0b5e123c3b1400d85ae41fc79d87151ee20c44856800c85af0a140fb81f3002e176c39e82d3084a3dea142c1f303ea176c0018f3b0e2a14e42978f7105ae1fec18a83fd03d2044408c84610ca20a143f285cf11d61dfc47347fb8bd2176c39e85af0ec6030c34942d79e761c547b887fb215a3a9400b802505ae03323fdc00d1d4a17a42ed873d0ff61a4c43747fb801a0b5e39e85ab0ec63cec29a8361072a06841fd400d80061f9436280030fca07dc0fc83bd03e607d43fd82d71bbe37dc6fc8dd505ce003448547fb83ee07e41de8abf11b6237c3fd8f7111d607e40018f3b0a5e3a443918eb70efe0fd433088e68ff70f5446b42d78fca005c0fa81f9003e08ec16b8251011a0e5c71b47e583ee07e41de81f51c723aec75f8e6707560b9c48547cf8c26185c3af45cf8b9e093412082571921173e2e78253047632722e7cdd319250f762d586890ec50f3e6468d79047235a216ec7b50c763d2a16bc2d704a608ec64f42d79c7208e465f42919abe35c411d8d9e851f12b4351417b869e04ae0958330801b37e41d58dde8007000c39e87730902199400681f7207a0a8c0138fa4801b0c6c1de8f710e7a1dcc79d87150902000c006852f02f6250c2ec86650d261a8c2d590b3218505ee0bd904c83e3040c08d84ac82f70c6c1de8f710e7a1dcc79d87150902000c332800d0a5e1bf43ae8f6712821a4c35190b32179003639e87730902199400680031e762afc1d381f1063e172c84b817a83e317642ed8fa482f70a4470f83a91c39003639e886f00063cec38a85350e7a1dcc7b88665001a41943288205063e1a4c1ca85ab07f60fe418b86a308da3c840dc858c801b1cf43b98665001a0d64001831b1e761c543888f71157e05ec1ca85c7079e1a4c1de828f07660ea485d8e6b0e4624b44978f0c82f71cf43b98665001a0d64001831b1e761c543888f71157e0c8c0f883fb07f20d241e786fd077a1a4c14783b3075242ec6f190b502f50a3e49189251e1907c679d80030e7a1dcc3328323001a0d6418d852f1ee22afc0f883cf07ea0ef4330828f21761fea147c35905ba0ecc1d48de304760a3c56941f1801a0d647b88abf03e240f416b82dd85ba2b2a16bcf3b0e7a1dcc001800d0cca0c8c1d482d7068708ec1208dec85bb18ec5b842d787fa00341ac80031e761c54388873d0ee63dc455f88db11ba2b4c78689030b420a3e3bf8ad083e3000c39e842505ae3cec3b98665064607c46f98e9d055e397c81e836a83e3000c39e842505ae3cec3b98665064600341ac831b05ba0a3c70483a905560f746f4880706d61f947bb81f10ec20d0c6a5428f957e08d4560400d80063cec38a873d0ee63dc400684810cca0a3c2e783f9072a0c8c1028ed91d4e0ad470845cf801a1204147873d0ee61994001831b1e761c5429a852f1ee22afc1e785cf21420c7c34987cf0b560e5418b83fb0d4611b4859858d115e194479081b983721ff2457c31b077a42ec76783550ff742945b845cfa0ca18542e7428f8e7a1dcc332842500060c6c3a782d7079e1fec83286150c260a3c74147fb9e761cf43b98665063e0c6c1de80030e2a1c4429a8f710d2616ac3b086ff0ff642ec1028651072a0c5c1fd86a308de11b479081d30b1a1ff605380de8ff723dc47c8f0c8f9f42b410785cf9d0638441578ed88b9707dc33890bf0545120639e886e85af0ff41fc839708dd003639e886f001a000c79d873d0ee6199416b8481062e0c8c3da8245047637f41fa8d648b93078433042d78e7a1dcc18d8003001a19941e782d71e76120418b832302361b0c70744819e761c5439e8773001a1994351831b000614bc18c839507f6171c34985ab2166076479d873d0ee600340018319072a0fec7b88cc50901171e10586fd0691120638a86650d460c6c38885390a6a14bc39e8abf209a16bc7b986fd0d260c7c236858d031a067c0ca834701be07cc79084ad104a41c425a85c90902171c86045c992e6)))) (q (q (ReplayFast.packedGroup 6 0x1c45664131832604c2813c3e307f53e967d28e889e13034417f80f8824f064478481c5013e049a800c4652002118a7f3cfe71bf2118a810c52f1fdd3cbe0ec81411e5d0fde2b383f6a02710ac06c43f780760fdc1bb811304ca01740484ff190961344405482f895e12cc21584f88b9718442e5882f0d1d322e3a48f430785220e645855911053f96412902c9efb0f8c0cb8749078607640a083971efa0fdc051902d0582417a7f0c763059e3c127ebc1f3068d0ed614683b49f93082c1a74fad8c7218ec4d34fa98d3a41e2760c0110026037a75ec46b01a606bc7f5849a9c73168c2ab8e389d7337d42888e609a333b2473783ad1d71341669a8d05055e3462734ce691d0a3b041d68eda9cd33af473e83a91cd13af61d983ab1d793e9673787211d1902f620484ff0a7d02ce05980bd00553e66295853703093df629790269ef710b40354f7788ce118430688569ee7064c0fc83310bd63c9a7aec4d3099e12ec4fb4f4b869e0d1c36883308fc3065c3f0481f903e4082149cf4f027e0a4a7a3c5a9032e3cfe0a581aa9e6f13947f245bf8abe138c2df412782c2049c0154f118aaa3e62286c5450a1939662aa8e589a130e5468447fb89861fea288c2a90a213c3621b906e9e0f054c8284ef38aaa3f82214c55b1fe1101620284289d9f168c79f45138c2e144a75fc62504090db6033836c82eb016c0ba4ebb8aaa41d275bc0a9053908062b08fa083d707ac100412f83ee04ba2f9c1570be520862d188208b3b155c2ce41db83b6383a753c5632161075e0eb905c9d2f16847eb46f18de21e1a748c1e7110117ce0e9856c894f13f42f940ab8b1a02ac253482183be3cda2cdc46b0b362082733c34f068e1b443814e598e0e0dfc39241c183320702728c07120c1391620385a91c73052c28b4e378dea1d7a437c73d0ba221ba6f9c1dd1be538be0cb83e32085050e2d481429be70c542004ddb845e11a2697c3a50e16235a653c5af02961bfc7d4496f84e2083a2e8c5e70bb23c422e7c58b0ec511a62e785d108d2376c1258ca6882f01bc20b494d877216324a4c5af081613fc4a644c99d3234bc16c8e76897f12fc25c84c9129512fe4ab84bf1291050e2ae8142810f101c20480870ace11822e8c5cf197237cc11c8e30852317c400682910efa17442f8891912dd388e1398f069a0f09cc7c1496f9f7a000c1f483e307a62afc497896d128623440a9896f031e213a4b7c4db099e2284061895e92331cf421245d192f21c2c1cc85d112de246429885690aca22f44aa84d51a0e336446a4d078b221e5c7118946923325bc3cb894707321c2c27f80290812008429f8fa10dae31dc46a8d071232059c716c3e707f524662c88543123224c480387b71ea23c94421850f0b7204cc26a84db0306255404388a49a0f23544b785910f2e251c68388bd03ba229426d8e23909a247a683c1e31232229449884db216d31de1f48ac1839a0fea48cc56909fe1024387815b0a7d213e42781b0852317c448c8290929b1d0c0cb858c923300344b98ac103b224640e688ce923324640ee889e923306b445b8797127e1c2c1cc8977080e006427f80290812009c01080eb0a32341c71188e9011a0c344a6856508c214fc0b383e707f21dd47a3891901a20f6463b494d91d2253432a863d19720fcc66b83d91231388e38583991c5a193c0478e23040e3a9418883e704620a02716c3990e6e15940478d091c4711bc348867d078e333a684c20706220a2a683c07100de2534474856520812b060068fbd12e5257637a87ab8ad20e7c7d042918be20a440068973073200a41fd835d8f2e0f9c19842918be200344b987970be200344b9829106ba17c449f800d12e60e64013802112320a943d58901062a0c4444f88e915820f9c1f4892b119e037c10980d11a1a341c1d68d088f570a9c14687ab0dea0d24783827302151eae15389770d220f1c33e8e7c86bb0e641fd42918be200344b98399080100362058409004e00843bf877912ee000c1f483e3119e0a9448c82911c4600341ae869d12c612cc25580df021a043c20042918efe1de44bb80031232008455f823107d2233c38d840b08121a6c84d835d019e0344256889f09c213944ae8651129a1eac1f7831705211eae48c873d080e38b4207842512d50d763bf877912ee000c1f1893f07d2233c0c78abf2156054c48c83d3036e1eec7bf8e2f001a1eac200400d8efe1de44bb800307d2233c55f90ab02a60f8c49f818f07a606dc3dc87ed0e0e246438d8379072a0d74109800c9c5f0bf417c82fb051a084c480831111d1388e2058409019e035c25989628f572464467802700420fc41f981dd03b2227c06f88b701a20c1c1bf8d1a88e7028c3d540d981b211cc2564e218b961a3c333876e8b3b167428b45138a26108a70fc64520253856312866d0be138462b186609c1f168c4cf4dff83b210026fec011003603326fcc0470c263dea48fc91f124217c26fbc62b04b6183c1078011045937be14e829f0026377a553c0d5154d10660518418908307b4420431d808a0c726efc5d5041d3766051829c9bab01141074dd38c5608aa6e8c18f1f5d367e30782771ae300fc1074d5f8f361f1a6a5c45b0121352602e822e9a0718bc1154cfd80c608a265fc05d0459327e02e8228993b0174648c62b045924961cc8fac8d9b) (q (ReplayFast.packedGroup 6 0x1c4438a877f227a1cf42db814f00060f4c2d687630d0a0f742a7913712360a42486c1971ee500362ec800c894f19d425341718aa605c221cc4c10871236613a88d882bf15140af400d8bc20032221cfc710961e8c0a780eb225e1274221890b0be23d8c70f80cb06320fe2485c9332246242a221c3790746110c20b8ad6893b24d4891890c893744f4385854f029e2cfc3dc8f510f5e210c24d8565093a2e8c1f383f10e6e193c576859509b63f1a576caed22622e025d1c5650e161dd43b887470d46190c1cc8736893b15947a888430e16034c2629053093a16e434d87450e8e16543ba83f10e6e1924321869d123d126e59f8f51108644f42a7849b09b616e447685950a322f3224dcf511086034c262849b20a616e42ca869d16a12cfe89e870b029e44bc5d1818f1e46401c6e881af07a6034c3ba87710e8e2cfc35183910c4a18bc7b687369747136c884877d174544260a780d3035e06d42b883d31f8e1dd4421869b221144f62a7814f0efe45140c7914d227a3f7c7909135019e06bc8a4cf511086136c2dc513da29a4514075877f2292453c262913ca29f3d444218fc7213e44d28a4c14f229145368a2877f09b645343dd8f510f42210c7e385951776448c5b5514d9e46452e3be8b6aa293063c7f681aea28b44bc7cdc77f0efa2eb207bd12f0efe2e4c8a284d70a96212c3d180f701a22d32373c55b0a9e1b9c3848c970e6604cc7cd449b89ae034c24d514780de2b5a8a2cb9300e2291a7f6c0d301a22d7241bc69b0a3d1f763a490168aeb1f743dd451f8ee20f4c06984c5093a148c28f8fed0aea20da24dc4270935450e26285268a2f16b42438516a28318bc3514add935a01c456e513f8c861cda89ec4db13f144ee4d8807115c144e63be8a06a26f130c06b869d20a606d2897c74907c644bc3b951358b2a16445eb4fc9872a3f22898c06f226144ce26d887a992f156c64b40fd819603f4186830b0f6944c61bd81729f9b0084013840901be12b2293c8271ea2034c0da81b30a4e3f32794c615040e1a4a1cdc39b1e51404e27290129e5b103c7965105808a4412816c749032e0f0c7a183250a6a40b281cc4ff207140de5008f2316c93bc681b83469d033bc474082ad1d4544be0cb80cb064a0f0a7ebc1f91fad1ea63d48810a25b140c28083309e53022c794512b81ae27ea234c0950cb211a2894c489090612aa893c80f10a9449618380d11a41400e0698b6c826304fc0984a3994722afc52f4b6da006149c24f4b47968e3c1c5b6512381a23942791c18f1e4540ae23684dd2055448638887151e1e1d8a88fc07101f515be2c9884c89371eec7a8882b108615bc24d4f9b86f23e6a88ac3d9222944761ec911b8366402e17c8f7f0f7528b60c790071ba206cc0688a2c893b1dbc3b8869b07a6414c0d985710aea16e4805849ca01f164c80751198ae216e288bc71707ce1dd288ac2ff051a0be284fc14b075d414e3dd8f511056210c84f4f2381a2414a2f1c5e31e453e7e1588d849ef718040ff40e78f0a039a289c04b0a25240e11f89028447088c7bd4ca783f207dc1de451b82961bfc28d8ca69f17054c1ed8f8a910b054c1ed888504263e7a888c4c1084e035c88851138bba1a425c6c4d509862e32888c3d90d3a20da887c14f1e2a06ba886c0590055442e0a781531481377e018820293e728044f4840f13e52d7e2439028858b011405182c51bbe0a8239ccb5f01a6272a2bbc57703650e3e1c78738896f018c06f4499896e1262884c8272005441e20785470b2e142a87fd0ff0b1944161629092a20718dc80043eb8e2e0fac8164a3181a228c2880c6fd0dda17c2518c0d3146143de2af90f6a1ff1d2464583c30cea11d287ec5350edd43ee2e986a28e63102439850f98f3e03ea75ec79f01f120a62138828904703443d08e50903f208c40f45779ea603e2292c30b01f912f6412876e88d716d423580d3097a3af40d785250aee1eda87bc4e30b793d0e7a1818aa1eb18243284feb81a606bc7f59078a1e71c543bb50f181820c92877c68308253ea625d80d71f5143b625d80d7036e3fac7d4442f846210bc31784b2a1d717642f08652a17f174c85f45e38bb6178c32850e98bb2178432850e78502002c14550e580e6133431f850ca1c7176c2f18652a1c3027c86e4ab7956e024286fc2711f0d437602c80de9317286c039898aa1b70e5418b90cea1b30e541888400a1af013480850d5881e370a869c66b054943467688fdd198d433e0f08400a15b1e1485650cd8baa177432950cb88b61962864c089051105ee0bd8348a157027c06f451b8b52146c55d90ab1ffd431e114822b00ce0a5a862c1a30b19129e05782a4885b10b4253487d8bae21f2810c3e320421702567c06f191928ee51d838106fe2b3a861c1970e920f0a860c0d1060e03e285fc5dd0d1d28ee50d837d147542f6216807f08c942ee02c808c991f323c6d550b78baa17943814c8f9a8a05ac64750098582424a30bc617201142d61838b40a1671c5c3ba50b1859e1a52151cf59014616343a382a2a1571844309851aa153175c2f2868ea14b0f1c52250a1885a119a849c0a301990a6614c83c2a0cf2bd48338f10a0ff16a42c6507587c60ff2838c5a90a3541be1f18f1c8f7b1ef4145506187b2374282ecb7900e2274a828c3e707f11ef63de808ea087) (ReplayFast.packedGroup 6 0x42a56ec70b0ee9292e3158f92879b180c1e6498b93162b7403a806f13c5262e4c58a4a96bb18342114aed88f210f4208483f889e1072366c601006a1b3441f49c3854e1a4a1e6c50907620f34371486d80d208b232fc44b0cb10d96367812510d90826298836504110ea614a8db107520ecc6c2429587520eb46c3422f8cbe0a52104c209045e019c29f46cd8f8e1424877445588aa2bb2101c6cd0405125e078849713852d6600d801301212d466ca82351ae92d2600d8013011906060c0845d012904de0928136968f1cb422b8658967f1b3c190490b8066242c03b418986aa062257dc23704052bb6306865694bb154c79c4a398b2613447e34a2d87d2000a4cfc0d301f63af24b2c1e7133d254e64186c519191d9e09285090d9e04dc3b386e0882b04dc3d48414826b049409a494f9266400427c4945804e00640664941804a005c06649338aca158427c447188e212ca48fd0bf040924563bf891492371df455849158efa2bda485cd5f03d523ee3bc8aae91732ac43be8aac90831de45c440a981520a9207cd0b901f120de145828300ba08c20c4c8511ec224b42e68320825306240c28059007a04a2411c18f02a60f5c0db4127834a049a407c5f91082104440787cc901709e40bf808c8ffb358c1548d848ed31d2487f455d839a1da20a2c55d02891da60c885a91e7d1bde582877f160d14a603985288dcf0e2c1fd46db87ce1c5c2ad88fa8ceb084c17d4431895612bc21880de8ae315a4399421d80aa0b7c10e41c5832207122a5c673053d149e26c8e508a4b135c88f452389a2406c783451f8e0e0df47c545178e921dba24dc43f08210ede1db8f1689332bfc3bc8b091c22198439e85a1110213bc75d852f0b862c0c57e876f096a139c31c840f0d362c0424c84271f4d110e33a82a086973bc41a5443b8f5634bc3b887750da2182c70a437382ca0dca07bc1d901ed0c2e3248643196d06ce0da81b30a46446207dc8271ea2400a07bc4db01ee1c2c04b912f0b5a03ec21d874f0e7a2afc7b8904d1472405c1e983f107e61d8c37981530cca0c2a21dc09701ee03ec3be8a5e81f71c2c07d873d106e405a07dc70b01f6210c47680970a321df453240fb81a63d44413852707a61dd434d8b6c81ef076404b877f0b5a22e445d8a5d01ee1cf41ee87630d0a28d47b3869d0a3d03de04b877f14ba025c3bf8a6b0b2a13148978a47146a0f64293884311da152c531909f149d025e075912f035a16b40b4814f01ee1c2c04b873d157e3dc43b090170ec60f4c1f883f30de61a6c332851f06161a8421d84db01f510ee2368f2109ba3f3434c80fd803e009406f40fb82d216dc07b80970e7a405c897814f0e162afc7b883d307e20fcc2d687610de61d8c332869b0a3e0c2c350868d08de1b941ee80fd0f763d443d08f7f108623b421d80d105fe445407d8071171d10ee48a829081fb44bc0b4814f01ee1c2c04b8abf0e7a405c7b883d307e20fcc2d687610de61d8c332869b0a3e0c2c372854f1f5e28b42b880fd0b710c2e07585b7035a039435186250e6e159427b84db06163d4442188ed224a2d62185c1b5145a03445a44097835a03ac07b870b029e126c1858f211fbe159406780970ee20f4c1f383f1036a1cdc3dc8f510c9e1ebc42184db0a9e3f1c476859515e244c45c240978b06025c806430b89b60c2a20dce1f0e6d0c2e0d685b702d203dc24d870b08da053c2d68443031e0c2c1e983e707e2374442787bb1ea21e844218fc70b2a14943b785830db61da42ad841b0e6e1bdc31484b30956156c39b90730a2e018421d46db8a322d92292c44306160f4c6e88f5110863f1c2ca87bb1efe1e843dc87af029e063c427816901ee126c2d6869b0d3e1a8429285d70836032c36d846f01a24452292c6a10d3e1494891895512a62ed437385f08a4b247c3738b648617110c07585b701ee126c38585ad0ee21dd43a287470d420c2c7e388ed0b2a14943dd87a10db61bdc20d8769a2462ed237bc7470e8a448c4a982908db7247c20d8b648a4b418481b841b123d0c2e24d80f70e161dd435087710886210c7a890610a4a16b420d8169019611bc18586db00e21df45a846db9016212a20dc6f7083514963a387450efa247a221c54f225e110c1e983e70db616e4421884b1ea21e8c5a380712246032c2928afa8db7053c2b8859503622d3c5ca849d90461eea07ec0f7202e1c2c89785ad1086212c7a887a31f5e2d1c24e890b031a01c4412837101fa14ac3258736888703dc24d870b225e16b43b887750b161d143a386a1088616542c88945128e2e9c36d8cb70837156c20d40f789b605a489e873d035a03ac2d6800307ba1d8c342893308da1da43b7869b0d1a0f4c0a7912f0efe03dc7908fdf019e11bc0da87bb1ea23dfc42188ed174a44545b140f7926644f439e85b7035a03ac2d6800307ba1d8c342846d0ed21dbc35083d30ec21dfc07b8dd10f761e8437682911236448c4a740f782d224cc89e873d035a03ac2d6800307ba1d8c342846d0ed21dbc3508761225e1dfc4a1894101ee17c42c886eb17491da6297853d0a6a14e418f876d0ed21ff42594933a27a16b439e87630d1a000c1e9814f225e1dfc7f681b50f763dfc499876f0d36147c5968ba1222a2d72499c77f227a1cf42db85ad0ec61a141ee87150e2224cc4b282909267))) (q (q (ReplayFast.packedGroup 6 0x3522245cf831b1a00dc37043b1854e3e12110c13b1b1204dc21a8b6d1ab608cc6c282b91afe09c412d8c811ada00cc0298acb16da356c6c282b91afe09cc6c6825b1ada188409d8d8904e23204119883b1b25062601b83b082772db46ad82a70c3604ec6408d9f12de062209dc2211b062db46ad82a71eca08cc09b84350276364c1a2833b1a8236146c0802f02d60ae40928d7f04b635b4029885484432db46ad82a71eca09bc35d413b96da356c1538f65027635b412d82610313122c6bf413b8bfa2db46ad82a71eca08cc09b843500a604ec6a0802f02d601e43ce88171b0a0ae46bf82731b1a1c841104145824a062209dc5fd16da356c1538f65046604dc21a83391b0a360415c83551afe09cc6c687210c4223747e5413796da356c09d8c810d762aec119827304b609bc6c68d6d1b0617d43108b051b12186c02684230a0a04dc6c98721028a0ce46c28d810eb20d54371892d0a2721444344145809a186c09b8d930e42108c7c485a5028a350464b816b0f92293a09bc04d0c36108c2828513067635046c0802f02d6049409b81890f492c1635d8b6d1ab62aec1398d8d04b635b4310813b1902014c1378d83046600cc21f8d851076364c565c345067635046c0816b024a215603c81890f3120ee21f85f50e421d6408486411a82215419c883b1596360255dcb6d1ab60a9c55d8f831b192aee09d8c8116da356c1538f651b1219e421f8abb068a364c19f8d851b061d6412c875f15c52aee09d8c8116da356c1538f651b1210fc01986bb0dc23502408c0530c42091c10f46e19eca36242ff8f871b2614241d88811041a36143ac86e30dc21c843678d830666360235dcd7f05723612245c6bb1b1904ee5b68d5b054e367c6c6813b0d7635fa09dcb6d1ab60a9c01f896f04e2186430d8d931b12044c5ac8095019a05a40a084771a82122c01b8509027505e602d817901191f262438b048c0b356c6b582b31ac50ece302843f04a60ecc3e287c9041a205c36e85cd0c81108602384211576215a585cb0b16db0aec7cf4b0b9b1e0abc6dc496f807e25ba582c4411b152c06320907d00f1237646e86408ffb1ea46d787231b951ea638f871d1b511d062f286968ceb1d04580867505561ff209dc7a902752c0e153869496031d046bf8d5b056a36123a0cb01054e2bfc0228615019a300434a86930b5e1d047814b01854e01140668aff063a2c040d48b050556300c5814b05854e0c746028b039e06199c7944b01854e0114066819515fe3d3c34a4aff95fe2c046c782ab1b712c0615c82ad1b092bfe6bf8d990566365257ec509006e0d92389c5650e250e4e2b2870f07264102560c3270a7d29ee2c19016947730d4619835518290ca639f832883a301ec7db41c18e163fba0abc15703a20702511cf2309a2406a14cc2070531280637a875f09222d8c585810a93ff052c7ab49b5881e1a046e244bd873215943858fa10e6e1be4374830b097921ce0f083fc90cf078444045f983f207d41b7449b8bf2126a415ce7b1c920ba4699481f98f210fc69d481b8456340c87946759afe36541578d5c8ae7182434744a18f7620ac3dc85b5084e035c2b984a0873f0c0c33a413d82aa04f41cf48198dea0e6471b8b6320c5056e0ec815a8a1b056443944998ba6444a1d9c6051bbd0d661d982e706b22cf223acf2b094611d213ccb0503c2383c51182791f66167c57e855317ce17042e189b50ac212d426f8071160e2c0431c84271f4620647a8882710ce075c53d427995fe383c51187d5160e155424c89b509a627fc58485a111023fec5818afd0b2e18e420780710a1a09e479681330dae207c40d49ff8faa1de458349fd844a152c040876e8a2327f428e85111cad27f66f68e0b055a378a1fbc55b0b4e189a0adc15b072e3dac797852f07ed27d603785491e2a37424f6c1411e5e437c1a349e38ef22da24ebc3e107ca0cc247ec72311f9273612782431bad27163128665052126b672382371c0d04ae1f18abf0255265e39e90ac91fb1c7c776429986223424141805d212d066e015819b053113361f387170a7e104e2c1877084f313340afc40f02bd05f60e88fb0821300bc2fb843f0a12104c8938640807b05f401e8279021242ea0e7c73d0b5e06440e786610a5614bc298876f0156114a0e3c1c707c6000c47e8a0091330f8456041c7838e27f42d189c5038e27f40f081c713fa22644e68ea5135a075c4cb89d707b225942e08f351ff6170c295852f0a6227fc4f1898b012a197c31f8cd6939b071c4fe81d7132e275c4b2818f11320f9c4e689ed1e6a43644ff89ad14761c1c44249ed838e07844fe4899838e27f43e1889913ea27b24dcc5a11371226647e8899140127d60e389fd0a5e23f450085a108ee26e639e8be51ebe326247ec8fd0ef227fa47ec1c7100a27f20e3c77d0efe28047de89fe824f0fa40e68191038606ac0a3812682530fa40e981570396071c66e852f02510ed639d83c70769226e7ec85f090bb1404412481383b2217406380b7102521760a0839f873e2172313c76102161ccc3138faa82df05441bf816e8b9f16bc2e74899938a23f434d873d0b5e226c44c8a2d207a413455f80030ec60f744cb89d7139a0f4c34689b9051a0c04376882513ea035c805882291fb1cf444c889b0b5e448464c477791fa1dda5b1c6f90c12) (ReplayFast.packedGroup 6 0x16c447688431ea2401c58883e70ee2162c5848163087618ca094d0350f2e2c642c8850509b604a454088ed10863d447918b0882531c2c48389090b620fa409485b3145611bc2b88fc7038a0ffc590884b019e0bf43d1852482c728ac237884d02c62a0217cc13d05f22cd41ee851916750f763bf80a685f3029c7de904d0dfe2302142c5930a45029e09e8b39145a029a095c0330935029e09e8b391f7a04f459c873d014e1dc41e9876f166e29f42d88abf0dee2c3420682f9164a04ac3da8d03132e0a1217cc13d16721cf42128b310a8e2afc586870702a61a6c24f8b15031e240447f85b10b560f743b187610cf219943769101104a27143178b2b01ae06dc3dc87bb09421fb47bf8865163a147c3da850713760c1c26386cb05f21c8c1ad83ad1a4d141e18b90c8881b2cdc09e8b390e7a10945988547157e2c343838a7d02a61bdc053877107a61dbc34d849f162a063c48088ff0b62033c80f81b70f721fb428f87b502562c942d583dd0ec61d843768825138a2cac07284a1062e432458e412b827a2ce455f8b0d02a61cf43b883d30ede127c58a818f120223fc2d8847721da2cac350869f22021d7c431887d1f9204ac2e340a7966e127c58a8a7d031e04f459c873d120223fc297853d0a6a14e438b87150e222c341eb815300061bdc3b684251662141c78780a720990e6e0f19014814f29f40a98b2521da2cac2cb8547120223fc36b91010eba1e0c33484ab0966033c05381b70f6e1ee479288390fda143c28591070a3e04cc2068b1d0f6a0e6c2728a2721ba440c72c4507962a063c48088ff0ebe1d8c880857b0b5619dc5928eb721da12cc595449f827a40f459c413d8e9e415c3be813c867b00840148167017904f6385813d0b620cf4283849f137615d4237835c8aeb16c419e8fa10aca2c7438585071f2a042c09e8a2704f21ed403a846f0f2e399458a8a7d07b215d41bd8e2d161915d63da85b10aea18ac115822d07ce0174661457584f216c42ba8213161a182e1f383768aeb39043a98e3a893f09e409e8a270b620cf40858fa10aca2c7424f80eb0e16141c18c846f0f2e0ffc2ba8b14893f240447f864b10e215d4834433d84f204f4513833d1376240447f870b0b620c1c24f8b1d0aca15c439b87710c86193c1f387b504560c64586821306f6389a24fc279027a289c19e89bb0c161e5c58a890111fe1c2c2ba87710e8e127c59586a11091127e26c82790d36109c06a849f105a1e8c293460b867a26ec09e8a2704f2240447f870b0b622b7480b8517162a15c458e857587a613641f48a7d031e448c7a98fae8ae31c2c2b2830b0e6d10a66648cad05e231ca19ec6fb027a16c423783fb027a1bec23785b1067a1ed41aec31708010cf61f38b0d06ba17743cb829f162a04f437d846f144e09e43a785b106f6084c7ed8429202e15f42c580c303562c9419e867b1a3110a6312862f1c7a1adc71f435d84f2240447f870b06ba1ed437c86e9196e405c3b883050d3620941e983e907ce1e5c5958a7d161a2c5406b82130aea208a1aec317027a1c2c2d88401085211ba09ec77d10e616c438588d711fe24042b8860b10e204f44f6835c90ef2734651435d8b6237fa09ec6e906ba076409e48738e9e415a438c70b15ba41643b848699c5234741748e5690b3340c53d90c68b630e642d8441f8426386c71483ad1c490d8e1b18d028097012c20f48178a9e1b760a891308b6316c436e83950f6a205c31d8b3690773e2c43b8f068b631dfc2d847ef8456340c31887748b630e2c58788170b620e543da90350d8a000c3d28b0707de35ba331c7ef0cc6208a40bc6dd20ae0e2c36e8817072a1ed400183ef0dee265c3d28213060a38c240bd0a3161d1e961158d030e2a326236ec5b1072a1ed40ed85a30f863fec2e186dd168e0b743d28be7012a20ec40b88558ef228aa41dca29102f26dc64647a5910220342d18ffb0f920b742e181db0f6a40a43d2877914522c9c03a86b8901b2ccc3bc8b348f932c7c3bc8b208f4b43545944767961e1de458846dd8b62168c2e186dd0dc3168c2448ff68dbb1f0c29789b88d73103c66d811501291a062078cda8b6307842d886b90d021aee1f880028d730764514877b144d1a060ec8a2a8bfb134443d45b18b620fc400190348b630e541c583f507e21ed41bc887303ba073459b8b0d137629f42aa81510e0e44c437b87ad0fd23e2a2d2c0d301f643e2245c06f031e443a20ac5930b710ec63328fda826f10c4072400596da001433c8604814318347ff4005826e001415682b3054e36cc6ca8f6504e636dc05086b91b690286022811b090e404406685b10b5202840d543878a1217fc09287670d021052110c3a7066104ee3fa8386826f17fc00282ad05662db433c82a70c0a36540228137046609bc138827304b6368c6448db71aea00cc21f80530c4204ec1748cf1013e040c066847709362034341881510a221643ce892d0c820dfc03c413b887e00cc33f880e826f19e45b68605000a0acc1538f830d6e36da002cb6d054e356c09b8435027636240028d831b0a0ae46bf826f09160cfc6a0400596da356c09b8435027636242ff82210762364c1538d85008a3e0c15c8759041e36346bf85d30e42122c6a083391b021b3c36e886910e221447b086831eea35b433f8411000a00cc59f8c8106a2)) (q (ReplayFast.packedGroup 6 0x17642db82908a4b16cc0ed81e10052181407b8019004e008445d85251f6625440eb88d117ce228404780e100e2034c63845258c0a00a4319896d03c2168c4bc80f70bce17644af868f0cf6101c7fd90e912a2149420786ad1df517460f48880881b1b644b541cb87d2072a049c14f13e900a62b080290c0a17ac2ec85a303c218cc7fd90e90126103438187fd0f52372a206c1e10b463fec3708029081a1c8c2e887a9872a18e431d88e28ba306b407b84070032009c010886f1b4a03840478cef190e034c21f8894881b181437081e10b463fec87481ad01ee009c010886f01c233dc06980d71121024e2d181e10b863fec00c80210dae1c743d4839501263234206875f09121744279440d8ef222f44aa807511e100a630281d9074e17ac01485d902b60cc40a08f2f081a16bc39e8fe11e0a25bc1cb8f4a82b70f9c0ad41c587d207123d5c1cd211d1e4673c8e5d056a379a370c79103ae1ae635c877911a91ae6302879103c2168c07b8019004e008475388a71ff6231487486390d72436c44580e1011e01c463d80d511851ae60f085a31ff6231431c85c31d4e229c31988cb080e22fc03a86b90dc2231a3c8c7910efe233a3c8ccd90a7a0fa484d87748ecf1a7467d46f78b5e3fe2373c5a31ff519de2ac90948caf052c838448b8aaa0e04245464b80ea336a321c075191918fe0c791108c67155c72246238aca0e8c82041c981c6072214acdb1052a3672302c8050b6511ae0a7846a83771c2c0dd80bc882b12e420a41bb9ee206ec3c345c78b46065c81c4171833240e207bc17101ee40f44b440f781ee259c2e3877b12c5171e0b885b983c20d720b8c5b912d203dc4b3877b12c605c40eb88c8881b101c2f58397028605041a541718b7225a407b8967080e38e44b086d90bd6176438185a303c2103449381530b6a1c1c01483310032178401081db11663fec1bf894b02e204cc1a5839511ca195c049863f00ea339a2dcc0f712ce10344938707127216e44b18ea70b4222cc1bf815103ae000c464891307a6063c6e8888503c21ee44728ffb0f5e436c4a58a5d112d16e62db80f712ce15862f3800c881b103455f8968881b10344b180f70ef6259a206c3e7081902f62b080bc81ef03dc2dc44d79616181207bc39901ee31dc46444bf87d20fea07bc3a7100a258c1cc851912c217ac014818f0e1603dc493833107ae12fc3d581d913da100225fc92702a606b419e8565109e252c25f84d70186225a07bc80512c614644b085910a860e641f383fb03ba225c07b89571446244a2dcc797127116ce2f585ef0bb2179c2f08290810f12d404384be8b63160c29f40f981f216e22d2cd170e46344a2cdc5a10b79154e3c18c7c8a4b109c207859a8a0f030c34a449f990232141d68c88893b127450a8071158512760378073145d07b60f686230f2111fe64a823f1bad11be140906b0515111624e8f0681cf1cf4073441d8b1a11fc3d943298dda0ca2206c1e10dcd0e6e1f38717072215c43b8435d8b46408216ec0710aa2053c222872306b9029e2a98ab88097149424f840d014e16c40258b3b05ba26f40f48be70d2a3f0459342dd881a012c05381d714fe149416e859f12ca11bc51484df165a0d7478d8b1e86bb034c0a784d91052297216ec40d0096127c59d8525014e16c434a8b270cf607846d542798a5e1f0a025c0a70b6e09e402580858abe1f0a025c49f014e075c283804b0b4a0344292840d0f92021442a814f14ba1ec43d08526810b103424f87c9014e14942d881e712ca3a442cf880d0b66103c20e404b893e103405385b103d22f9c27788810b661f24406840f06ba21542b189650afa012c32c8785062e02141cd836d1e91012e2d880a703d22f9c2778881009625942be85630a4a103476882dd062e02141cd836d0511012e0258fdd03050d76206849f014e07a427787c9110220345f385b3081e14942d8835d0f6a196416e807521a10d7605381e90b620d7220ecda5205e107430687fc8a4b029c0f085248b4b1de44df4525814e075c24f840d0b6e171c53f86330a5e157c2b1878d0f9228a458b818f0a4a09e41ec81291d9e26f2094c14f01a204a40db4525881a171c05386330ac628a424f855f0f92075c53f852505fa16dc2d88b2d0982190c587837b0f6a0c5c4de827900e21a742d246438a6214bc55e83e721660ddc3a391408c671f0c05345c7893e10342d885c71c5a1d9a2e3c0a7093e0dfc0ed88548b671de459445758a5e1dba292c0a703c216c420045238b3e2592283c779150114163918cf68943199487d886288df029c7a6846f0b85127e053873d0b421f0c0f0904d0a5e170c3b18c990c221224431449b9c7a34ac1748e6c887707d40f98282884b06f4072440d900a029a1ffc45b09f10f761368c9c85f335e41288d5882c70774200413d9c460d22094cf530a4d029e053877f025228b409e881914fd04f6053877f0252058c09e8fbd0ded058e55f8fbd161d04f617c8129014e1dfc826873d0b5e1d8c308815300060f4c81e8543226e04f447c88f7162e2c4c80c86e5104904f60a9800307a6063c42784cf09b63ef459380c3137904a605382f9027a241c48485b1206a1c2c09489bf02c62a041f481d51cca23d20b1c163206a241c48484c309aa2cbc25e8b2082c740d43cb8b190e16241c48485910a0a) (ReplayFast.packedGroup 6 0x30741e48bef00c60882292c6b3185d0f2607580ed01e22f74614803b00ba09b46a542218c5608b4118826d06a22f741c1816b079107fe1068c1d0492308c15a81fd03fe08843008c2c8767083460e8c23056a07ec1d9844385a6012a1d9c3b31801088627e803904410ece27e8df907662f746158c27006a304c02e820d183a092461182b50bf607fc3e287f5007604440d28bf9088610d404781690711110e1068c1d0492308c15a85fb03fe1f1c3418035182607d428084ff0d5e06246178c310c5e412a1d9cc2b041a307461182b506f207ec27e806d0516151421f82219bf2309a106cc23006a304c0fa850109fe155c617862f03762f7410686650be218243088613185630c461387210ea60eca106c0351826155c61781bb17ba093c0188c23088607f43e287f5041a099c2c78dd2841b00d46098557185e06ec5ee8031049e308c22181fd0f8a08343ff87f5185a167428085031856149461385b318621c843ac8baf0442307a2d9c4fd0a56185c02384870f96408a292c0351826155c61781bb17ba00c41278c23088607f43e3879b0d0630b421f82231852038c5f780510a49167601a8c130aae30bc3178c230b36110c02585330a6e14ac18884cd1a05166e33286a28b1f0d441c1850b82d6142a2abc69b0aa3160c87e4441886a10fc2208c2716be30a22a2c031049207f43e3879b006a304c3578497185e236c5f7449780a203b403b43c9834a2fe21d3c43f15c10e26391838880ab04446004035980200d402a8355183e14041a885030662308c1d387c50ffe104c60e82b50791104e1f9841280ab300401a87c50fea1efc4288413046e0e0c0d28bf9092e05ac5ee84c517de015410c82df07e63072292c1570a1500d601a84fd0c0e18046138df9185900d657d80350a172fe4271c1a51801104e29a8412898b00ec27f8503013e443225cc4f313c230a224bc3791fad110e15d82af185905160a28798887313f483f44278042009c06f44158a860a12207c54514250f2e1e584d3099e27921e5c9df09b62ec21ddc01d0046037a100c3bb129906ee1328a24833f067c75886b71d65067e35386ad1d5d053639c80d12255039e4129018817b00342d980bd1222137c2cf85c3001a16cc05e891109be1024799810103ae05f205ec0bd124218141e540bd81ce16cc00684070b421cf481c818d033e1c2c74b81bb0a2a3dc405e84e31186245c1e9814d121e165c2a281b1081e1edc792850b0dae1aec100419f8b66039c2f085d9123a067c48b84270b36157c487865109961052213c0e7123a067c48b85b3001a17842ec84b509c6243c32884158c72103c20a419f8b66168439e9039080e067c2ce44158b66101c77c85bb0f85039e2d9800d080e006401084150f0e16843308e11123a16fc2ab80e70b8622b4487891709ce18e42078891011e01c466d441592420f2c3ea85b2881b18e464643cb8ef22472110c38507960d4411040e3813e0414252806301c50f3601b83cc841314f410443ed85ca125a1f5c033101d03de01c80f682df15540b7431d8c062bf216ec5930bf90b1e38b89fc844717fc57641e7823a202a0f2c2c70fcd06663328c7c81ff03fc870418184fe06020c4c603031105f6205819882cb05940be41df8596341a0e4c2d1063902be0578442836717e436f41ada08a445a0cec19d191506667e6800c82fb01fc11141718e1a18ac46b416d8f3e1e847a888470365055e0b58078828716b42d4885681ef181c81881ea81d3261c4c684d314a903860708d7d05b635b2070c2e105aa364206ec5d71f71034e1f080dd2109033e2068976810f081c7a0400d8b660fac00640298a5e3262006c0cf035a021c38d802901ee009c01081430266003449a90e90aa2130431c85b302ae038444980d302da03a467b4157926a154421381e90ba22f9c49d8439126d003604385e7010a00320a1c0870bce003401480cf010e1c6c07b84070b3a24ec2d181db0f860784458855f0b8624d487484b50c72370c16e840f1126030c49b40e983ce22c2067c0cf005203a40a181d7127d050e06780fb839a3c02074c0cf010e1dec01480e9145a251a074c3e10332009c0108f011fe6075429e81c8819f1ae4043c087100a1b6404380290f2e24fa043c087018603ea043c17101f600a44a1808712e6033c0be88d0819f03ec0f280f70052250c48e80cf0bce009c2f08021035a03a43518766810f00a44a180fb02e2257c203808702fa050c4b688ed1086209c1f640cf819e035c0ab88d082e3257c014894301f6077c4b981dd117603dc2a784151086209c25c8029128605c41f6c8d101ee3ea448e417187c22ad484280cf02e21a6c65241df92be101c2f385d9129203040ef882112f218cc482869712a226d44b640fb81f600a44a183eb8e92171a07dc8a101ee03ec06a891c81f7009c01080e301f505c64a489790b2a3f1c421882702e103ee07d88d11142149445d897301ee13140148943129225e42ca8fc71086209c1f5869b02e341e44af85ad0e9205c21f5c1990e920fb43bb40fb8a4a03dc014894312e6228445d8197098a1d2481c858f1f8e210c07d91430d360fac49783db123914960148f7d128500a630280290a4a1b8451688d08dc31814014852501ee16bc36c897303c23a9c7fd88bb12a2053c31f891c8db3179c2f585ef0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8401885130dc5041e5fc800b1812000419d8c310132038c02080f7184e14240f9858309fa14dc2bc852b0eca29940c38f9903a6078c2628aab038e2fbc0688b6481ef002c6048035183a13f486b8df9090e30b43608c28808330c46108035183a002c60481f30b0613f429a85790a5605ac5ee8c01098a04445f780f7184e217c6fc804108a21d94615873518521c840788a0681ef30040b58bdd022205a4618800b181201146118035183a160c27e85790a1203dc61687650572012c103808d15e2017411e8c1281ef00d460e800b181207cc0b58bdd098a2fbc600811109fa14240e380f1185205a416884891b3e3fa461584350e420f32071cc310ea6308a000cbf9183e038c00082330132308401a8c1d001630240f9816b17ba131412f827717de304c615835500621f443fa872307090006071823317f2307c0928099184203dc609835507061fc43f988511ec21e9c19081350b9a000410f40f781c608cc60f8bf9013230840058c0904be09845ee8c2b005e04d43c787f70711038e0718c23001630240e487551859038e0058c090b0615e40e4876317f202646108035183a140427e85350a6e14ac1a5873701c60f745ee818704aa23ca071cc1f184200d460e85350a6e304c1ba823d11d502660058c0906660d041ca8c1f186200d460e8c23001630240e48c2d05721d6402584fd063a309c06590d680ef1d4c18e4055840e012a023c107217500d60058c090596002c60480471f0e00d45ee800b1812011c1a28bf9005e08cc12d826f04e6304c6108c2b00a6188402a8c27087e055c3cc8851043e0d5419d8c1e80ab014c0058c09068a2fe401784fd10be10d419d8157028a307a023c0350016302427e85330a5630c402380550466096c13782731826308461585f70e4201dc86b885f090e119a03bcc2b0c422f74029800b1812309c21f864110a6214410f83550672307a02ac00b181201246188bdd0a6614d42958f65067e083c6138c210c1e30ac39a84650e4209641d34047801630240238c2104de01547c18c2a80ab2fe40058c09008e30841378f65184e142401a8bdd005e13f4299852b0c6e10fc2328b1b00aa05a40e48c2d06660e1c60f40558a6614ac01a863708ca2f7427e820d1315011e01a8bdd17f200bc0058c0909fa14dc295837902d6061c023823304b609cc6098c2b00a618842fb87210212309c42f84351601011e01a8bdd02d6002c60484fd1eca309c2848a1b048609646098df7185500d60238c210016302413885830a6a15e42958077068a30c401a896f1b3e174c30a8c2b0e6a308c3b28c2d0e421d6402a8af680ef002c60482cb17f2011c610800b181209c427e85350a5625bc6cf8f650ba618646158c2718621cd4284872115de01561228cbf1825011e0058c0904e20d04618833f17f200d44b78f650c2a0ccc6138c2d1846307c3ac831c806b002c1658c088063188410e400b806230ac600818900160fd4610403189c62fe402a80310016308413f80351852116c0ff8094806b015401884fd0082309c0058c2104fe00d40fd8077183a0b4c04c8bef01e2071c2848c310e563afc0234099806200ec02a800b184209fc0ff90ba80ef00d4153803109fa010461380390c0e12343e38683026601540058c2100ee01642c285790076079c0d54077896a309c2c085330af212b41678c2d092611e420884350971015602a80318062088460e4031813230a401880478d6a30ba018c099185200c43638c2a80632f7404c8c2901e600c412581fd0f8e1e6c27e8625008e0f240fa80171826014c03b8435087a2d74613404797ba02646148031049607f43e38683006a13f4299852b185a088c613860d008e108c0658f7681332f74018824b03fa1f043ef80f707d630ac171809917de03b408680e31825043601a82a705be0c3a04cc0f705c610d404c84a5021a13da171cbdd01ee0fac61584350062092c0fe87bf10a2002c6108545185d03de5ee824b006207f43e3879b092e2fbc04c810501ee41ec29240f7806a0a9c07b409997ba110c04c8c2b03131b1460e410d821a300204ccc1d0062092c0fe87c70f361efc428800b18420b8c24b8bef013230bc1708c1304d6292a04cc24b006207f43e3879b092e2fbc28586830f8a1ffc01a82a70016308431284a50b1e304c029807701d630040d28bf90132062425c80f788ee121c07b8c26831300d4153850109fa1934327844f184e062461887030e9e0f4461140998062092c0fe87c70d06002c6108557089e309c0c480991861155e125803103fa1f1c3cd84970aad163e13588da85c710d4171455797de155c35f8c2c8aaf122427984a50a490b8e60e800b1842155c617862505c626541ce90f485c700d40fd82d281c700d4153800b184209ac071836317de3094171830e8aaf00c412581fd0f7e21440058c210a8b0b84609826b0c5626543558c2c85c30b84481450b8af214ac2de4443801630842bc852b07ea17020fec035054e07f2220c62507910fae27e8440876710fc1f54035806a08860058c2107ea3002106c117180107fe0bf8c00806b307461182b50095002e0fd8035182607d4611820d183a0ad412483b30c5607fc3e287c10fea1f7c110830f00162fbc1728c2f08860f2628084ff0c12411a005c62b00163e4c1a8826d0706142c5ee42219802) (q (ReplayFast.packedGroup 6 0x1ee40998ae510721fb41ca835b1fee2f9418d86110dae0d1c392820706a61ab45918863051a39c21d4c3a915ed125e24b8d1b05d2389a24bc2d505b2342a24ac791092e0abc24a4497892e381a273c3950391138e6808ded05b2378a172ce7f05ca345225cc743078912ae05d820e892f1e441558df0892b39e41548e9a891b1aec2234451888e114415782b51afd11466ae84498556356a223cd631b0a0aa46ca44458812102c255800c8887012c21bc511086e110c15582b91bd5110e6fa82b31bb910de288851d05763ae2208c2751f05103e1958f9c87d7047c14443cf87323fd21d5c597081d0e860df854b0ec5080e01c860704050e262d3873f0dd61d8216fc2df1c390e1e0028d8e86ef168479e866086471c3c7ca83768587174c223421d830a1ed206cc21d07c60ff418880d8843b012c81e83e3043a36fc16181e5054e0f8c848902c85870f8c6b283230586361a191c3e3043a10646df421d854e0014192906e81b31e3438a822520de0f8c3a4881b1aee03646c3821d009600146df866505860c8c6b242c3855e36c210ec22507c60e246d883fb077a1d4c19b8dc081b31e3429c822520de0f8c6bb903d0f2e3cc410e80d907120b0c6d887551b7d036618c905f2026036432c84e702420e1c10b421d843a07946de86b71b7d0e260c282c100061e5c1c4909120420e84109877f17110e863bf8b6887132dac1098b8a85f30e2417c8d7287130e246d482371ad10e2611d82451ac10e1e1e7823b048e31fa014c0290cc108562ba90c6830b0e1c10a83fb07c60f9c1f4831107420e240c283ab09b61dfc1f58a2115922b6c53c8915109a187c2c88af087d73ef4065851b03fa2b4c5638a7707930a1457443ab830a0e241d08387042a0fec1f183e707d20c541888ad114ea2b6450e8af5200e1ee441c8fbd209a032c57986d707920dfc72c86ad1b5906160c2821507f60f8c1f383150622031c797814105960fac04841858ace08541fd83e307ce05041658155830a05547a5438987420e1c10a83fb07c60f9c18a831105fa031c1c483fb07d20eac1fd83e307ce0fa41e987790efa2bcc4738ad111d22b1456c8a1d0e16401c068818f0f7604a44328adf097a15940728aeb0e6e33c4263869d0c6e1d5436543ab8efa29d21d0c311042a0e1c1d083ab07f60f9c1f487790886201456343ab842a0fec1f1831107562b6c188821507f60fa41d58a79062a10441c383d3031e11121d5c311062a0854208838707f60f9c1f487870b4219845f28ffb0b863fdc21b852f0dda1bf434683ab193213cc45588a91049111651081290dce2b8a208c41115910e8610a83fb07ce0e821c3c21507f60f9c18a8311070e11141d089ae888b1dfc3be89b112ba26ca221c5a3086f25947fd85c31e6a12d453b8a1f15c21114569442380e229ba208c9a11d4e1e1c50a83ab158d10366d4816b191910161609090852b0dbc317829487d700747a543c987920fec1f483e70efe2b145688a7506fe03446d3907b19dd0f2626d84d315cd0eae17e86e7012a19640eb90271c5a0fec1e983ab079201c45668a6f15ae3c1c0a8837f0e0e03443dc87bb1b4636a43f68f7f207d0f26643872319190eae561849d08190e1e18a831112fa0c4418a8387135e085440289b11c5a1b9c4d186591f5a0dfc6d44387862a0c444d083ab13260f241c381c687933d1c4d280cb13520dcc2b7438786220c541d58993134216441c389a5079221321c3c31506220f8c1c3879707bb26cc3bd89b0879313544d384c31356223c446877f097a26c21d5c215097d0ea631c8ae2874f0d1c7a581ab003a24321d0c5a3042a1f840a082cb1062064c7a543899e5e050416583471e9600740968ab6870f065c3a1838585820f0a1b9c4db099e26a214ac22b045a1c5c1b941d3852a0ea40e983ab1b010e0e3be8ac8842f0e0c10b8af28707000c48a834b8ef22bd210ac31506220a9c10a42178006245210ac38b072e0fbc1bc834b0efe1de4001821511de23c41158d030ba617748454215800628844d98af515922b540a885551102075c3838af114f213ec2da83db01a23c1c6d88d7719e61ee41e88215042e03943d787891002125452e840486970e2c1cb839906f22b1c4d88a1f15a60544001891515e6075c53b8f070f721ebc3738a5d15c10c861cb83950129060e3bd8ad280fb0e8403e8182863b28e40a78832861f40f414f42e39ce61c74736427fa20209567d58490849314d4795887e84870e8c70f810a847b1854166896f090a0b3442f8f6504e6119a111c6e50da908860819088843f1834224853f0ca2156c211421d8c1e09cc329420d87ce0f8c0bd41ff8aca11820fecf0d086e150c2a48a6683f71df453341e787aa2a120f1ccd30ea2333a0e9c3a91b35041e0838ca283131dfc558418789b6274a0abc0150121041e0838e48828b0ba41788e4c826b1854846410d85a614440254109996a091c74e410784a6375a07bc0f70d561b0463240f798d61ad463140e38c1a20fa04ccc6718da1c846274041981a092462440358eb231a2018c1f70a0213fc33586150be1002e3ac8be28003138c5fc800b1812160c27e85370af214ac04c8c2100020cec61880e3008203dc61385090c06041c16881c90062061c3b08a64806308cc01a8c1d001630240f984c51b3e097c5f78c2b1826) (ReplayFast.packedGroup 6 0x152a3c4cf1d0a961dca288c7dd0a210d961b28e4a8bff38241588e7a848f17fc11d824719291ce60a68a888e5707340e246cd8c5a34d234fc42f0462161c318876e8c5b34041588d148bff382466682391c9112e625c8d7485df17fc1778e4d05ce39fa2ffce751dba0bac72144798aa242cc3ba852f218d0bd67248dd704a238ea177c2f505de387223ad06f1bb105160a28e4d1c3a0bc4686414588ea05141758d3688eb39fc17b8d1488ab38141588e76876f39e41588e0686cb375c1588e1c821b1cfc8328e1481e703cc74f85ff0e5603cc22a810d186e3a7c312860f08ea19542b2836508f20eda23ac62d02190a7e0ec83a5080104360868e9f053e065c3a483250196028c61b86bd1d3611d439c445581e61cac22a8e9f0d3e1e6c2ff469f9d3e11542ff862d986e189413a82771d26058c1fc8401196a1dac0ec81a1034e06943978f2b1aa61a8c0b58371094603a474d45ff8d6e3a722dec239196911566f6810d1d3e0a7c19282a70f4e38bc3c683e3044a340c31683f9042e38a419a82390476354c65a8e9d0d9a115474c44f189e2030c27b43658bfe183c1b2459d81de347223cc4010cde19b439742df9b7236cc23c8db4853f0434338859c849b093411a82411c1109366eb824d1c9103ce39580f30196012c064829f064a04343c4842107460b7c3cf44219f06083c1cc8f62853f032c0258325021a1e243cc879f0c1e0b7c13a879281e703cc40280f308421cac079829f021a1e7c49984f50d3e1a841cc83b787f210047d0876b034e068481c8790853f1cac07986710f2e44142ce424b81ca217405540f381e61caa0c0c2a7053d03ce2de80f30f361e62079c0f3076e1e62079c10d21e2043433885bd01e61afc364879918ae382c7728181199e092c2ce83e3042d16f63cc87a704ea0fe4200876b034e068435f86c918ae3b943978f0308e90ede2d1810d014619c43128f310b3a43dc0cb8f130b7a1db41db834d034a3f3c2e0852b1fa916f63a485bd200a3fba3d3c10d0ce20c942ce83e31d4909260f9810b04921cda3cfc6bf0d923b923cdc60f0f251e6635f86c51dd11e460f988488493186412444218732058a193c32708a50b7e06185ad08020fe43b5842082730b1c09c42d985b2345416a8d0c85b30b6416f478f98ea0b64657478998ae0ab400040f3814610041fc81a5076e0d1a078c0f3199603c463a4787850618bc41b40ed81da33c20f5c1eb1ef63b82360c6c10515108602280cb034210721b2c33f06ca0d042108e9886cb0cfc1b28d528bff032c7c143658bfe00dc1a083331d460d947474777872a058a0bbc52d0a5e18d481d405b80b605e4046817708011d4629684b28a1b076c04280948123024404a85690a19095e12b823f1c910d96284875106c903b60768c8885cb018c20080df839a037a16dc2e505b60b6469b46cd8cb2015c21a86cd1d451d9e3b38c9504ae38223b3c24d0496333223fc47f049608d4651474b8c6208c23a0c0cb009503ce07980ed1a611ce66ca872f834e06842c6472b8e563a7c3538ea08e571afc3598eee87cb0f941fc46f382061294329908902c233620c0c1810de5087613d83f504391c5633887098582416a379c45b0de6432c04a87290a19048622d81208de700ec08a8d4a8dd7136c37546f18c2a0b344b746eb899e1baa090c12109f11bae26a89de8dcb0e5420045bd8e921dcc7f784a30a5e16f2371c2a701991b862d08ff689971fec5d984cb177d1b7e26589ee8db3275403a89a48cf7270403a89a0884701bc211466b931a01cc52644a78cd6129c05682a48a4b1c2c49985248a8b19ec2a28bc88cf719f433d8b2486b33a347618ef706b2394a2ebc5d70bca1a42365c0051b991b1e0028d448d8300ec3de46b98bae1d0235ac63d191912e66dd82eb1b09036e19d84b8816b11b427080db01691abe73d8ed905ce3922355c28d16de084c56c46838e423a72328c44b0ca107b60f687d28cff01c40398a188cc3164c51144758b0211d2087c10f20f5182e38b860a841314dc10442238e12088a329c10f1ed10a661ca829887ef1bcc1fb4641873a280223ac57b08e918e626c91228c6f18ec1d446338e62119a30fcfed150e035455243af97760ebc5e540bf8812102c05f460780de321a302c55b0e5d18063a5889a8bfb12b400645f78f061a422e6c57f14d9171e2e383488b93006c11845c7910e0d1a14bc53f052e21b22dfcd7505d236122ddc4a1005102a63a380a88b6b189484c87928b6732643438f668b4f34746588e568887046423042d385a6110a2cec54d0219163e65b90168aeb2094072456f9c921adc72544c1971a2e445c684c1173d155e11a8e068aab084c72745458cfe012a292c5c91c4114761c58e2c8a3720bc27a45138af6161c3b045118a96405a285c5ab17d113fe34c876083ab16ac3468ff6817f12cc00640b5816a02fa053c133014d034e0ea80d288f70b3c18c41cf839e2f0423d877d178911ee23d8a5309fe25745e144ff839e1dfc5e0447b839e2f0423d877f178511ee0e78bc10a9e11ec54e8abf16f6000c1e9815316a6256c4ac9019226e2ef4350869f0d32413223dc95b12b2049a0e7c1cf178a20143bc8bc2839f073c54e903d172e063c7538a5312b2256c3788bc3157e2dec1bf85550e0e053c5a9800307a616846e8847b110a))) (q (q (ReplayFast.packedGroup 6 0x17ea03cc1bb00af445c64f40518c1e20f2023c3f30ee100ce07980470196030c019805101e6011c065803303be015c38a87bd0de6121c0f980c900f20284210827104de042c38980bd0c3213c43748824814303cc01981df00ae1ef4379871500f212043d3407981be15ba028c25b063100e638a906f025d00ce02380c3019603cc01c80330e2a0372019c0f3008e032c0618039009602e423b80e30376020c3cf831901421b34119826704c6121c02885ff08aa00cc21f812b102a1e7403c82f50149038e02380cb01e6030c01c80dd80ae099c18c40a580b20fec0b580a4810712dc671901e8073011c05c80cb0b5a03cc01c87151bb2396c0cb8f4318ae1a9c62c403981e6011c06180cb063208cc240804b06ca038c09d83a300b2020c13e85ff0f7a17d431086b7090e1bcc7058e7d1a6a11547aa80390f9a1f0457d4083808e032c02580f301860c6424080e302760e8c38d836504661e7c02980dd021e020a09dc7a7021f012c1b287b10de6096435e8e7d09ae0b9c1f9824481c7011c065804b06ca03cc06183190466015c13e827b0f3e014c07180470196012c07984810f361e9a071c71b01ba0bbc04140dd808e032c02582f501e5015e0e580568107091402c83fb06ae069410c80830fa205ac09d40a5834a020a02bcee90d4e3baa023c0f3008e0b2c02b825b06321e4408b851c80af011c07981df00ae03cc02380dd04de09c4165804503be07cc88289451bfa0334793809f014a12043de851b01c624cc4a782490c36050a071c56f0f4e037e41586b71cfa0ba469a40dd808e03cc16581df0632015e08d87bc808f03cc02380df023613e402b810f0e2a18bc24080dd0622099c131804b1bfa17fc02c86cd04621c8c1c98ce30fa61e9c06888b881bb011c02b862f01e606ec06f811b09ea13e421583191a0608b4153835100ce037438d893307221c3c14b842d0e6e30345f18c4901c6093c3f581ea81bb18bc11680671a0603cc0dd83e7099a085c22b838b04a1015e07980df023613d427c804700ae0c4413380dd009617fc0e5c6ad0d6e3bba02bc0f301be046c0238319016e015c28d85810b0e052688b821481bf011c07980a18f6a1ef4133808d8c5e236c681822d07ce1c5c03487710b0e19b4147406184a2061202bccfd19c612da023c057011a03040308047126613e422d83991f85011e07983110582031c1cc80a1030a07641f980470291028605086bd1c16392c11b8ec8814326b4762406181e6023418882c100ae0184050818507e6037c087814985e6120409040df830a0fcc56e406181e6023418882c101820a9c02b87bd01be061410e81a507e60734240812105e642ac1dd80610f2e182c7a5412187062b1206fc67b0d7a1f12050c7dd01e5023602b80f3011a044c18c83a304fa1ef44998fc2811b03cc04681170096072c26b408d8096015c079831907460a1c32784f901421ed438a82590f3e115421e83ca8107353c6a382b11aad01667358ec9056237ea02bc0f30902015c3d380590622012c04186f30e2a1ec2041c11b062213d427c80dd028a027c066808301190376188842b0e1240246ec84711d820e5444c408d82360c4427c82ef028a0fbc04f8287019a19340a480431ccd016608d808d063204841608059021e11d4179405985de1efc16f4057890203cc3da87bd0e2a015c188831704fa012c6fe80df0fa9015e24087a701e61ed438a87bd0cb216d402b8103018208ec179804b122a0f9c1f183650a8a1aac73e40578f6a1ef487590e301e61c542408319016e031c06e805901e60c643de86590f6a1e4c306862500ae19dc2da842b0e561dac10b87dd8f8e0fd411c467b8cf6332a11ccd75191208e46b147d58fa61dfc3bc8a048fa744e450147a78f96452c5b340dd81e60c643de86590f6a16d421584ad0b0e162406e823b05e60b7e1f9818481bb1ef43da87930c1a189402b80dd01e61e9c3b883c30e2e05ec1fa82df0f971dfc4f142df85be2d5a3e4c9c90efe271a3d3c3ef04191cae7bb852f0ee211d61f783f30f91023618c82c10119072e38a847481bf09643cf80ef0d9a135c04f80de80b3016485d90dd1e4e072a11dc42b0f4e1cac17984ad07de0f9c1f9876d0af616243e381ab08ba05d47da410787ea06aa046c319016e031c11d821705e6041c02c808d1f8a437211dc3ef07e608ec0c247c98f8e061226cc4d907951f1e3e388771c751f1e3e38239139a37ea3e3cc95046e33023dfc7bf0d4e1f167058e4b0472333a3dfce4d1c1a08e466847bd8f7a3b9435b8ee28f7b1af43618ee88f6b1ed477386a71dc91ed635886bd1ddd1ec617a82f28f5311b4457479b85de0bd61f984d684770bd411d8ec7046e382233dce070472391a24ec49d0cf625fa22ac4551dc10bce179879a8bf7340c116801b044a3c5a2fac5f50bf6382a2ffc5ff1dd116fe2df8cf08f4f00045fa82e9182d0bce1798d0d05ce3452179c2f305da38723cfcc95199e0ac4657479b9a5a390c1748e748f331c3c2c1808d012a159443c423b84760bd21dbcdfd013e42ac0668043210109661db8ee484a309447048c9504b237ea128c799049e094466647999d8e094c66042f19dd639ec1788d32848b39d470182b11db508ee122823b1bf51e4611582290ba60044107424785de0fcc25c4107848e041a28bc76f0a2e) (ReplayFast.packedGroup 6 0x4b60618088823f016c019812d026a1e9c08f8167072a08e41fc41678066199430a82d10d2104d6044803300b6199439e868d04aa012c09a823506c212340d08400826b0424516877702fa1cf404485ab0ec2016c019866503e64404312824e825b0224019805b0cca0e8c5b1850b01c3032c348408b89061cba044c1090066016c070814501c200cc02d866501121a3c3d38135023e1eac07f408980b62afc13e8089072a1e1a044c3950066016c33286250d46038487a860904fa000c3b68109011228b40be8abf0e7a1004140845d00fe022c2d7812d01fa06e4125412d885612b42c08fb502ea059c096834681130384084805b006602240a2cebf049d0226044805b124609d4019408981c200cc02d862521ea0224128814481c3042402d803301c2093c38586650ae6091c55940e184921c2c084803300b619941d1862307f20fa40be827d05060a0431280e084fb00cc02d82758cca3ca2124c03300b6199413e80c10059091e2b28924839712b43ae852d1f410426019848900b6042483d8249006609d414781cb0492091a12ac68d061d0926124848900650926084803300b609d4147839509ea128c35084f90cca0fe4144828308760fa43b6876b07ce00fc22c807f0116185419e868f0be216bc7938ce0821300cc244803300b6042406084a0821300cc02d8275051e129414b81090397092414f811f8832072a084c03300b609d41478297094a1a8433281f30c2a0d4c34788630396000c05e876d053e042408f910108020ccc12a429f958e1dfc562429792461854431839507d64362147c6650c4a081487a86a308b612947908f29028909d6019848904ea00cc02d866504fb0f3c09d868e84f7184482642758e1600cc02d86650c12189435184a504ea26547908457124a1a3a13ac27500661c2c3118277891213e213ac05b0066199431286a309ca1384559802d074637ca137c0c310c503865b1868f053e00ec047801f01c1095e7238e7905ce3b5a127c24f0d921b0c74e42559f561b54785424f9d361b14771412b8fca132a08cc8fd1cd5017e04a8fbb0aca017c22f40658812102c2fe405b8066016c164803300b6028c7c0405b80ca00cc02d861502560462126c2d1013e3e5a08cc551202e15f42c582d10bed042608481191c5104ae80c806481c31a6412a406580ca038408ec11d025508de13b81c882573a843568e9c823b1acc3628eea8233042412b40e180ca016c08e811904a200cc1028659132e42fc27580e082330474032805b00660b44208824d1d360464200411d8aa2016c095827500ca00cc30a82d10802093c1378237023a1224222426f8f4e0c1c3ea411d85a2154430a81f31932047411b424f849e1e9c126823709123a6a095c03300b6265c48f812b0f4d095e12b8ca284a309d40b14247839200ca032c03300b60194101c317039104763428f668203030434a40e1849a091a02dc0e103ba0474372805a81db040437240e1823a016c119803301c22b741d183e905020a0c07f82510912123c10140e1823a00cc0708483091203b40e582ef013e0fa409b40ed806612243d3868d0096093424a40e1823a016c07680e10f4d03b60198a2d01da027c76080fd084e090406640ed9eb6047402d81cb0f9203b4491823304a103b6076828084a30d7c1ff82038406093635886c91d41091e3598ee681c3072c177824f01c20fc411cc3e901fe0a020a2c3950501047602d831700b600cc16780650746406480b8b630cce1a42032c033059e019404f82390906122409b83e9145a0bbc3d34065806605140328489023a3d6c3d3406580660b3c85880651eb604761f9811c84730edc85842039c8e381c7738d3104063b7a0a1c6c30d623baa091c48900cb146c03285af0b0e048a08ecdbb0d6236d2032c6930cd2146a02dc05b023a0194128811080cb047402d80330222072c177824f013e019480c901707d2161c072843109121492032c11107d2109c85580fd01ca01948948dfd04820c1c0a142378d2616bc0d08782846b303461b82a9000104ee1cc8b62823b016c1238111958a04843bf9019158d016e08e812f02220474097803b049200cc02d8237047204ec0488c17046a303211cc249025e438c10290cb047218a412684c517ea30dc62c84b107d908de08e812f049200ec02d803304f608dc11c86b3027508e6102865908ba41ca08ec26f023a0fd40898238823b1f1c08e80f2846f393470682371d9509ee60b8c0d046e3122137c47b0065094e34c8626822304445a88d62827709240978c371c5237b4048813a84a3072c08084b8849f38a472b82eb1d41093674d85571c8d09261268e2906863a72097c12f08fe38a2120c68b0b6508fe34c8fe2837b04040de40a5814a145a050c0a120de445c42d423b85b6169a0b8c3a30c5618c40b886230d8106f603181bd215503b61f880ec843b327c10cc7671bda32d41298e9c80830a5c0208c3683d71e3c65a40f181e207ac65a42158e2e1e920f5c59d1d3503b60768d9483970b64434414387ba26ba048c7290e5a05e4226809082130424120823f199904ee11b82351d2504be23f85bd1bd904ae30787930cb20bbc0a2902b07d20392087c96f1b3e186408540f39ac635d411b8da281c7156c2b2885e81bf183c18a84aa81bb0cd471740a58c62172414e40a18c5e)) (q (ReplayFast.packedGroup 6 0x57a091c0450841047e07584d8823b0414126405b8a06016a06fc31701bd044641a83a682130e3c0aa4101847a435a078c77f171503be67e822902c23de2076c39d0df24122073cd551d56142475a40e18df221c2062c0810a2102fe37d86048123063c04840b5831e135442740a58b5a0dc47c840a18b222d9204fc0d1223902461ec83b4811b1dec4c7408387320f9c2fc903280f31de44f340698a56062c2a58f4480cb1e2c1d54063852a445a030c0810f11017e4c7805d8ef2264202bc0cd0f66027c29b84528083131c3934033953201c44cd402d805a01bc0398a4e805b279c03a898e804344ec50f4011805a004402b8041005a0044010806300660c5c18884990462445c04f808280832afc016801100c60102010c02d0022008402bc8db222e33f2010c02d0022015c13480208083407c0204057805a0044031805700ba42ac1ca83e521cd0176076801080af004404f802d04ba09841728011020a093a020c74b193100861fc81bd08010046008802d0042099403c4021805a00440108cbf0c5e015a010c011005a0084019805d008204b43d34041805a004413480410042017412f8171023d0176134825f04da41443c34021805a00440108265037605d2010c02d002200840328cbe80430084008802d04d2097c1368c99222e18c441b4021802200b4134825f04da2afc3c34011808200cc02e847b00be008402e8011005a1e9c050823a80bf017c01080bf00ba0104016803306320b3423c901707de0fcc0b3806080bf008405f805d005a00cc05090170476059c05a811080430174020802d0066340c010847b1d7e02d41f3821680430174016862f045a008468180330cca07d435181010359017602f8069005a0174133801100661e9c188911720de1a54052808d05e1017e016805d04c600cc5b18069017e00440fa81090bba017a046c489025d01a6016805d04ce004402080330c5e166c03487a70faa0c4434a813908da3c8413b88af085e0f9c04686c31cf234c41768ed6811b34cc66680ef1dc501a60198665005a0174131801116c6017e167869080bb0044019841900ba08ec3d3803300ba02fc01681f5202e199c3a28e1f0239017601980110082199402e87d501e212240918573018901760168033002218bc33281f507462d8c1fc84010ed60f9c7df80210be214040d08361215100460208033002211ec008802d00ba2afc6814011808200b40fa803300220b3c02f80bf157e3264318871104623c3c6fe405f859e199431786a3157e038404887a91f7d0046008805d8066106402f8041005a07d405f823b011a1f22008c0330832017c020802d0cca18bc3518abf00061cf41b68fbf002201746fe84890f51017616880c480233efc03480110cca18bc3b686a303ea182487a826104d61104790844b043e1a4c07882a70f920174264406787e6000a032c62f02e9017e016803300be07d47b881750f4a1cf4332862f0d460d8c1b3822d16c6088c01080e680bf017c032802d03ea00cc80c873d0b5e199431784fe80bf017c020802d03ea00cc244894f09ea101c3098df90712039a02fc041005a07d4019862b0c1209ac327806704ee1994351805f00ca08fa091c61505a21a5a062c395051502d60e48218811b03c4120812280cf02fc01680330c1218ac0fa858e808300cc0168135008202340a44041806604d40e4802d0832019c11d817502221e9c88b80410439019e0198135039200b40fa86650c5e340c3518cbf045a007401080b500ce08640628143042d031633280c50d1e04061c88b62818b18bc0fa810106c63dc2033c6650c12051406240418c5618246488dd30caa019c1c8870f0aca01020b3c1f50c5618241858654828b18bc0fa8ebf1566059c10481448293154418a9117029205d4115857d0b16174c2fb4175842a3262046c62f1a06166c18a8abf011a138434a416789ca3cdc2b280650af6094a0a2c20515661104394872d1f69050e1f38d02826b0c5c3bb412f82861ab4773412d883208ea08fd11720de02fc01681f50066042411887a70036434c11d410996c6163a02ec4e30c5e08cc7df8787009e017487a8435121607aa080c699021503fe0618100818b19942b980c5033103ce374810a81130ba41d9405f8af6072a02dc5af03261632016c03300b6199402f8089005a1c5416790b10632066434883b10bae12242ec85db04861e9c07983ef0d5e1b0c12b40f3805a00cc02f82cf0bae016c33286910bb20ec404483190bb6090c3d3861503321c5414380f307f60bcc0e680fe81e71a4430a85d7041900b6044805f0066000c1f783f3005a0c6416680f3030900b602f80330006016c188802d01c20fcc6db86c31b690386244809184f6218a016c09100be0c44019805b145a1cf404486650c4a00b42cd90f50b561224790876102fa03f488040918066017c188800300b60fbc5b1850b10c50226019805f062a141c019805b00be080c18a83170cca000c18783ef07e6040c08987c7011216fc14f40898066000c1f7831516c609ba02fc05b00660424044811f026a04b40b38145091e03841d2812f1f7600ec02f801f08820242097c145025e2184078824f0cca189455986a3095207fa070c66516c603820b3c033023e072209ac11f011200cc02d86650e7a1a3412a804b039208d4241872f088d) (ReplayFast.packedGroup 6 0x2afc1cb801301563f440af86e7005213cc47088df1049059e3458999113e22744f789c7031e054c12090ed104a27da0b0c98f13e2266c0d689c881571a2c055893d13b22e6449f8b4b0482134c183882509ea365a055c77f1526276c0558a4682bb0a145ce40ab8a9e05d2046c2330156023453340ab846602ac0ae8a35147e059c290828482bb41b40dc40ab96fa295c0978b568153053c78883bf036100f628f80d10cc500ce1cc803303ae00cc0e680ab006607341cb803d0196338c0548b8b17962f6453582dd140e0c5484740a9872a00cc0c881cd19c6004c008908f0ea61d541f48cc5038a070c0ae87ef0e8a02a47fc8331059e0d6201ec03303ae00cc0e6803d01570614847403d8ef200cc0c880cb039a08cc2ae80c707d2331466c8e65038607141fe87470e8a14ec29e816103563fe401e831505960b3c3ba82210d4241ec7bb8659205218743bf8975052100ce1c580c1015600cc0b9814310ce2e1a0b9c03310ce02ac45c8013072e02ac0b9907700660de40bc8bd9175a281c65e900702661ee47a887af1086297451c83ae82f3004c1cb80ab02e60de40bc818f200e0e543dc87af0376280c57986dd0a4222145b341bba00e153c2ca9149227105e67cd8ba882e707ec53540ab818200cc43381990066219c3bf88fb072a1dfc05580130ef205445029067175502ae1cb877f01271de45344033818202ac1ca839700260de4049803315ee2ac45d68a0717ae06ec5354093872a004c1bc89d1147e2e0c5b88ad3151a024c1ec8b42806702ac0de8397072a004c1bc907701de07842d185c10b861b9c286852f168e05cc53b8a0f133600cc32d830d199a32e43a983ef19ce1dc42c58ff882e70e540f085a30b8617045a385410a1a1b9c009837902e605e40c2913b12a505e601688750d6a2e4a0b9ca4707ae287c4c7830d064200b432c8179149d03be5018a6717a62bcc5d481bb155902ae06081bd072a0e5c05580fb03c2168c2e085c30dce14343bc8b470c6e2de456a8643148102ae0de8397072a004c0558779155e2a544ce8a79142207842d185c10b861434037830d0c762d1c65c83ef01de335a055c397037a1c1c0a980ab072a004c1bc877902e607845d58a0517aa06ec57a41738ef2032c1cb81bd0e0e054c055839502e62bd44d985a30b82170c373850d168e18dc7b78ae282e70e5c0de870702a602ac00983790c76072c0b98bd483970e542d185c10b861b9c2868b4720522b3c4f9864b13d105ce0c181bb140902ae1ca817302661de453489911442299405581e10b46170c373863b09f6151c26f84b514a214a452f4173872a1de45348991144207842d185c10b861b9c286830d0c7606ac2978b4714a2162c3b8807302e506f61cb80130efe030489a85b703fa3e6c0a187d52292401c48d41bb87ae024a0d6c5930359060e0c18ba8835b133c426419b83362a2c1ec8b4083370f5c0f341838ef22eaa0bcc63d19ae05ce1f78cb882bf16841cc838b072e08cc00186bb0f4a2f941f78ffb068211a2077c3d51511036636e85211109034e3aa8ce8811b02345b34013a07a004a067c305061a271a009c5b9002502ae40281e1132229645358085110229448728a64811b01bc18180d1190602ac67640138732004c67183e1072a03bc0e6856d0be602342ae80d9018e17642f5800d11d224ac45b8973017a033c38180d30426227c0bc806f195103762a4850e802703041f18013034e060a009c3e30716004a055cb4921b9004e06e808d072a0de41cc801314ea2b145798ad1135e053c38383db1e0e1ee43f6835b063638ba009c0dd032e031c1cc8169194e02341ca83790e9238bc3c68773002640e440d840f066e14bc29e85350a721c1401580cb13fe02ac0fe806b00da05cc0af8aac82e7053c0b987ad0fd203ec7c587a681f706645c340dd844a02341ca80fb01ba20d207dc1d907ea28744c68a33141a06b451e408d81f6023206cc1cd018e15b429d85370a622ad41f08ca7016e2b02046c225011a066c0dd80d9151d06e62c981b881b3032c06c418383060ff20ddc19b011a0e5406580c101b2267453c82dd154103663cb854f0efe03620cdc08d03363df4520419b811a030471783e3072a0de47f78705066a066c51b8a21132220ec508419b83b2066c1fe41ad84260f6c18180d11c5633f468f408d873202340c1c3ef032e1d241c2408d811a06b40608395030616541bc80cb0ef641b44e88b7d0373134420b41ad81820e54046854f20ea1dec0d689b1158e29dc04b83c8835b02341ca90750ef60fc43a48e2f10360cdc06580110ea606e410981ad1c6a0c0c4cd41b996ae0b744e441ad87b615520cdc405106902360608397019602343bd8a3e811b38bc19b83e3072e02347f7852f13fe07f43bd8a0f146a0a1452b412f8a9e3c1c1df86dc80372a340978a868027009c00d80130046062a0afc79702be23ea0ccc143108105be5578a691e0e0efc0b740d997162dac5e583db050a03640ee8a068317329c0cd417d8efe2eea0bacb4d17360a145b841718b6e2afc00181d507a603a442781530efe28fa0abc01d02ad059e51a8a1f110a28fa0afc77d207a06220aac77f1335052626a89fb097a27a20a2c1f903e60d220a1c77d01e104e60fc85db03e617b43818348826b177c161817a825f0c146b7412d8b2e)))) (q (q (ReplayFast.packedGroup 6 0x20a043c93f15b2020c1cd811f00f301bc499800680eb056c535405f914a228c00d879707361b6c4ee80fb13d202d40e340418036338c38d8779008206245574041803600f40ec8779002608943bf8a0514d22eac5b480d109162bd41889050807b004c716401b8026010401e880503c2006c0b486e700664364286865900be2ddc01686b480bf1de41c0863b20ba331a00dc03d0082004c00d89311482031c0a0880702b220c47eb8f26807b01040eb8013008220140f0805f03b61b9c01990d90a1a00f41bd860713d2272c8138074807b28444c88a6b146e409c01e8a4880bf004c02081e100be006c01990d90a1a0dec303401b8082032c40281e103b6219c373803321b2143481486590ef200b400d405f80822014043809300be004c40281e10dce00cc077807500f1024e0ed8040810f004c02081e1204d01b64c888a3114a204a020c06d00261e5c63b80d9010e024c54589cf147a2dbc5a08f230f761e84020863916e901060098c771516273c3cb8b6f1682036479187bb0f4228f44958929018212f485a806f00822dfa049c06d0f2e004c63b80870156036428c80a1140a2abc5348bd502a615240b987b90f5e1b7457a80c10622081c5dc8109012502863cb801318ee03640508a85141a029c54b807514ea04bc01940a7919e233454289990e16159431184bd10b229d40728aa306f6084c06a8d0a81431e5c0098c770156036428c81530142029c0b987b90f761ebc3f687a101ba00cc06080e1025f0c4409a40e195be18e456240c180661e5c06c801318ee1c2c2b286230182207419e87330c92239c5628307109212f42b880e10b1e034407283f30cde2fc439740dd86f61b7429085491f162d82053c0a102a61e5c0098c770156036428c89c7038e166405389e500221d4c03a89af0622081c08481731e961edc0998f2501b901d6119837b00ea084c04a8ca110b6340c67e8428814f271c44e889f0e16159431184bd10b226bc07289f706f6084c06b8d0a8143054c3cb801318ee02ac06c8519148a26345198a61031e03440db87b70f763c947bf80110ea6028452683ab01962952050c8b7116a1c2c31184bd143a296c34e839e810f01b43cb80d90a32004c63b80870efa29045a28b73151e2e140a7818f07b2061c427408780da1e5c06c8519002631dc385877d0292136c0438a11155605442c888ed2266211453c87af0622081c31181091536024e0538f4a810f054c04380a10066025c049808d031e0f5c426884f16c904860908adb20aa2bc2050c12f014221ea0a4c797114626744c889cb01f622944ee81c702a6153c0c791370292213a09ac207021206947a54109803a0054047846e81b3004c0ec85690282100416581088127153c54a8b4f012e0572043c0cb14ca29645088991082a28da036c06d0aba055c043806d0b52004c0088093026a2ea45018973170e2f645338aad12e22d9c0c790070e761d5c3dc87af0296032c5e3888308d61bbc3808bcf104a057c579837b01b1057e0a580130622081c7a5801d002a0eec237869f011e0a0c1ef844f1e3d04d60368093010e055c3be8a6b0a9e032c0af40938296004c7eb85a909fa065c717874907c6430c06580c7065a0cac81c829b11061da40c58701063e3f92043c06d0aba06643bf88fb010e004c3bf806d02961f540a8837f0e0e1e9c1ed8f070f721ebc3f68f1106b60c6c1a382070695021e3bf8157012501b6067801318ee01b4043815703fa04d45038ab114d62dac097828515ee2f2c04b90d8826b004c63b806d0efa021a036c1990026055c0fe877f01261de45028aaf16d205bc78381330f721ebc77986dd00da05c457a408782ae299c50181fd155a2f645e98599170e004c09c8b6701a23c1c3db87b90f763c943d787a10dba2bcc18882070b8e43640ba8135106e0694043417596ce25cc3a483e321860cb414c829b0a4e413c5db41739ba202a40da4171810e34220abcf2f028207640098f7d0802004c18882cb02123d2c2b3815682bf2f2c5588a07175a19845b5414380fe428207dc9dd07b2272a077c7791391033e0a180fa81831c342b2913e8157066c548819b16960f6c5b74033830a00ca054cb4b13b2034454840338802004e0608033145a004a046c5930b22073a00dca5714c6293c31e8680802700cc7de80330b5e1aec05b80131fee1a1c152868b0cf2413436b81d5157e0e5c1ca86ff0dda0cdc055801b1fa2057c373850d005212d4279808d019e02a424f9043142d033e5388a7308fa29ba054c08d200e127c3dd849d0f424302046c88f111a209200dc0330b5e413435d8ff9031a0e5400183d3157e0e5c00d808d151628f456889cf01522e1a046c01b072e00cc82686ff03fa02ac2d78abf072a1e9419b86ed016e004c7fb8687054a1b5c00183ef07a607541bc816701de023453a8a85019e107a046c707200e1ee43dd88390f421c94361863b21822b1200dc0330b5e413435d8ff9031a2afc1ca800307de07541cb8379003602343bf8a8c811b05c43bf808d15a505c63bf89d080370e5c019904d0dfe07f405585af0d763fe40c68395157e1e9400183ef03aa05cc0b8877f003629da0b8c00307a607540a990070f723d443d78843201e073c4278171102e0dca0b9c77f02c102ae019904d0dda0e542d78ff70d16000c1f786bb03aa) (q (ReplayFast.packedGroup 6 0x432125cea91c660b9c73042498c2a027207fc2a701fd061e1538186819b0a9c0664027854e009a02bc2a700ad0276153809c81df0a9c35c404b854e03ba003c0070095091e1538ffc818b0a9c0624069854e01a2030c2a700c1090e1538498821f0a9c0874241854e1e2211fc2a71bf908f6153851684770a9c6b84239854e375211ac2a70f2108b6153854484570a9c2eb4123854e048a114c2a70bed0896153841084470a9c1d04221854e376210fc2a70aa50876153841c84330a9c4314215854e25ba109c2a7076104f6153813c84230a9c163420f854e152a106c2a71d6d02be15380ae84130a9c4a04207854e3f6a0dfc2a7037d080e153909283ff0a9c15140b38166012a0fec2a71b3d07ee1538f8283f30a9c6f74081854e02020fac2a720bd07ae1538fe883cf0a9c19241d5854e3d920e8c2a71eb1073e1538e5a83970b4402541c5859a012a0e1c2cb009506f6153820e83770a9c18c41b9854e0a720dbc2a70d2d06d615382a083670a9c34841ad800206b415582a9181906b661b82af181506a652383c714d5066e5ec83c7175103fe76785bb01fd06660198d951aba0dac1578d7e805b001c7c2802c80e7260c50c8073148500b60e4875e804300b4010418b9d921c8477441838316060c757418b85560ae474441879e361a4a00cc019030e0acc74086831d25061e7318e550e42397a0c2cef51d060acc76c41838566397a066c1151692033208fc1a9218900ce0198db91ac60adc6ca410d8ce2047a006c00d021905de006817682f3003484e4175801a0c9a0b9c00d0c0105c6006827e82df0034121407d801a01f20b4c00d0ae1059e006864082c300340e84127801a049a0afc00d061502ce00680b282bb0034149415b801a21aa0acc00d1c3d055e006904e82ab003480e4151801a20920a5c00d1f5505260068f66826b003465b4133801a06ca097c00d1e4d04b6006874c82430034787411f801a17c2015c00d005500f631d803c823307a4200410985563e9200cceaf00323a5207ec0fd1c320abc74440fd85760acc6f440fb800e416a009c0070026012a07ac2cb04b63752077c00d09321a442f486650b1d03a68528a6881c33e6c0c140dd9eba037426184c713dd03767ae89eb09b62efa043c7c303c21d4404340d98a5e14e4232848508cd03560028dc6816f02dc02540cb856a1122063c00d072a106a060c57d210d009e3a1854a80331c8475a400d8bc217bc2f585d90bce0a440068ecf0032009c00381e11f9e137c06640bd800e033205ad0d70c2e0d3a053c4070f9e0fda050c1e920e9024e15c82ad0231020e1d684c080eb1acc35f8efc80db0acc67f40659b0635040b58c80806700cc15a82bb1b3100ce6ae82b91ad5004e6ec8436800f001c18a801302c5001e0038fbd0065018e08f86eb0dbe2792020cd291a4a0d546874033800e01040f086e70066004c86783110cb2168455f80651fed010615380070e9e00441e88803101216bc0318083002628b4001873d03aa41347fb87810dda1bf4343806d03b20fcc02080b509b60a442f08785014e090435084f50c3e34843628d3c80c7001c0098abf0e7a16bc3b1806303c21b9c867803321b21964032c2cd00c9018e003873d0b5e1d8c34384910dfa1bb40018a2d0106004c031807500da0fcc05a82910bc21e1405382410c5e1a8404980a10efe2a12049c77f1545018e003873d09221bf437685af0ec607540018abf145a020c009806300da0fcc3bf8561014e02d478582410f0a1a6c31786a10126429c5a58b5516b6054c0c784d31fd5024e0688092816b06947eb40a781fa006c1204063800e1cf424886ed0b5e1d8c00183d303aa2afc51680830efe018a036c0070e7a16bc3b18abf0026100401990d9059a01b2050c0d50127024c3918bf71a22348c25382d50b49024e5f98497094e1692043c5a11fa23fec2794083a07a001a020c041140501d60aa899880db265c032c7a505f1018e4ec8167139d017e66f817a808305844ed401b81fa109c2ba40078026006c00381e11c5900f631e8bba800f006c01e805f19c601045588aaf133a234c46a88131422004c26d83e7222e0e6c04180cb1d4a0a54499800680bf00f4020801b19c600443a9877d155a23344678999102628341f386db0736032c7528aa9152e108c54f811f14ea18f40964007812a108c003403d80ca004402082a7007a0f4440188090f0100f602f8065007a1e5c28c801b00da05a400983e701963e3c2fc8ea5011a136c03181211f8e031c037884b0f32001c3d184f915f202f41cd405f80da053c032805f007901b601e806500da14643cb80d914ca292451b85430196198452c406d807a0194036403d80ca006c0208bd9140e089401e8b6b1f3603440c78075063a01e604b8bca80cb02840b4877d0036024c38780110ea61d540098ce307ce1e5c56e80cb1f1e17e475283f90a321a6c14a82fd018e1e640328079010e034479183d90f763dfc17d82110c160c8c29885cb0106109c69c40658f2e227c4e389d913de071c1cd83d91ba201944f240a18efa024c009801b07ce1e5c0ad80cb1f1e17e47528a45146622dc0748571143a02541ec84f90cd63352049c0410efa280c00d8b67007a0764533822517523c8c3dd87a101a20f9c1838ea5042e01bc07a407996aa02f456284d300f2) (ReplayFast.packedGroup 6 0x3c0ea82fd009a13f486b861b03e61404281852b04aa121c051802b0286043407b404f86aa2e2a024c00f03aa19e402684fd21ae186c0f985010a0614ac12a8487014630ec0158143021a1aa461f400f801e001a005c00b17d900fe29a853706ea14ac39a8c611896310c60c8c5d0eb20d543908b8a806f183c09e400f801e012406e81f30a6614ac01b803f04aa4414051807b020a0454126846504c207ea01fc00f00920374299852b03be119422f82710282033201bc00f0a6614ac02c803704e61bc42324037801e016419c834503e6140401b8c5318b630dc62084030c061b3c01f81fd0882055c1308be318b2197460b81ed05c100fe007833f006e31241a28c5b0a6a01643f18615009203740f985830b0214cc2bc852b08ca117c62a81a5098a045410c872100ae2fd425980d6806f003c06e85330a5600dc232845f034a04548828674806f003c02c8339067e03740f985850b0614cc29a85370a5607f446c844104c211841a9811d00020f141558c33187e305451d8bf1075a0bdc59e400f81ba14cc295800f08ca001c05981df01dd003e00781cb01fa0cec07f800f0de230cc61b83410c3203740f985850a6614d429b823b03fa097c60a83751476086461f8635006204b400083ad05d62cf2007c0fd0c32003c10a80b304a9003e00780b30001003e07e80ff00aa04ac01f833b03e6140c0f78f87098a2fec61c8c33187a2fc4092803708060eb404d822f0fb2003c02780b68257070c61b4107989a0d5460d40b7816e00aa07fc0b305fa03fa07ec1070166000402280dd086a161429985790a56077c0e1846508be1bc413880cd035620c40bf8011056603f203dc1f30a0614cc295846108be07f403d4107816603fe06e800701df005412a40b381ba07cc2c285030a6615e4295910503560584221407b80f602ca06ec0ef0e82037426e84eb03e616142bc8045091203fc0fe822503f609841398255014606ac126842507f103fe06e8489008a03bc3a084e9086a07cc28185330a5611940838255014603fc01541078b0a15e486f8011020e03f41598039000103f662f8c6d01322ff43a983cc81df0cfc0f9852b01de069405c814701fa10040ef80ffa17a0b1207ec74101ba13a400080110566301a077c48901bb160429985790a56124c230823708bd032e07e8c04814f001c1ca81bc80870e5401640158086005413e800387de000a00ac007002a010c27381a507fa1064053801107c6032c0cc40a7808600540d284e70832001c0fa8674802b106402184e7000e029c0ee801500860fc40d380dd01fe03bc1c590c3049d03fe3eb87610e7e0e2c12740dd814e06840d38007035a1e0c02186110d7606da053c043000e0e540e484508087010c003904d1605021e38f8e8a8087001c308827d0b5e1d6c021840102c6433c0d084190432270c1338087048e01140d6858c810f099c28d80dd00221e0c00082ab1875010e13e8611000e086402183f31eb5010e3088007138609f42d78043035616242c290810832184400382190eb6029c11f90af21560114043851b01ba09ba053c27d0b5e010c0d58193032a16247eb84190c22001c10c83170226046c08180bb01fe00b4257827f0bba029c2ac85651bf2433423140a78e6218cc7bb80a70409010e13e84190c22001c10c875b0b5e010c0d18345065e0904334878306ee3cf4299801100020abc1408113023607c4230812b181d0a0612380dd0a36303a120c241000d09fe095826e84fb2c0c003425995120f1c541414d89ea0962099c329026503ae075814d133909ee6728ccd056632ca13bc005191d037625a80dd1e3e018a13ac615047109be6c58db5055e359a126c5370a66140c12642658a5a14c4035424584ca0912036cd050c5a0aec036425981ba096413782b30576379a137ce87055e385a136c4f7018101b60368d04837300146e440fd855e2ffa02cc615009206f2014c1e1037203f41368007007200a402c426d8372001c1f783950376046c135c5c50b8614bc3ca426989ae001a014c0071606000c1f9802883eb001c0f481f48373001c0f081b903eb028407f8012837307842d180070cea06e400340fd86f203f486741b98442065c12e40fd86f21c6c00381b903d213bc18b90270cb203f40148b0281fb088407e41b983ea06e2133cb030cd2144c120c611138507d60038b0303c200a60148b03043218445f241b986f201a40dc419d848201843b881f50a6a0672100c0af0402008a034c00703c2168c3e1806907f506e600381e109ad03f639180fd0bfd01a612e83b900d102b647e8ec70e3a3b32011c0af041e02b40dc401580460054371426584ca0acc1578e1284cb379415d8e84804f16bc013876284c704bc0d5425d8356010c10140a7814e145212bc03d0751048e0918006821b07dc086411d808a047209ec1450279035e30f89f91336035c4e442558002095415582b31879095661b82ad18ad03ae0758739029a2a9a129ca0b14622822126c06b0055016602c824d1bc20aec737424d855e0acc70041e383c6302c60882b91819078e0f182b5057630f20f1cc57056e30da01ac5830b02093401a8c5481a7078c3a980d2828f051c09f802a84a3094c12a82511925095615b82b91929094e65d8c9b056a333a128c2bb1969093e198834c849b319c2c6410d8c4a))) (q (q (ReplayFast.packedGroup 6 0x246403986850d1212240dd8031001a16142e681a303261bb47eb811102aa05c403e815b0e3210cc29f856b02ae01fc7f3400d800601cc20080c30e8206ec24184890d121a1481e801f019202e42d580751e9e04fc01883fb0e7e1d6c0a2834900be00ac0b8815d13ae089c86e8137001a0a1a03ac07506c1007e3a081e1003e135a001c07b0e82000c16981ad0e7a0d8203dc7410342000c228407581960002015c38d026204cc48c8491028a0d3c1a481710056056c0a0836902ca10cc2b585b080e7135c3a0406d8da20cc437e83370265018e21c90b680bb005c00840518e920672026c04f00d61c8c15982e280832bcc48a8007037612040618014807719cc85b811f069d008e2bf8585032e008a017c0a5202d00267b881c100f6001c3be806d1f1e1d142c1857d15ba19b4402870b00e607cc028808106761864011813502a218bc30c8075000e0d140f9858b0afa06ac0918045009a07740e680bf0466031c311824707f202d4087806309ea03ac046854105fa002402e80411a1e33ac40f80f9005e00ea040c1f31f1e1d1456e866d010101ee0368f8f0e8a2b74336800700e607cc03d808182de048a03dc1f3000e3e3c3a2858b0b0615f456e866d0d363dc4402870b03820cec30c8345004604d40a8862f00ea08b47348b9916962e7c18084bb049606ac09381171522267c4ec407583e6001c02281bd018e188c84180e304d901463a2866d02be0564028406d800e3dc4036407395ba07040408f8f0e8a2b7403982d3100a0e641fd8117034a08241a786f902a20532039c0c31f1e1d144028add073214641fd81a51fae0d3c0b486f9204a0544136406d8276012a029c2b90566353201fc053007d0066169823903f6186400c40599aa20aac6aa40198032014c0498109031500fe740803f1d69014e74082b905563a3201fc2b31cc500ee0298313102100e60e780af0e5d00a60f981f705a500860d3821c802f001c00b8395004200a408d81ba8053005c01083f507de09aa010c01700420cfc01f81f3004a011402685d5005207a400380a100d900a6003823f0b4607841314021807e009400b8007100a00a401c8059007609441ca80210142004a010c1db010a008201cc039002d016601f8025000e0b4c0fa8202807f016400b803f009a00e6012800707ea00e426b4059802e00fc026802503c20d74009404d808a029a01fc05909da167c01286e1002e001c402807307de0fd401c85c120420e54295852f0a62197c26b85231e360e5404a80070682013419981d3007d01ce2ea859f004a001c0f0902100db060457f40598b3e009400b80071e32170c295852f07ea0fc43c687710b16030430d81ff05a5007e00f8014802f09e400b81e90232046c7e74017802e015a026c0d304ae09ea00bd0cf002e1754026802507e609a400b8059219d017669f8d330566345a02cc007041606ea027c0ad00d60acc04382e2809b1e342a64025802a078400fc4891f9d005e0038805009a007c0128017009e02f42918f1b011e178c0dd90ce809f20140f485d117ce04e42d180151fed013602685a11fee3cec00a90cf07e612247e8403584a600d2026d0cf009a167c02780590eea0fcc07a81df02ee170202cc05900b901ae0358ed50e3a3b4a035c7230e3e3bfa02ec04d009e001c10a800b0b3e075c3b883f30b822f9c2e181bb0ca6096c1328045025e087202cc76b00ad01560d9809d0e8e1dba027c04d0b3e013c0eb8007100a015c1f98be70b86137c24480e500da035c3bc80ea809b1f0c29585310abe158c026805500af07841fd4055802a0154003880507e60f9c7e7811b09e608fc0f581bb0d4208c4328828680ab013c00382f50ee9013602687c2809f1e34003808104790136295800701ea077c022823902ee0c5c37185a303c23c0c3b583fa80932d3c4ee80d11529011e0cf86c500e900fe03986d90cfe451a01ac0351112049a01ac00712fe0c044bd897f006a264401f898301221fe43ed80351322260c1e3897f051a19f415e403f8f2e263c02e8035806a3ef44c74035800e40f44c1897f145a25ec55f898102a61cf4444877f131a16845f287630c221bb400a86850292061c3b7898502a218fc4c440318dea05140b3400b8b0614d402385850af206ac1a283390062001c1a2852b0f8600440058055009a0acc00040318a6a07142c185790ec209243b7400b8386077c0228049001e07cc2c285830a0614cc29b8579068a1d941e283c100620afc05187150baa00ac10a806b02060fcc0a08035180e14d4295873509fa003c42f8057001600fa01ac5350a6e0dd42c185790eca161401a8beb188a041c82e8a408017002c3528c6f0e423142005c5350a6e0dd402c8be117be2f6c005804e80b310fc33e8bba80af31543528c5880ab14d4295804903be1cd42c185790eca01340008c470132315c63683ad0ea62eb2026c1c3008a07cc15f80a308e608342ea8215049901262bc8585067e104c0d540318b0a160c38483c4801f00c400781d500ad00c60078007009201ec02684fd21ae07cc281852b090e028c015803102850126007804d09fa435c0f9827300b100c600781d5006209cc02a80491879015e27e8056806314cc27e852b001e04040ea807b0c8e00c203dc4fd1bf2095202cc5030a5602e424381430055015e3a090d680ab) (ReplayFast.packedGroup 6 0x5c1f18000800b00140f980070016003405181970b5a0e540da800907f1003686180048017001c00280450406430a004c5d50bba17940058172800b00041ca805680071e5c000c007000a00542d680030c2a000417e86f100163cbc0088009001e00340098273045209240c6858b0322006400e801b202e062200dc003000a185400480070036002400180050c2a000400786f100223cbc003800b002a16b40098229032206340068273049207942c582fd0032007400f80970326001c1158015222e405c02a833101b2127c038817c803f0bf45088a49146e136c1ec80d10aed00760038005000618540088009078e006e02580e0803303a400c83c701522a445a5814f035e1eec3d086391722036402a401997562abc5b483d9051a0344094911b17721a748158bd08027000c0e48004801f001c05d8317037900360048005000600040058615002a16b400382290492162c80b87d480130004002801b0029000600180090086001400780008013001400180090c2a00542d68007034209242a882288013001c37282748007001c004800f001a000c1f8845080070014004800f001a0e5c009838b07320e5400380150186120c0d680030b5a0ff40d081a50e5e0d343698331003a087c12182171f76376a009c007002a06b400185ad0c2211440d08228801b003c0048007000a00540d68003001a1002007c007037e0012004c005000e06fc004400d8912123c0d2821b040e0d3a004c005002a0034003800f072a004c1f98008802700140038395002603b40254013800a001c11580150b5a14740bd86111fa60324088400f800e001400a80c3037500260d28fd7069e18441098178800b004c240800f0056001400c800707e6091400881cd07e6001c00487a71f360f641e381888033003c00283f5034a3f5c0e681dd07e600ac17e84810026001c0088019041600240bc8f9b0faa1e9c34d83c7051a06240c7809e803300440ef81cd03ba07641fa82fd000e3e1c091804d008206a400c83c71f3500665038ab100de008403c40058056001c00c801f072a0ccc1a0833f03aa004400286c71b8a373c03b8da0803f0fec007801903be07cc01584810026001c25f802707ce007c0dd8387000a06e412d820b1af61df435686c30d9603547b48cf901d60ba40a880f30f4d007e003801f0022077c18b810302360754091823508c63e6c3d38023122a0f1c01e849a804f001c797801f822609c40dd4019805609a2007c0070442009c20081a5000e003c014805c801f009c20081cd0022001c013800f05a61204009802d07a6058c20081d9003e146409183e70e16188c00c877d13ba012454a8b9514922d3c26d816d0a4d00661e982d3078e00bc12c8a11133a0bfc146816b003207f4655402f831e442c0d88f51108600bc0e389e909aa23b2017c1b10f761e8426d884f1e122d92016c02707f100a60298058803f00440e681d9000e0f9c014877b078e06a45a689db003e2a4c2a78097050a2e6a014c0f10efe06a45b58a071562153c04b82851795009e01381dd000e2bfc01381dd072a001c0fc8032804f0e641ca84810026001c01582d306820b4c01f8011122a1f5419f81fb03aa1d4c0c183090cae1c7435b80e717ad008e0088007122a0f9c067837b06fa06a2010cff11471007e3bf8b708027001c00f8027000e007c009805b018a001a00fc0070046135c01180070026120402d801f0042043c0088f2f01d209dc1a28339006e042a011c007003e1204009805b07e60022010c013000e0e641fa805b0ebe173c37b401f8026001c169801f0086017a00fc2d3008a001c12a80290026058c20083f9002206840d384810336048c10580190c8a04d401790ae80330684169804504aa011c0c1876b0d8a1b0c35b80211d59004e24080190026001c38d801f0ef21f2c0708975024e2abc1ec82f50489007e00980070302009c2f2801f042201841f7817a8033001c1108019072a008c37281d907f2001c1f384810061008e00c83950e36001c13980110046013419d802d0d6e346424080e0805b3b4c1598e6c804700641388f2f000e0044139825b072a1c8c02783450676120400380e904ee0dfc1f9836f004500660f98007005a07540fc8019037602ec06f81bd0c32019200cc00703f200d400c4065800e06ec0ee80c30162040c089811b045a05d4231806b05ae0e2c1f780ab0309017e1cc805b8336004201ac007072a0d0411c82250baa03ec01f80110e3a060a018c01101d2008c1bf800f801e0acc1558e9480570884003402397120f1c5b7401f83a2083c0c0802300c5006e00385ab04460032007ce55057239ba000c401002a000c0f986890022001c00f85df005600041558abf0036003c8968551091230cc0a88083187500ae3eb819701b5007e2d5814b003e1bb43b0400180060034000802d00361b9200fc14b02423e3200dc5ab0e7a022c7fb400d80ce000c01682711e5e010c1fd8273079e0c5c10581f30b5611dc39e8ff707d2413434286ed068a05243b78489091e006c0a8827304b609c4006801f006a0194015840d1a8500ae3918c871b4a02246b9401f8a0a33ba006c0d719ee1b0c67a40038b563fdc001800d034a0d1c1a781a1019202e43a0868509061d6c1b0805b035a40f41f9806c801b007c00180c90172030c3a085ab0802)) (q (ReplayFast.packedGroup 3 0xc00a800107c6430a001c015000e006400180a3039e0032001c007000a004c00a800b015e00640018709002215e42d4803a8023001400980150002002c1f98197000e004412e4019802a40f4000401583c2004c002826900d2004c002859f002a015c00383f3040214ac2e04015800e0fe40f182008027009400a8011a25e0002006c3fb034a00040cb83c3000a0fe40018007069e1c2405780628017028c00381e300721002002c009001600048618007001600040048005034e0142005c1e1000b001400382390baa03ec005800d001f00241fd400d87de0ccc1de80170001002e003800503922bfa002c0050013) (ReplayFast.packedGroup 1 0xc0ee800f000a005c00083ef21861c5483740058006077400483fc8007005c0008003000e0f8c0f38f1c8007004c0018005000e0b4c1fa84d68007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27046 : (runProg 6 (evenMask 217) (s27046,get4 s27046 0) p27046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h96 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z4892,Z906,Z906⟩,⟨(R (R u96 (R Z1677 u94 94) 96) u128 128),(R Z6242 u16 16),(R (R u96 (R Z1677 u94 94) 96) u128 128),(R (R u96 (R Z1677 u94 94) 96) u128 128)⟩,⟨(R u49 Z2529 49),Z7449,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1036,Z5220,Z1036,Z1036⟩,⟨Z1975,(R Z6766 u16 16),Z1975,Z1975⟩,⟨Z2754,(R Z7603 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u70 Z381 70),Z4352,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1205 56),(R Z5424 u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u90 Z2992 90)⟩,⟨⟨Z611,Z4739,Z611,Z611⟩,⟨Z1433,Z5691,Z1433,Z1433⟩,⟨(R u109 Z2322 109),(R Z7321 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4950,Z962,Z962⟩,⟨Z1780,Z6410,Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z7494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4040,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1091 u87 87),Z5290,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,Z6796,Z2022,Z2022⟩,⟨(R u127 Z2830 127),(R Z7657 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z398,(R Z4416 u87 87),Z398,Z398⟩,⟨(R Z1278 u26 26),Z5479,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2213 43),Z7112,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3067⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4785 u87 87),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u96 Z1456 96),Z5735,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2358 109),(R Z7349 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,Z5000,Z996,Z996⟩,⟨Z1856,(R Z6498 u94 94),Z1856,Z1856⟩,⟨Z2652,Z7529,Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4196,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1124 70),(R Z5328 u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u56 Z2055 56),(R Z6839 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2856 56),Z7708,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4542,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1348 90),(R Z5527 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2242,(R Z7175 u16 16),Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z772 u111 111),(R Z4817 u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1515 u94 94),Z5823,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7375 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨Z1885,Z6646,Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7574,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z4272,Z348,Z348⟩,⟨Z1155,Z5387,Z1155,Z1155⟩,⟨Z2079,Z6871,Z2079,Z2079⟩,⟨(R Z2971 u26 26),(R Z7778 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4652,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,(R Z5572 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2274 107),(R Z7297 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u96 (R u78 Z819 78) 96),Z4869,(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨(R u96 Z1601 96),Z5990,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2513 113),Z7413,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z923 90),(R Z4923 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7456 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3974,Z186,Z186⟩,⟨Z1040,(R Z5233 u87 87),Z1040,Z1040⟩,⟨(R u70 Z1985 70),(R (R Z6770 u16 16) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2777,Z7623,Z2777,Z2777⟩⟩,⟨⟨Z385,Z4364,Z385,Z385⟩,⟨Z1213,(R Z5429 u87 87),Z1213,Z1213⟩,⟨Z2175,Z7084,Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨Z616,Z4744,Z616,Z616⟩,⟨(R (R Z1439 u26 26) u32 32),Z5700,(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u109 Z2326 109),(R Z7325 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u87 87),Z4963,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1807,Z6426,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R Z7503 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z5298,Z1096,Z1096⟩,⟨Z2041,Z6804,Z2041,Z2041⟩,⟨(R u56 Z2843 56),Z7663,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1284 90),Z5486,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2225 43),Z7131,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3087⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4791,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1467,Z5744,Z1467,Z1467⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7357 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z5010,Z1000,Z1000⟩,⟨Z1866,(R Z6534 u94 94),Z1866,Z1866⟩,⟨Z2668,(R Z7534 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4228,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u70 Z1131 70),(R Z5338 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2060,Z6845,Z2060,Z2060⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7737 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4592,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5535 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2246 43),Z7196,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z776 u111 111),(R Z4823 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z5830,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2491 49),(R Z7388 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨Z1889,Z6682,Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7584,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4296,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1160,Z5394,Z1160,Z1160⟩,⟨Z2086,Z6879,Z2086,Z2086⟩,⟨(R u90 Z2976 90),(R Z7787 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,Z4668,Z565,Z565⟩,⟨Z1399,(R Z5579 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2278 107),(R Z7302 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u96 Z823 96),Z4874,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6007,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u113 Z2517 113),Z7418,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4935,Z936,Z936⟩,⟨Z1754,Z6334,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z7463,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,(R Z3996 u87 87),Z190,Z190⟩,⟨Z1064,Z5263,Z1064,Z1064⟩,⟨(R u70 Z1989 70),Z6779,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2782 u120 120),Z7635,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4392 u87 87),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u96 Z1238 96),Z5452,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2179,Z7090,Z2179,Z2179⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4749,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1446 96),Z5720,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 Z2330 45),(R Z7329 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),(R Z4972 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),Z6442,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z7507,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4080,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1102,Z5310,Z1102,Z1102⟩,⟨(R Z2047 u111 111),Z6812,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7679,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨Z1306,Z5494,Z1306,Z1306⟩,⟨(R u107 Z2230 107),(R Z7139 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z747 u16 16),Z4796,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1475,Z5791,Z1475,Z1475⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7362 u16 16) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z5027,Z1004,Z1004⟩,⟨Z1876,Z6558,Z1876,Z1876⟩,⟨(R Z2675 u120 120),Z7547,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z308,Z4244,Z308,Z308⟩,⟨(R u70 Z1140 70),Z5358,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2064,(R Z6853 u94 94),Z2064,Z2064⟩,⟨(R u113 Z2928 113),Z7749,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4612,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R Z5557 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z7223,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 Z3169 64)⟩,⟨⟨Z808,Z4846,Z808,Z808⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5845,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2505 49),Z7398,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z1027,Z5200,Z1027,Z1027⟩,⟨(R u109 Z1930 109),(R Z6732 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7594,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z4308,Z363,Z363⟩,⟨Z1164,Z5406,Z1164,Z1164⟩,⟨(R Z2096 u120 120),(R (R Z7059 u16 16) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2983,(R Z7792 u94 94),Z2983,Z2983⟩⟩,⟨⟨Z589,Z4698,Z589,Z589⟩,⟨Z1408,Z5660,Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z7309 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4880,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1657 96),Z6122,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2521 113),Z7428,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,Z4941,Z957,Z957⟩,⟨Z1772,Z6374,Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z7479,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z4026,Z194,Z194⟩,⟨Z1076,Z5282,Z1076,Z1076⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,⟨(R Z2786 u120 120),(R Z7653 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4404 u87 87),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5462,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2204,Z7103,Z2204,Z2204⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z660 109),Z4779,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 (R u90 Z1452 90) 96),Z5727,(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨(R u45 Z2335 45),(R Z7339 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4995,Z992,Z992⟩,⟨Z1841,Z6466,Z1841,Z1841⟩,⟨(R u56 Z2645 56),Z7517,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4110,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1110,Z5321,Z1110,Z1110⟩,⟨Z2051,Z6824,Z2051,Z2051⟩,⟨(R u56 Z2852 56),Z7693,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4528,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),Z5501,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2238 107),Z7148,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z752,Z4807,Z752,Z752⟩,⟨Z1506,Z5809,Z1506,Z1506⟩,⟨(R Z2457 u16 16),(R (R Z7366 u16 16) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z5034,Z1009,Z1009⟩,⟨Z1881,(R Z6590 u94 94),Z1881,Z1881⟩,⟨(R Z2679 u120 120),Z7570,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z330,(R Z4260 u87 87),Z330,Z330⟩,⟨Z1151,Z5368,Z1151,Z1151⟩,⟨(R u56 Z2068 56),Z6863,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2958,(R Z7771 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z547 107),Z4626,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R Z5566 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2270 107),(R Z7293 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3176⟩,⟨⟨(R u96 (R u78 Z815 78) 96),Z4854,(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,⟨Z1586,Z5866,Z1586,Z1586⟩,⟨(R u113 Z2509 113),Z7403,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1032,Z5206,Z1032,Z1032⟩,⟨Z1955,Z6742,Z1955,Z1955⟩,⟨Z2734,(R Z7599 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4328,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1172,(R Z5419 u87 87),Z1172,Z1172⟩,⟨(R Z2101 u120 120),(R Z7064 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2987 90),Z7818,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z599,Z4724,Z599,Z599⟩,⟨Z1413,Z5678,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z7315 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4886,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),Z6182,(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨(R u49 Z2525 49),Z7436,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3604,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z907 u26 26),Z4895,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6246 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7453 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z183,Z3875,Z183,Z183⟩,⟨Z1037,(R Z5224 u87 87),Z1037,Z1037⟩,⟨(R u70 Z1979 70),(R Z6767 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2759,Z7607,Z2759,Z2759⟩⟩,⟨⟨(R u70 Z382 70),Z4358,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1207,(R Z5425 u87 87),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7074,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2993⟩,⟨⟨Z612,Z4740,Z612,Z612⟩,⟨(R (R Z1434 u26 26) u32 32),Z5695,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u109 Z2323 109),(R Z7322 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z4952 u87 87),Z970,Z970⟩,⟨Z1781,(R Z6414 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z7496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4042,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1093,Z5293,Z1093,Z1093⟩,⟨Z2025,(R Z6797 u94 94),Z2025,Z2025⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7658 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R Z1279 u26 26),Z5482,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2214 43),Z7113,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4787,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u96 Z1457 96),Z5736,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7353 u16 16) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z997,Z5003,Z997,Z997⟩,⟨Z1858,Z6506,Z1858,Z1858⟩,⟨Z2662,(R Z7531 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z4200 u87 87),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1125,(R Z5331 u87 87),Z1125,Z1125⟩,⟨(R u56 Z2057 56),Z6840,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7728,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4544,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1349 90),(R Z5529 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2243 43),(R Z7183 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z773 u111 111),(R Z4819 u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1516 u94 94),Z5825,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7378 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1020,Z5044,Z1020,Z1020⟩,⟨Z1886,Z6658,Z1886,Z1886⟩,⟨(R u49 Z2700 49),Z7576,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4280,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1156,Z5388,Z1156,Z1156⟩,⟨Z2080,Z6872,Z2080,Z2080⟩,⟨(R Z2972 u26 26),(R Z7782 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4656,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,(R Z5574 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2275 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u96 Z820 96),Z4870,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z5994 u94 94),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u113 Z2514 113),(R Z7414 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z924 90),Z4930,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7457 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3984,Z187,Z187⟩,⟨Z1041,Z5253,Z1041,Z1041⟩,⟨Z1986,(R Z6773 u16 16),Z1986,Z1986⟩,⟨Z2778,Z7625,Z2778,Z2778⟩⟩,⟨⟨Z387,(R Z4378 u87 87),Z387,Z387⟩,⟨(R u56 Z1217 56),Z5443,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2176,Z7085,Z2176,Z2176⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z617,Z4745,Z617,Z617⟩,⟨(R u96 (R u90 Z1440 90) 96),Z5705,(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R u109 Z2327 109),(R Z7326 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u87 87),Z4964,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1815 107),Z6430,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z7504,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1097,Z5301,Z1097,Z1097⟩,⟨(R Z2043 u111 111),Z6806,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2844 56),Z7669,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1286 90),Z5489,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2226 107),Z7132,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3093⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4792,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1468,Z5745,Z1468,Z1468⟩,⟨(R u109 Z2363 109),(R Z7358 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,Z5023,Z1001,Z1001⟩,⟨Z1869,Z6542,Z1869,Z1869⟩,⟨Z2669,(R Z7535 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4232,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u70 Z1133 70),Z5352,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u56 Z2061 56),(R Z6850 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2863 56),(R Z7738 u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4596,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5537 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2247 43),Z7197,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z804 78),(R Z4824 u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5835,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u49 Z2495 49),(R Z7390 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨Z1024,Z5054,Z1024,Z1024⟩,⟨(R u45 Z1892 45),Z6690,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7588 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4302,Z353,Z353⟩,⟨Z1161,Z5398,Z1161,Z1161⟩,⟨Z2088,Z7047,Z2088,Z2088⟩,⟨Z2978,(R Z7788 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨Z1400,(R Z5584 u87 87),Z1400,Z1400⟩,⟨Z2294,(R Z7303 u16 16),Z2294,Z2294⟩,(R u127 Z3252 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4876,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1611 127),Z6010,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),Z7419,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z4937,Z941,Z941⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7464,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,⟨Z1065,Z5265,Z1065,Z1065⟩,⟨Z1990,Z6781,Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R Z7643 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4396 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1239,Z5457,Z1239,Z1239⟩,⟨Z2201,Z7097,Z2201,Z2201⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4768,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1448,Z5722,Z1448,Z1448⟩,⟨(R u45 Z2331 45),(R Z7330 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z4974 u87 87),Z989,Z989⟩,⟨(R u107 Z1830 107),Z6450,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z7508,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4096,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1104,(R Z5313 u87 87),Z1104,Z1104⟩,⟨(R Z2048 u111 111),Z6813,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7682,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z459,Z4518,Z459,Z459⟩,⟨(R u90 Z1335 90),Z5496,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2232 107),(R Z7140 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z748 u16 16),Z4797,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,Z5797,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7363 u16 16) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,Z5030,Z1005,Z1005⟩,⟨Z1877,(R Z6574 u94 94),Z1877,Z1877⟩,⟨(R Z2676 u120 120),Z7562,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z309,Z4246,Z309,Z309⟩,⟨(R Z1143 u94 94),Z5360,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2065 56),(R Z6854 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),Z7759,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4614,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1361,(R Z5560 u87 87),Z1361,Z1361⟩,⟨(R u43 Z2251 43),(R Z7229 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u96 Z809 96),Z4847,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1572,Z5854,Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z7399,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z1028,Z5202,Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z6738,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7595,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,(R Z4315 u87 87),Z372,Z372⟩,⟨Z1165,Z5409,Z1165,Z1165⟩,⟨(R Z2098 u120 120),(R Z7060 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2984,Z7798,Z2984,Z2984⟩⟩,⟨⟨(R Z590 u16 16),Z4700,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7310 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4881,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1659 96),Z6130,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨Z2522,Z7429,Z2522,Z2522⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,Z4946,Z958,Z958⟩,⟨Z1774,Z6382,Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z7489,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4028,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨Z2018,Z6789,Z2018,Z2018⟩,⟨Z2787,(R Z7654 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z395 70),(R Z4410 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨Z2206,Z7108,Z2206,Z2206⟩,Z3052⟩,⟨⟨(R u109 Z663 109),Z4781,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1453 90),Z5729,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2337 45),(R (R Z7344 u16 16) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z993,Z4996,Z993,Z993⟩,⟨Z1847,Z6470,Z1847,Z1847⟩,⟨(R u56 Z2646 56),(R Z7522 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4112,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1113,Z5322,Z1113,Z1113⟩,⟨(R u56 Z2052 56),Z6825,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),(R Z7700 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4532,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),Z5506,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2239 107),Z7152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z756,Z4808,Z756,Z756⟩,⟨Z1507,Z5814,Z1507,Z1507⟩,⟨Z2479,(R (R Z7367 u16 16) u94 94),Z2479,Z2479⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z5037,Z1016,Z1016⟩,⟨Z1882,(R Z6594 u94 94),Z1882,Z1882⟩,⟨(R Z2680 u120 120),Z7571,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z333,Z4266,Z333,Z333⟩,⟨Z1152,Z5371,Z1152,Z1152⟩,⟨(R u56 Z2069 56),Z6864,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2963,(R Z7772 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z548 107),Z4628,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,(R Z5567 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2271 107),(R Z7294 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3189⟩,⟨⟨(R u78 Z816 78),Z4856,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1589,Z5974,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z7406,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨Z1033,(R Z5208 u87 87),Z1033,Z1033⟩,⟨Z1964,Z6743,Z1964,Z1964⟩,⟨(R u56 Z2748 56),(R Z7600 u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4336,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1173,(R Z5420 u87 87),Z1173,Z1173⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7065 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2988 90),Z7823,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z602,Z4734,Z602,Z602⟩,⟨Z1421,Z5681,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z7316 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3276 64)⟩,⟨⟨Z883,Z4887,Z883,Z883⟩,⟨(R (R u96 (R Z1674 u94 94) 96) u128 128),Z6186,(R (R u96 (R Z1674 u94 94) 96) u128 128),(R (R u96 (R Z1674 u94 94) 96) u128 128)⟩,⟨(R u49 Z2526 49),(R Z7444 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u26 26),Z4896,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6258 u16 16) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7454 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1038,(R Z5230 u87 87),Z1038,Z1038⟩,⟨Z1981,(R Z6768 u16 16),Z1981,Z1981⟩,⟨Z2768,Z7608,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z383 70),Z4360,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1208 56),(R Z5426 u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,Z7078,Z2155,Z2155⟩,Z2999⟩,⟨⟨Z614,Z4742,Z614,Z614⟩,⟨(R (R Z1435 u26 26) u32 32),Z5696,(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u109 Z2324 109),(R (R Z7323 u16 16) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z4960,Z971,Z971⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z7501,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4044,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1094 u87 87),Z5295,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2032,Z6800,Z2032,Z2032⟩,⟨(R u56 Z2841 56),Z7661,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4472,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1281 90),Z5483,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2216 43),Z7122,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3076⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4788,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u96 Z1458 96),Z5740,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u109 Z2360 109),(R Z7355 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3760,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z5007,Z998,Z998⟩,⟨Z1862,Z6514,Z1862,Z1862⟩,⟨Z2663,(R Z7532 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z289 70),Z4220,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1127 70),(R Z5335 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2058,Z6842,Z2058,Z2058⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7735 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4546,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1353 90),(R Z5530 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2244 43),(R Z7184 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z774 u111 111),(R Z4820 u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1517 u94 94),Z5826,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7379 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,Z5045,Z1021,Z1021⟩,⟨Z1887,Z6662,Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4288,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1158,Z5391,Z1158,Z1158⟩,⟨Z2082,Z6874,Z2082,Z2082⟩,⟨Z2973,(R Z7783 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z558 107),Z4662,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1394,(R Z5575 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2276 107),(R Z7299 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z821,Z4871,Z821,Z821⟩,⟨(R u96 Z1604 96),Z6005,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2515 113),Z7415,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z927 90),Z4932,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1731,(R Z6314 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7458 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z188,Z3986,Z188,Z188⟩,⟨Z1044,Z5255,Z1044,Z1044⟩,⟨(R u70 Z1987 70),(R Z6774 u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2780,Z7628,Z2780,Z2780⟩⟩,⟨⟨Z388,(R Z4380 u87 87),Z388,Z388⟩,⟨(R u56 Z1220 56),Z5449,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,(R Z7086 u94 94),Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨(R u90 Z1441 90),Z5718,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7327 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨(R Z985 u87 87),(R Z4967 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1819 107),Z6434,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z7505,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4068 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z5304,Z1099,Z1099⟩,⟨(R Z2044 u111 111),Z6808,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7674,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1287 90),Z5491,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2228 107),(R Z7137 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3098⟩,⟨⟨Z724,Z4793,Z724,Z724⟩,⟨Z1471,Z5750,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7359 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z5024,Z1002,Z1002⟩,⟨Z1873,Z6550,Z1873,Z1873⟩,⟨Z2670,(R Z7536 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z296 70),Z4234,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1134,Z5354,Z1134,Z1134⟩,⟨Z2062,(R Z6851 u94 94),Z2062,Z2062⟩,⟨Z2893,(R Z7739 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5539 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2248 43),Z7215,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u96 (R u78 Z806 78) 96),Z4843,(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5841,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2496 49),(R Z7392 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨Z1025,Z5193,Z1025,Z1025⟩,⟨(R u109 Z1918 109),Z6694,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7592,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z4304,Z359,Z359⟩,⟨Z1162,Z5401,Z1162,Z1162⟩,⟨Z2090,(R Z7056 u16 16),Z2090,Z2090⟩,⟨(R u90 Z2979 90),(R Z7789 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4684,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,Z5654,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z7307 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1614 127),Z6022,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2519 113),(R Z7425 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,(R Z4938 u87 87),Z953,Z953⟩,⟨Z1756,Z6354,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7474,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,Z4016,Z192,Z192⟩,⟨Z1067,Z5266,Z1067,Z1067⟩,⟨Z1996,(R Z6784 u94 94),Z1996,Z1996⟩,⟨(R Z2784 u120 120),Z7648,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4398 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1241 96),Z5459,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,(R Z7098 u94 94),Z2202,Z2202⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4770 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 (R u90 Z1450 90) 96),Z5723,(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,⟨(R u45 Z2332 45),(R (R Z7334 u16 16) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z4976 u87 87),Z990,Z990⟩,⟨Z1837,Z6454,Z1837,Z1837⟩,⟨Z2626,Z7510,Z2626,Z2626⟩⟩,⟨⟨(R u70 Z277 70),Z4102,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1106,Z5316,Z1106,Z1106⟩,⟨Z2049,(R Z6820 u94 94),Z2049,Z2049⟩,⟨(R u56 Z2850 56),Z7683,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4520,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),Z5497,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2233 107),(R Z7141 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3102⟩,⟨⟨(R Z749 u16 16),(R Z4799 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1490,Z5805,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7364 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,Z5031,Z1006,Z1006⟩,⟨Z1879,(R Z6582 u94 94),Z1879,Z1879⟩,⟨(R Z2677 u120 120),Z7568,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z310,Z4248,Z310,Z310⟩,⟨Z1149,Z5361,Z1149,Z1149⟩,⟨(R u56 Z2066 56),Z6857,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,Z7764,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4616,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,(R Z5561 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z7234,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u96 Z811 96),Z4850,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1583,Z5855,Z1583,Z1583⟩,⟨(R u113 Z2507 113),Z7400,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z1030,Z5203,Z1030,Z1030⟩,⟨Z1939,(R Z6739 u94 94),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7597 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R Z4316 u87 87),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1166,Z5410,Z1166,Z1166⟩,⟨(R Z2099 u120 120),(R Z7062 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2985 90),Z7808,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z593,Z4702,Z593,Z593⟩,⟨Z1410,Z5675,Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R (R Z7311 u16 16) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4883,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1668 96),(R Z6134 u94 94),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u49 Z2523 49),Z7430,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z4947,Z959,Z959⟩,⟨Z1778,Z6402,Z1778,Z1778⟩,⟨Z2574,(R Z7492 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1089 u87 87),Z5286,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2020,Z6794,Z2020,Z2020⟩,⟨(R u56 Z2797 56),(R Z7655 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z396,(R Z4412 u87 87),Z396,Z396⟩,⟨(R Z1275 u26 26),Z5476,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2211 43),(R Z7109 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u109 Z664 109),Z4782,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1454 90),Z5730,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2356 109),(R Z7345 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,Z4997,Z994,Z994⟩,⟨Z1850,Z6478,Z1850,Z1850⟩,⟨(R u56 Z2647 56),Z7526,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 Z285 70),Z4116,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1119 u6 6),Z5324,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2053,Z6833,Z2053,Z2053⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7701 u94 94),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4534,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1343 90),(R Z5521 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2240 107),Z7158,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨Z758,Z4810,Z758,Z758⟩,⟨(R Z1513 u94 94),Z5817,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7372 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5039,Z1017,Z1017⟩,⟨Z1883,Z6634,Z1883,Z1883⟩,⟨Z2681,Z7572,Z2681,Z2681⟩⟩,⟨⟨Z335,Z4268,Z335,Z335⟩,⟨Z1153,Z5384,Z1153,Z1153⟩,⟨Z2076,Z6869,Z2076,Z2076⟩,⟨(R Z2968 u26 26),(R Z7773 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4632,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,(R Z5569 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2272 107),(R Z7295 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3201⟩,⟨⟨(R u96 (R u78 Z817 78) 96),Z4857,(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨(R (R Z1594 u32 32) u63 63),Z5978,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u113 Z2511 113),Z7411,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,⟨Z1034,Z5217,Z1034,Z1034⟩,⟨(R Z1969 u6 6),Z6758,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2749 56),(R Z7601 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4348,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1201,(R Z5422 u87 87),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7068,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2990 90),Z7843,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z605,Z4735,Z605,Z605⟩,⟨Z1422,Z5684,Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R Z7317 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z904 u26 26),Z4889,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),Z6218,(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,⟨(R u49 Z2527 49),Z7445,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3609,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z920 90),Z4901,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6278 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7455 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3892,Z185,Z185⟩,⟨Z1039,(R Z5232 u87 87),Z1039,Z1039⟩,⟨(R u70 Z1982 70),(R Z6769 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,Z7619,Z2769,Z2769⟩⟩,⟨⟨Z384,Z4362,Z384,Z384⟩,⟨(R u56 Z1211 56),(R Z5428 u87 87),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2174,Z7082,Z2174,Z2174⟩,(R u43 Z3009 43)⟩,⟨⟨Z615,Z4743,Z615,Z615⟩,⟨(R Z1438 u32 32),Z5699,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u109 Z2325 109),(R Z7324 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z4961,Z982,Z982⟩,⟨(R u43 Z1789 43),Z6422,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7502,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z5296,Z1095,Z1095⟩,⟨Z2038,Z6801,Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7662,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1283 90),Z5485,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2223 43),(R Z7128 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3080⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4790,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1466,Z5741,Z1466,Z1466⟩,⟨(R u109 Z2361 109),(R Z7356 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3761,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,Z5009,Z999,Z999⟩,⟨Z1863,Z6518,Z1863,Z1863⟩,⟨Z2664,(R Z7533 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4224,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1128,(R Z5337 u87 87),Z1128,Z1128⟩,⟨(R u56 Z2059 56),Z6843,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2859 56),(R Z7736 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4548,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5533 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2245 43),(R Z7193 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R Z775 u111 111),(R Z4821 u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1528,Z5829,Z1528,Z1528⟩,⟨(R u49 Z2490 49),(R Z7384 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1022,Z5048,Z1022,Z1022⟩,⟨Z1888,Z6674,Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7583,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4294,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1159,Z5392,Z1159,Z1159⟩,⟨Z2084,Z6876,Z2084,Z2084⟩,⟨Z2975,(R Z7784 u94 94),Z2975,Z2975⟩⟩,⟨⟨Z559,Z4664,Z559,Z559⟩,⟨Z1397,(R Z5578 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2277 107),(R Z7301 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u96 Z822 96),Z4873,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6006,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u113 Z2516 113),Z7417,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z4934,Z932,Z932⟩,⟨Z1742,Z6326,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7462,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,Z3988,Z189,Z189⟩,⟨Z1063,Z5256,Z1063,Z1063⟩,⟨(R u70 Z1988 70),(R Z6775 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2781 u120 120),(R Z7634 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z389,(R Z4388 u87 87),Z389,Z389⟩,⟨(R Z1222 u32 32),Z5451,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2178,Z7089,Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨(R u45 Z634 45),Z4748,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1442 90),Z5719,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2329,(R Z7328 u16 16),Z2329,Z2329⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z4970 u87 87),Z986,Z986⟩,⟨(R u107 Z1827 107),Z6438,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7506,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1100,Z5305,Z1100,Z1100⟩,⟨(R Z2046 u111 111),(R Z6809 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2847 56),Z7678,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4504,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1290 90),Z5492,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2229 107),(R Z7138 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z746 u16 16),Z4794,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1474,Z5789,Z1474,Z1474⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7360 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨Z1003,Z5026,Z1003,Z1003⟩,⟨Z1875,Z6554,Z1875,Z1875⟩,⟨Z2674,Z7544,Z2674,Z2674⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u70 Z1137 70),Z5357,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u56 Z2063 56),(R Z6852 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2902 49),Z7743,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4610,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5540 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2249 43),(R Z7218 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3158⟩,⟨⟨(R u78 Z807 78),Z4844,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5844,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2499 49),(R Z7393 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3501⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z1026,Z5199,Z1026,Z1026⟩,⟨(R u109 Z1924 109),Z6702,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z7593,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4306,Z360,Z360⟩,⟨Z1163,Z5405,Z1163,Z1163⟩,⟨Z2093,(R Z7058 u16 16),Z2093,Z2093⟩,⟨(R u90 Z2982 90),(R Z7791 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z588 u16 16),Z4688,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z5658,Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z7308 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4878,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1656 96),Z6118,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2520 113),Z7426,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z4940,Z954,Z954⟩,⟨Z1768,(R Z6366 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z7475,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z4024,Z193,Z193⟩,⟨Z1068,Z5280,Z1068,Z1068⟩,⟨Z2006,Z6787,Z2006,Z2006⟩,⟨Z2785,(R Z7652 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u70 Z393 70),(R Z4400 u87 87),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u96 Z1244 96),Z5461,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,Z7102,Z2203,Z2203⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4778,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 (R u90 Z1451 90) 96),Z5726,(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,⟨(R u45 Z2334 45),(R Z7337 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R Z4977 u87 87),Z991,Z991⟩,⟨Z1840,(R Z6458 u94 94),Z1840,Z1840⟩,⟨Z2628,Z7512,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4104,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1108,Z5318,Z1108,Z1108⟩,⟨Z2050,Z6823,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7689,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z483 u26 26),Z4524,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),Z5500,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2234 107),(R Z7142 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z750,Z4804,Z750,Z750⟩,⟨Z1503,Z5808,Z1503,Z1503⟩,⟨Z2435,(R (R Z7365 u16 16) u94 94),Z2435,Z2435⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1008,Z5033,Z1008,Z1008⟩,⟨Z1880,(R Z6586 u94 94),Z1880,Z1880⟩,⟨Z2678,(R Z7569 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z320,(R Z4258 u87 87),Z320,Z320⟩,⟨Z1150,Z5364,Z1150,Z1150⟩,⟨Z2067,Z6858,Z2067,Z2067⟩,⟨Z2946,(R Z7770 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4624,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R Z5563 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2269 107),(R Z7261 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u96 Z813 96),Z4853,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1584,Z5860,Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z7402 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1031,Z5205,Z1031,Z1031⟩,⟨Z1943,Z6740,Z1943,Z1943⟩,⟨Z2731,(R Z7598 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4326,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1167,Z5415,Z1167,Z1167⟩,⟨(R Z2100 u120 120),(R Z7063 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2986,Z7813,Z2986,Z2986⟩⟩,⟨⟨Z596,Z4704,Z596,Z596⟩,⟨Z1411,Z5677,Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z7312 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4884,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R Z1672 u94 94) 96),Z6150,(R u96 (R Z1672 u94 94) 96),(R u96 (R Z1672 u94 94) 96)⟩,⟨(R u49 Z2524 49),(R Z7435 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z4949,Z960,Z960⟩,⟨Z1779,Z6406,Z1779,Z1779⟩,⟨Z2575,Z7493,Z2575,Z2575⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4032,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1090 u87 87),Z5287,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2021,Z6795,Z2021,Z2021⟩,⟨(R u127 Z2827 127),(R Z7656 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z397,(R Z4414 u87 87),Z397,Z397⟩,⟨(R Z1276 u26 26),Z5478,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2212 43),Z7110,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u78 Z698 78),Z4784,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 Z1455 90),Z5733,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2357 109),(R Z7348 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z4999,Z995,Z995⟩,⟨Z1853,Z6482,Z1853,Z1853⟩,⟨Z2648,Z7527,Z2648,Z2648⟩⟩,⟨⟨(R u70 Z286 70),Z4192,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1122,Z5325,Z1122,Z1122⟩,⟨Z2054,Z6834,Z2054,Z2054⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7707,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4536,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1347 90),(R Z5525 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7163,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u109 Z3137 109)⟩,⟨⟨Z767,Z4811,Z767,Z767⟩,⟨(R Z1514 u94 94),Z5818,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2483 u111 111),(R Z7373 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5040,Z1018,Z1018⟩,⟨Z1884,Z6638,Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7573,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4270,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1154,Z5385,Z1154,Z1154⟩,⟨Z2077,Z6870,Z2077,Z2077⟩,⟨(R Z2970 u26 26),(R Z7776 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z554 107),Z4640,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1387,(R Z5570 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2273 107),(R Z7296 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u78 Z818 78),Z4868,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u96 Z1599 96),Z5986,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),Z7412,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩⟩,⟨⟨⟨Z177,Z3866,Z177,Z177⟩,⟨Z1035,Z5219,Z1035,Z1035⟩,⟨(R u70 Z1973 70),(R Z6764 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u56 Z2750 56),(R Z7602 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u70 Z380 70),Z4350,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1204,(R Z5423 u87 87),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7069,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2991 90),Z7844,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z608,(R Z4737 u87 87),Z608,Z608⟩,⟨Z1423,Z5688,Z1423,Z1423⟩,⟨(R u109 Z2317 109),(R Z7320 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z905 u26 26),Z4891,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R u96 Z1676 96) u128 128),(R Z6234 u16 16),(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨(R u49 Z2528 49),Z7447,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27046 ok27046)
