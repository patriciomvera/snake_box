import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s31548 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198973) (lf 3589) (lf 3589)) (node (lf 22051) (lf 6768202486936606) (lf 22051) (lf 22051)) (node (lf 8740697655) (lf 29976772656) (lf 8740697655) (lf 8740697655)) (node (lf 118435) (lf 13487828928524) (lf 118435) (lf 118435))) (node (node (lf 40178311) (lf 200053) (lf 40178311) (lf 40178311)) (node (lf 25144153739) (lf 54041646) (lf 25144153739) (lf 25144153739)) (node (lf 54366919) (lf 14524551819312) (lf 54366919) (lf 54366919)) (node (lf 120427) (lf 11704633152550) (lf 120427) (lf 120427))) (node (node (lf 2285640201) (lf 50366016) (lf 2285640201) (lf 2285640201)) (node (lf 5444222897855681550) (lf 8741143242129472) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15283559959694) (lf 16799551514734) (lf 15283559959694) (lf 15283559959694)) (node (lf 34022484723) (lf 16377276037156) (lf 34022484723) (lf 34022484723))) (node (node (lf 6414433838244998) (lf 8741136799678480) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668436978558102) (lf 16797518587912) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 31765065) (lf 5780013988191244) (lf 31765065) (lf 31765065)) (node (lf 203659) (lf 12668021796912) (lf 203659) (lf 203659)))) (node (node (node (lf 99975) (lf 214345) (lf 99975) (lf 99975)) (node (lf 45435525) (lf 8740314044999710) (lf 45435525) (lf 45435525)) (node (lf 25819968670) (lf 15348377084964) (lf 25819968670) (lf 25819968670)) (node (lf 30722597) (lf 11289068849166) (lf 30722597) (lf 30722597))) (node (node (lf 40704651) (lf 17068640497680) (lf 40704651) (lf 40704651)) (node (lf 14641550861) (lf 7261748993757238) (lf 14641550861) (lf 14641550861)) (node (lf 27030030985) (lf 28366633010) (lf 27030030985) (lf 27030030985)) (node (lf 12815647313021004) (lf 12668048011312) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 21647138445) (lf 54101582) (lf 21647138445) (lf 21647138445)) (node (lf 50684589) (lf 33338486856) (lf 50684589) (lf 50684589)) (node (lf 11828556983210000) (lf 21510518792) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 65400563) (lf 8315628749348902) (lf 65400563) (lf 65400563))) (node (node (lf 15482395) (lf 14039194295320) (lf 15482395) (lf 15482395)) (node (lf 50688695) (lf 14525347691532) (lf 50688695) (lf 50688695)) (node (lf 42571) (lf 5992632050796556) (lf 42571) (lf 42571)) (node (lf 216337) (lf 8316592164207664) (lf 216337) (lf 216337)))) (node (node (node (lf 18106885) (lf 210263) (lf 18106885) (lf 18106885)) (node (lf 61165221) (lf 7471891813004332) (lf 61165221) (lf 61165221)) (node (lf 25954181793) (lf 29974100006) (lf 25954181793) (lf 25954181793)) (node (lf 27577895) (lf 12113702576142) (lf 27577895) (lf 27577895))) (node (node (lf 45423243) (lf 15419376713758) (lf 45423243) (lf 45423243)) (node (lf 31855040141) (lf 7472306008916026) (lf 31855040141) (lf 31855040141)) (node (lf 8247326714725514) (lf 16385214307384) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34019330765) (lf 31985818684) (lf 34019330765) (lf 34019330765))) (node (node (lf 7400970914441363) (lf 8736601314180112) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 63792787) (lf 8883532683341908) (lf 63792787) (lf 63792787)) (node (lf 14872050501780) (lf 11700585649160) (lf 14872050501780) (lf 14872050501780)) (node (lf 17144228196536) (lf 8174891796815914) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 40446092) (lf 7472301445513240) (lf 40446092) (lf 40446092)) (node (lf 95803) (lf 14522663851022) (lf 95803) (lf 95803)) (node (lf 24422989) (lf 11701117277196) (lf 24422989) (lf 24422989)) (node (lf 198949) (lf 16792278825016) (lf 198949) (lf 198949)))) (node (node (node (lf 39654023) (lf 201065) (lf 39654023) (lf 39654023)) (node (lf 61174409) (lf 13219120837678) (lf 61174409) (lf 61174409)) (node (lf 5840189336398889988) (lf 14525355555882) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 24755145328712) (lf 13075780500494) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 4865508142411944966) (lf 51211318) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589009423) (lf 8883529193680954) (lf 6589009423) (lf 6589009423)) (node (lf 31729226948) (lf 28371361860) (lf 31729226948) (lf 31729226948)) (node (lf 32005804208) (lf 6486041118662692) (lf 32005804208) (lf 32005804208))) (node (node (lf 55913093) (lf 8879262948946960) (lf 55913093) (lf 55913093)) (node (lf 16792295131284) (lf 15347295998984) (lf 16792295131284) (lf 16792295131284)) (node (lf 108183) (lf 15961199507464) (lf 108183) (lf 108183)) (node (lf 16807942717) (lf 16378081343530) (lf 16807942717) (lf 16807942717))) (node (node (lf 7824008685366414) (lf 8741137873420312) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13081846043802) (lf 14522665423892) (lf 13081846043802) (lf 13081846043802)) (node (lf 52837) (lf 8385994004389900) (lf 52837) (lf 52837)) (node (lf 198961) (lf 16798721298492) (lf 198961) (lf 198961))))) (node (node (node (node (lf 9735) (lf 208189) (lf 9735) (lf 9735)) (node (lf 87715) (lf 7190827272011806) (lf 87715) (lf 87715)) (node (lf 8740695583) (lf 29980442686) (lf 8740695583) (lf 8740695583)) (node (lf 124611) (lf 8600948529221644) (lf 124611) (lf 124611))) (node (node (lf 40178309) (lf 203659) (lf 40178309) (lf 40178309)) (node (lf 8245948021818506) (lf 58769454) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54365831) (lf 15349990849584) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 12117486886954) (lf 29152811) (lf 29152811))) (node (node (lf 10876100105) (lf 15420057501768) (lf 10876100105) (lf 10876100105)) (node (lf 8737021457) (lf 33873262656) (lf 8737021457) (lf 8737021457)) (node (lf 10892384841) (lf 9638996088840) (lf 10892384841) (lf 10892384841)) (node (lf 64349909) (lf 15964957614116) (lf 64349909) (lf 64349909))) (node (node (lf 9857674860046344) (lf 33323806736) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 94777) (lf 14521858017292) (lf 94777) (lf 94777)) (node (lf 56994505) (lf 9776971914252) (lf 56994505) (lf 56994505)) (node (lf 198921) (lf 8316179847344176) (lf 198921) (lf 198921)))) (node (node (node (lf 99987) (lf 216397) (lf 99987) (lf 99987)) (node (lf 10351222040579618) (lf 8881876168130590) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8740698681) (lf 29973585956) (lf 8740698681) (lf 8740698681)) (node (lf 61196997) (lf 11426507803662) (lf 61196997) (lf 61196997))) (node (node (lf 44899979) (lf 26212326424) (lf 44899979) (lf 44899979)) (node (lf 8200149517) (lf 8880504999811126) (lf 8200149517) (lf 8200149517)) (node (lf 14870436743304) (lf 15971285258290) (lf 14870436743304) (lf 14870436743304)) (node (lf 12815647311435820) (lf 16378899782704) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 23798817423) (lf 17072546181216) (lf 23798817423) (lf 23798817423)) (node (lf 90769) (lf 27702369356) (lf 90769) (lf 90769)) (node (lf 108227) (lf 11288263542792) (lf 108227) (lf 108227)) (node (lf 64868023) (lf 22301145126) (lf 64868023) (lf 64868023))) (node (node (lf 79499) (lf 7049401782529048) (lf 79499) (lf 79499)) (node (lf 65368759) (lf 28356681740) (lf 65368759) (lf 65368759)) (node (lf 128735) (lf 6696319497816076) (lf 128735) (lf 128735)) (node (lf 205077) (lf 8390122004863024) (lf 205077) (lf 205077)))) (node (node (node (lf 51712645) (lf 212315) (lf 51712645) (lf 51712645)) (node (lf 48582281) (lf 26888671276) (lf 48582281) (lf 48582281)) (node (lf 25953923232) (lf 29974110246) (lf 25953923232) (lf 25953923232)) (node (lf 61198023) (lf 8174888038719502) (lf 61198023) (lf 61198023))) (node (node (lf 45425293) (lf 51199006) (lf 45425293) (lf 45425293)) (node (lf 31855037069) (lf 7895068232945722) (lf 31855037069) (lf 31855037069)) (node (lf 14651005453) (lf 58499132) (lf 14651005453) (lf 14651005453)) (node (lf 122479) (lf 5992772710976548) (lf 122479) (lf 122479))) (node (node (lf 18969802318852) (lf 6767238535206928) (lf 18969802318852) (lf 18969802318852)) (node (lf 48588437) (lf 33344778336) (lf 48588437) (lf 48588437)) (node (lf 45639) (lf 12112897269768) (lf 45639) (lf 45639)) (node (lf 66451187) (lf 12254899627050) (lf 66451187) (lf 66451187))) (node (node (lf 10069194215795726) (lf 25809682456) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8202774043) (lf 15348371317774) (lf 8202774043) (lf 8202774043)) (node (lf 48719) (lf 8174475453420556) (lf 48719) (lf 48719)) (node (lf 207141) (lf 16243326221372) (lf 207141) (lf 207141)))) (node (node (node (lf 43851399) (lf 209257) (lf 43851399) (lf 43851399)) (node (lf 15967658264712) (lf 14182002491438) (lf 15967658264712) (lf 15967658264712)) (node (lf 30791799493) (lf 28364546090) (lf 30791799493) (lf 30791799493)) (node (lf 33481412297) (lf 11703824700436) (lf 33481412297) (lf 33481412297))) (node (node (lf 21378702983) (lf 14594750326842) (lf 21378702983) (lf 21378702983)) (node (lf 14911036943) (lf 8739493974675520) (lf 14911036943) (lf 14911036943)) (node (lf 31729223820) (lf 16247778498628) (lf 31729223820) (lf 31729223820)) (node (lf 124531) (lf 8174890991509540) (lf 124531) (lf 124531))) (node (node (lf 6565383) (lf 8738937776406544) (lf 6565383) (lf 6565383)) (node (lf 7664854567) (lf 15349175054344) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 6909211901459464) (lf 126663) (lf 126663)) (node (lf 66450668) (lf 8316591358901290) (lf 66450668) (lf 66450668))) (node (node (lf 59064991) (lf 33862776856) (lf 59064991) (lf 59064991)) (node (lf 17205014647962) (lf 15349983509524) (lf 17205014647962) (lf 17205014647962)) (node (lf 58983) (lf 12663189958668) (lf 58983) (lf 58983)) (node (lf 199987) (lf 8176268870715454) (lf 199987) (lf 199987))))) (node (node (node (node (lf 69253) (lf 200005) (lf 69253) (lf 69253)) (node (lf 20079520533026) (lf 26885001246) (lf 20079520533026) (lf 20079520533026)) (node (lf 8471207455) (lf 31733923948) (lf 8471207455) (lf 8471207455)) (node (lf 28627557) (lf 11428945218574) (lf 28627557) (lf 28627557))) (node (node (lf 52765321) (lf 201607) (lf 52765321) (lf 52765321)) (node (lf 8200149547) (lf 6768205708162102) (lf 8200149547) (lf 8200149547)) (node (lf 14114132549) (lf 15971284734000) (lf 14114132549) (lf 14114132549)) (node (lf 62248619) (lf 13079559568426) (lf 62248619) (lf 62248619))) (node (node (lf 10884489741) (lf 14183643782220) (lf 10884489741) (lf 10884489741)) (node (lf 20897309677584) (lf 27432884296) (lf 20897309677584) (lf 20897309677584)) (node (lf 10892382737) (lf 5991119685426184) (lf 10892382737) (lf 10892382737)) (node (lf 65399525) (lf 8390120394250276) (lf 65399525) (lf 65399525))) (node (node (lf 24872563337) (lf 6766277536267288) (lf 24872563337) (lf 24872563337)) (node (lf 16257413657) (lf 14522663326732) (lf 16257413657) (lf 16257413657)) (node (lf 65389273) (lf 5991532539160588) (lf 65389273) (lf 65389273)) (node (lf 198925) (lf 23643322416) (lf 198925) (lf 198925)))) (node (node (node (lf 5509637) (lf 216399) (lf 5509637) (lf 5509637)) (node (lf 48057991) (lf 33864349726) (lf 48057991) (lf 48057991)) (node (lf 17071673) (lf 16385209064484) (lf 17071673) (lf 17071673)) (node (lf 62245541) (lf 11701385712654) (lf 62245541) (lf 62245541))) (node (node (lf 72205) (lf 12528863702046) (lf 72205) (lf 72205)) (node (lf 14645746213) (lf 8881879389356086) (lf 14645746213) (lf 14645746213)) (node (lf 15971962423432) (lf 28368205880) (lf 15971962423432) (lf 15971962423432)) (node (lf 34019333837) (lf 24738035768) (lf 34019333837) (lf 34019333837))) (node (node (lf 12114126772360) (lf 17350645315704) (lf 12114126772360) (lf 12114126772360)) (node (lf 10774259678340642) (lf 33339535436) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15725791765) (lf 6203875186985992) (lf 15725791765) (lf 15725791765)) (node (lf 31779385) (lf 13079001725990) (lf 31779385) (lf 31779385))) (node (node (lf 49100435) (lf 6768201681630232) (lf 49100435) (lf 49100435)) (node (lf 65372857) (lf 16246153205772) (lf 65372857) (lf 65372857)) (node (lf 108187) (lf 8596275604768780) (lf 108187) (lf 108187)) (node (lf 214297) (lf 16241715607602) (lf 214297) (lf 214297)))) (node (node (node (lf 43330181) (lf 215393) (lf 43330181) (lf 43330181)) (node (lf 46484105) (lf 28499290156) (lf 46484105) (lf 46484105)) (node (lf 36419) (lf 16247770634278) (lf 36419) (lf 36419)) (node (lf 62770855) (lf 6697694155796494) (lf 62770855) (lf 62770855))) (node (node (lf 53811845) (lf 51206188) (lf 53811845) (lf 53811845)) (node (lf 16241464267916) (lf 8880505536682042) (lf 16241464267916) (lf 16241464267916)) (node (lf 5984585725245949964) (lf 32002333756) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62770895) (lf 6485628801799204) (lf 62770895) (lf 62770895))) (node (node (lf 76435) (lf 14038120553488) (lf 76435) (lf 76435)) (node (lf 64317077) (lf 15343269451784) (lf 64317077) (lf 64317077)) (node (lf 6165082517612825622) (lf 12250341467144) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65918651) (lf 8175441552633898) (lf 65918651) (lf 65918651))) (node (node (lf 21650814607) (lf 7262019845134360) (lf 21650814607) (lf 21650814607)) (node (lf 5660817893911712794) (lf 15349981936654) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 114335) (lf 6274931663331340) (lf 114335) (lf 114335)) (node (lf 202023) (lf 15969252575292) (lf 202023) (lf 202023)))) (node (node (node (lf 9804456457) (lf 207213) (lf 9804456457) (lf 9804456457)) (node (lf 7931189803) (lf 50364462) (lf 7931189803) (lf 7931189803)) (node (lf 7473132551373956) (lf 16246161070122) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119525) (lf 11702191019028) (lf 119525) (lf 119525))) (node (node (lf 27824823943) (lf 14594751899712) (lf 27824823943) (lf 27824823943)) (node (lf 8468059663) (lf 8739768852584512) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732934) (lf 16248990390376) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64874163) (lf 8175440747327524) (lf 64874163) (lf 64874163))) (node (node (lf 41759383) (lf 26881331216) (lf 41759383) (lf 41759383)) (node (lf 25684176551) (lf 28355633160) (lf 25684176551) (lf 25684176551)) (node (lf 111193) (lf 13487292057608) (lf 111193) (lf 111193)) (node (lf 32830017) (lf 16240641876010) (lf 32830017) (lf 32830017))) (node (node (lf 59064985) (lf 15414394379294) (lf 59064985) (lf 59064985)) (node (lf 16793237037) (lf 16246155302932) (lf 16793237037) (lf 16793237037)) (node (lf 118501) (lf 13075507345420) (lf 118501) (lf 118501)) (node (lf 214327) (lf 16244131536964) (lf 214327) (lf 214327))))) (node (node (node (node (lf 99973) (lf 209221) (lf 99973) (lf 99973)) (node (lf 88741) (lf 27421874206) (lf 88741) (lf 88741)) (node (lf 25954184863) (lf 11704347677732) (lf 25954184863) (lf 25954184863)) (node (lf 30726757) (lf 16376747580430) (lf 30726757) (lf 30726757))) (node (node (lf 3938827) (lf 13424763366416) (lf 3938827) (lf 3938827)) (node (lf 6051088909) (lf 8738942876680246) (lf 6051088909) (lf 6051088909)) (node (lf 5912387943877872708) (lf 16383601597488) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65918635) (lf 16240655521834) (lf 65918635) (lf 65918635))) (node (node (lf 9575653213215756) (lf 17344739735628) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 50684589) (lf 8741144315871304) (lf 50684589) (lf 50684589)) (node (lf 13040392721) (lf 9776440286216) (lf 13040392721) (lf 13040392721)) (node (lf 66448085) (lf 8315216432485414) (lf 66448085) (lf 66448085))) (node (node (lf 7612489329617032) (lf 21246262296) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 50688695) (lf 14523737072652) (lf 50688695) (lf 50688695)) (node (lf 65385113) (lf 11703822603276) (lf 65385113) (lf 65385113)) (node (lf 208141) (lf 16791205083184) (lf 208141) (lf 208141)))) (node (node (node (lf 9705989) (lf 206161) (lf 9705989) (lf 9705989)) (node (lf 15829951136902) (lf 17065547160620) (lf 15829951136902) (lf 15829951136902)) (node (lf 17068593) (lf 15348109172774) (lf 17068593) (lf 17068593)) (node (lf 118375) (lf 8315213211259918) (lf 118375) (lf 118375))) (node (node (lf 4830535838627795972) (lf 13770109259806) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 23801976461) (lf 33870641206) (lf 23801976461) (lf 23801976461)) (node (lf 61709003) (lf 29978828856) (lf 61709003) (lf 61709003)) (node (lf 62245549) (lf 26348652604) (lf 62245549) (lf 62245549))) (node (node (lf 75283) (lf 66160252) (lf 75283) (lf 75283)) (node (lf 48064147) (lf 33340059726) (lf 48064147) (lf 48064147)) (node (lf 32940337861) (lf 6204150064894984) (lf 32940337861) (lf 32940337861)) (node (lf 17144231350488) (lf 12117460672554) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40708749) (lf 25004373016) (lf 40708749) (lf 40708749)) (node (lf 50688665) (lf 16797519636492) (lf 50688665) (lf 50688665)) (node (lf 17209720673434) (lf 8385306809617420) (lf 17209720673434) (lf 17209720673434)) (node (lf 215327) (lf 24717064248) (lf 215327) (lf 215327)))) (node (node (node (lf 3936775) (lf 197987) (lf 3936775) (lf 3936775)) (node (lf 61164169) (lf 33868019756) (lf 61164169) (lf 61164169)) (node (lf 100933) (lf 14523744937002) (lf 100933) (lf 100933)) (node (lf 24755145329764) (lf 15962004813838) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 6316368399) (lf 99886) (lf 6316368399) (lf 6316368399)) (node (lf 8468586027) (lf 28502960186) (lf 8468586027) (lf 8468586027)) (node (lf 31863445189) (lf 16247776925758) (lf 31863445189) (lf 31863445189)) (node (lf 62771889) (lf 8174478674646052) (lf 62771889) (lf 62771889))) (node (node (lf 55915157) (lf 17336668019728) (lf 55915157) (lf 55915157)) (node (lf 64309909) (lf 15346490689544) (lf 64309909) (lf 64309909)) (node (lf 126681) (lf 12662658330632) (lf 126681) (lf 126681)) (node (lf 32828013) (lf 13491852310570) (lf 32828013) (lf 32828013))) (node (node (lf 25677344399) (lf 7895888303269912) (lf 25677344399) (lf 25677344399)) (node (lf 25684694683) (lf 16246153730062) (lf 25684694683) (lf 25684694683)) (node (lf 59096280) (lf 6908250365648908) (lf 59096280) (lf 59096280)) (node (lf 197931) (lf 31703736380) (lf 197931) (lf 197931)))) (node (node (node (lf 9293625259201030) (lf 205711) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 5370334616419582986) (lf 17069842143278) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101959) (lf 16795916888106) (lf 101959) (lf 101959)) (node (lf 65393353) (lf 11704364717092) (lf 65393353) (lf 65393353))) (node (node (lf 14177456430730) (lf 17068653080640) (lf 14177456430730) (lf 14177456430730)) (node (lf 14914706983) (lf 27699223616) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853350202382) (lf 16798749354088) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16808995413) (lf 13491047004196) (lf 16808995413) (lf 16808995413))) (node (node (lf 48049811) (lf 8739899849088016) (lf 48049811) (lf 48049811)) (node (lf 25683644055) (lf 16246152157192) (lf 25683644055) (lf 25683644055)) (node (lf 23374361) (lf 16373517950984) (lf 23374361) (lf 23374361)) (node (lf 199555) (lf 8601227433662506) (lf 199555) (lf 199555))) (node (node (lf 25946305169) (lf 6767927609027614) (lf 25946305169) (lf 25946305169)) (node (lf 21732014455354) (lf 29974151206) (lf 21732014455354) (lf 21732014455354)) (node (lf 117411) (lf 16236615333900) (lf 117411) (lf 117411)) (lf 205113))))) (node (node (node (node (node (lf 5637) (lf 199997) (lf 5637) (lf 5637)) (node (lf 26147) (lf 7894102402167838) (lf 26147) (lf 26147)) (node (lf 8740697647) (lf 29978869816) (lf 8740697647) (lf 8740697647)) (node (lf 124651) (lf 15961736388620) (lf 124651) (lf 124651))) (node (node (lf 52761223) (lf 205173) (lf 52761223) (lf 52761223)) (node (lf 12804953031818) (lf 17070915889198) (lf 12804953031818) (lf 12804953031818)) (node (lf 60658375) (lf 15349185540144) (lf 60658375) (lf 60658375)) (node (lf 29153899) (lf 12116950016038) (lf 29153899) (lf 29153899))) (node (node (lf 6581132813) (lf 51216448) (lf 6581132813) (lf 6581132813)) (node (lf 90673) (lf 30115151936) (lf 90673) (lf 90673)) (node (lf 16385086166158) (lf 5005819820644360) (lf 16385086166158) (lf 16385086166158)) (node (lf 33484564181) (lf 16789594470436) (lf 33484564181) (lf 33484564181))) (node (node (lf 78361) (lf 8881874289082384) (lf 78361) (lf 78361)) (node (lf 8668024526163094) (lf 15343538936844) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23368217) (lf 5850382732893196) (lf 23368217) (lf 23368217)) (node (lf 205711) (lf 6697698719199280) (lf 205711) (lf 205711)))) (node (node (node (lf 75403) (lf 216393) (lf 75403) (lf 75403)) (node (lf 60119717) (lf 8881051534403614) (lf 60119717) (lf 60119717)) (node (lf 25819966622) (lf 28362962980) (lf 25819966622) (lf 25819966622)) (node (lf 26511909) (lf 8314800894396430) (lf 26511909) (lf 26511909))) (node (node (lf 44898955) (lf 17343518406672) (lf 44898955) (lf 44898955)) (node (lf 8200149541) (lf 7895067696074806) (lf 8200149541) (lf 8200149541)) (node (lf 29178038921) (lf 29977245746) (lf 29178038921) (lf 29178038921)) (node (lf 12815647313020972) (lf 23664293936) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 23794622093) (lf 15421668114516) (lf 23794622093) (lf 23794622093)) (node (lf 46488209) (lf 33875359816) (lf 46488209) (lf 46488209)) (node (lf 108115) (lf 16239307053064) (lf 108115) (lf 108115)) (node (lf 65400551) (lf 12666679619622) (lf 65400551) (lf 65400551))) (node (node (lf 15480331) (lf 14176633773080) (lf 15480331) (lf 15480331)) (node (lf 25952611993) (lf 15349981412364) (lf 25952611993) (lf 25952611993)) (node (lf 38427) (lf 6203738284902412) (lf 38427) (lf 38427)) (node (lf 220433) (lf 8598067143015472) (lf 220433) (lf 220433)))) (node (node (node (lf 37032581) (lf 213335) (lf 37032581) (lf 37032581)) (node (lf 48587431) (lf 8738529217639468) (lf 48587431) (lf 48587431)) (node (lf 25952608929) (lf 15349988228134) (lf 25952608929) (lf 25952608929)) (node (lf 29150759) (lf 6697144399978510) (lf 29150759) (lf 29150759))) (node (node (lf 53811851) (lf 17068644167710) (lf 53811851) (lf 53811851)) (node (lf 23801973389) (lf 8738943413551162) (lf 23801973389) (lf 23801973389)) (node (lf 105037) (lf 29980392508) (lf 105037) (lf 105037)) (node (lf 34019330733) (lf 32791128124) (lf 34019330733) (lf 34019330733))) (node (node (lf 76309) (lf 8877338803584016) (lf 76309) (lf 76309)) (node (lf 32664022707) (lf 33341632596) (lf 32664022707) (lf 32664022707)) (node (lf 16796599297172) (lf 8174474916549640) (lf 16796599297172) (lf 16796599297172)) (node (lf 17143959761080) (lf 8315629286219818) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 42018956) (lf 7894513913724952) (lf 42018956) (lf 42018956)) (node (lf 8471737907) (lf 15347297571854) (lf 8471737907) (lf 8471737907)) (node (lf 32815701) (lf 6696731814679564) (lf 32815701) (lf 32815701)) (node (lf 199973) (lf 13494536666172) (lf 199973) (lf 199973)))) (node (node (node (lf 43848327) (lf 202089) (lf 43848327) (lf 43848327)) (node (lf 12668049639560) (lf 17067426214958) (lf 12668049639560) (lf 12668049639560)) (node (lf 5840189336935760900) (lf 15349989276714) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65393383) (lf 8175850111400974) (lf 65393383) (lf 65393383))) (node (node (lf 4866635141830415366) (lf 13219146793018) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14911036967) (lf 33334816826) (lf 14911036967) (lf 14911036967)) (node (lf 27567687820) (lf 29981974596) (lf 27567687820) (lf 27567687820)) (node (lf 62511280) (lf 12116655366180) (lf 62511280) (lf 62511280))) (node (node (lf 109205) (lf 25002275856) (lf 109205) (lf 109205)) (node (lf 32795871380) (lf 15348101308424) (lf 32795871380) (lf 32795871380)) (node (lf 114375) (lf 16236078462984) (lf 114375) (lf 114375)) (node (lf 34023009005) (lf 16790399776810) (lf 34023009005) (lf 34023009005))) (node (node (lf 42286745) (lf 8881875362824216) (lf 42286745) (lf 42286745)) (node (lf 17205419664554) (lf 15347299144724) (lf 17205419664554) (lf 17205419664554)) (node (lf 54885) (lf 8597100238495756) (lf 54885) (lf 54885)) (node (lf 201009) (lf 16386939738172) (lf 201009) (lf 201009))))) (node (node (node (node (lf 34311) (lf 209815) (lf 34311) (lf 34311)) (node (lf 91811) (lf 7261196016713758) (lf 91811) (lf 91811)) (node (lf 8740691487) (lf 58540112) (lf 8740691487) (lf 8740691487)) (node (lf 124579) (lf 8601223407130636) (lf 124579) (lf 124579))) (node (node (lf 27017941637) (lf 214393) (lf 27017941637) (lf 27017941637)) (node (lf 16105366963338) (lf 17350626701358) (lf 16105366963338) (lf 16105366963338)) (node (lf 60657287) (lf 14526162438192) (lf 60657287) (lf 60657287)) (node (lf 62773995) (lf 12254925841450) (lf 62773995) (lf 62773995))) (node (node (lf 10884489743) (lf 17344202864712) (lf 10884489743) (lf 10884489743)) (node (lf 8737020433) (lf 7895344989902920) (lf 8737020433) (lf 8737020433)) (node (lf 13040393805) (lf 9639001331720) (lf 13040393805) (lf 13040393805)) (node (lf 34022484709) (lf 16239836569636) (lf 34022484709) (lf 34022484709))) (node (node (lf 9857679021583380) (lf 33860679696) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8739122713) (lf 15346491738124) (lf 8739122713) (lf 8739122713)) (node (lf 65385173) (lf 9776977157132) (lf 65385173) (lf 65385173)) (node (lf 201993) (lf 8597654826151984) (lf 201993) (lf 201993)))) (node (node (node (lf 6836920372497540) (lf 210255) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351220965000198) (lf 30106239006) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740698673) (lf 15972892200996) (lf 8740698673) (lf 8740698673)) (node (lf 61196965) (lf 8314938333350926) (lf 61196965) (lf 61196965))) (node (node (lf 53288587) (lf 42807320) (lf 53288587) (lf 53288587)) (node (lf 14645748269) (lf 27428165686) (lf 14645748269) (lf 14645748269)) (node (lf 15969948371080) (lf 16246163167282) (lf 15969948371080) (lf 15969948371080)) (node (lf 66444011) (lf 16791216646192) (lf 66444011) (lf 66444011))) (node (node (lf 21647137417) (lf 17347424090208) (lf 21647137417) (lf 21647137417)) (node (lf 50684561) (lf 28507678796) (lf 50684561) (lf 50684561)) (node (lf 124627) (lf 11288268785672) (lf 124627) (lf 124627)) (node (lf 127609) (lf 15965226039334) (lf 127609) (lf 127609))) (node (node (lf 95899) (lf 7893826718952472) (lf 95899) (lf 95899)) (node (lf 33468804761) (lf 29967294476) (lf 33468804761) (lf 33468804761)) (node (lf 114331) (lf 11288805656588) (lf 114331) (lf 114331)) (node (lf 206101) (lf 8601228238968880) (lf 206101) (lf 206101)))) (node (node (node (lf 39131781) (lf 207763) (lf 39131781) (lf 39131781)) (node (lf 61174439) (lf 27425544236) (lf 61174439) (lf 61174439)) (node (lf 25953919136) (lf 15971282112550) (lf 25953919136) (lf 25953919136)) (node (lf 61197991) (lf 8315625528123406) (lf 61197991) (lf 61197991))) (node (node (lf 53813901) (lf 13425307579436) (lf 53813901) (lf 53813901)) (node (lf 12117892221068) (lf 8880230658773050) (lf 12117892221068) (lf 12117892221068)) (node (lf 14649952781) (lf 31193878588) (lf 14649952781) (lf 14649952781)) (node (lf 25166254492718) (lf 11429460593700) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 9716662359303172) (lf 23123220496) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 64320179) (lf 33881651296) (lf 64320179) (lf 64320179)) (node (lf 45591) (lf 6697143594672136) (lf 45591) (lf 45591)) (node (lf 66451179) (lf 8315766725174314) (lf 66451179) (lf 66451179))) (node (node (lf 10069198377858070) (lf 7472851201331224) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16524801587) (lf 15349176627214) (lf 16524801587) (lf 16524801587)) (node (lf 48671) (lf 8315212942824460) (lf 48671) (lf 48671)) (node (lf 208165) (lf 16380765699132) (lf 208165) (lf 208165)))) (node (node (node (lf 52240007) (lf 200045) (lf 52240007) (lf 52240007)) (node (lf 15967660887176) (lf 15418957791278) (lf 15967660887176) (lf 15967660887176)) (node (lf 28641168005) (lf 29975158826) (lf 28641168005) (lf 28641168005)) (node (lf 65393383) (lf 21513664532) (lf 65393383) (lf 65393383))) (node (node (lf 27821153927) (lf 17342315427898) (lf 27821153927) (lf 27821153927)) (node (lf 8468059687) (lf 8880231464079424) (lf 8468059687) (lf 8468059687)) (node (lf 106063) (lf 16795923703876) (lf 106063) (lf 106063)) (node (lf 30729779) (lf 8315628480913444) (lf 30729779) (lf 30729779))) (node (node (lf 14430743) (lf 8879675265810448) (lf 14430743) (lf 14430743)) (node (lf 8470687271) (lf 28355622920) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 13074975194120) (lf 102039) (lf 102039)) (node (lf 34022746348) (lf 13491855460394) (lf 34022746348) (lf 34022746348))) (node (node (lf 25946308249) (lf 23126890526) (lf 25946308249) (lf 25946308249)) (node (lf 8809174868251802) (lf 15350788818964) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 58987) (lf 8175437526102028) (lf 58987) (lf 58987)) (node (lf 202035) (lf 15968447275070) (lf 202035) (lf 202035))))) (node (node (node (node (lf 71301) (lf 202053) (lf 71301) (lf 71301)) (node (lf 10280714512909316) (lf 7262020650440734) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8470158879) (lf 32002359406) (lf 8470158879) (lf 8470158879)) (node (lf 30724709) (lf 11703823127566) (lf 30724709) (lf 30724709))) (node (node (lf 52769417) (lf 213919) (lf 52769417) (lf 52769417)) (node (lf 6588487181) (lf 8879268049220662) (lf 6588487181) (lf 6588487181)) (node (lf 10890807817) (lf 15972895346736) (lf 10890807817) (lf 10890807817)) (node (lf 65920747) (lf 13491876431914) (lf 65920747) (lf 65920747))) (node (node (lf 10884489737) (lf 14595960645708) (lf 10884489737) (lf 10884489737)) (node (lf 10700453750265872) (lf 7895482428857416) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 13040393745) (lf 6202225919532040) (lf 13040393745) (lf 13040393745)) (node (lf 65399509) (lf 8601226628356132) (lf 65399509) (lf 65399509))) (node (node (lf 6484940155332744) (lf 7258858749180952) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 21449081646104) (lf 15347297047564) (lf 21449081646104) (lf 21449081646104)) (node (lf 59093657) (lf 6202638773266444) (lf 59093657) (lf 59093657)) (node (lf 199949) (lf 15966568216624) (lf 199949) (lf 199949)))) (node (node (node (lf 9703941) (lf 221519) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 12530044394540) (lf 60649127) (lf 60649127)) (node (lf 8740172337) (lf 16797525927972) (lf 8740172337) (lf 8740172337)) (node (lf 64342725) (lf 6696732083115022) (lf 64342725) (lf 64342725))) (node (node (lf 10346570253) (lf 13424767036446) (lf 10346570253) (lf 10346570253)) (node (lf 14641547789) (lf 30112530486) (lf 14641547789) (lf 14641547789)) (node (lf 104011) (lf 29978818616) (lf 104011) (lf 104011)) (node (lf 34019333805) (lf 13081438616632) (lf 34019333805) (lf 34019333805))) (node (node (lf 12116140825740) (lf 65095288) (lf 12116140825740) (lf 12116140825740)) (node (lf 10774259140674578) (lf 33876408396) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6128983214411523140) (lf 11425702497288) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271069753) (lf 8390120662685734) (lf 16271069753) (lf 16271069753))) (node (node (lf 49100427) (lf 7049676660438040) (lf 49100427) (lf 49100427)) (node (lf 94873) (lf 16247763818508) (lf 94873) (lf 94873)) (node (lf 128715) (lf 5992769489751052) (lf 128715) (lf 128715)) (node (lf 217369) (lf 8316592432643122) (lf 217369) (lf 217369)))) (node (node (node (lf 51718789) (lf 217441) (lf 51718789) (lf 51718789)) (node (lf 61170341) (lf 8741140557774892) (lf 61170341) (lf 61170341)) (node (lf 101059) (lf 16385209588774) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 13075775780878) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53828237) (lf 26222821422) (lf 53828237) (lf 53828237)) (node (lf 16241060825228) (lf 27429214266) (lf 16241060825228) (lf 16241060825228)) (node (lf 5984586550283113484) (lf 32804497468) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32139496654) (lf 11704338502692) (lf 32139496654) (lf 32139496654))) (node (node (lf 55913107) (lf 14175560031248) (lf 55913107) (lf 55913107)) (node (lf 48581269) (lf 15343537888264) (lf 48581269) (lf 48581269)) (node (lf 111315) (lf 12662653087752) (lf 111315) (lf 111315)) (node (lf 17351060346042) (lf 8316179042037802) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 21650812559) (lf 8880500973279256) (lf 21650812559) (lf 21650812559)) (node (lf 25684698795) (lf 15350787246094) (lf 25684698795) (lf 25684698795)) (node (lf 115297) (lf 6486037897437196) (lf 115297) (lf 115297)) (node (lf 204071) (lf 16244131530812) (lf 204071) (lf 204071)))) (node (node (node (lf 9290325648739332) (lf 209261) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14376786475) (lf 52465710) (lf 14376786475) (lf 14376786475)) (node (lf 8036082504795268) (lf 16247771682858) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33481411273) (lf 12114507882516) (lf 33481411273) (lf 33481411273))) (node (node (lf 10877042234502) (lf 15418975371328) (lf 10877042234502) (lf 10877042234502)) (node (lf 14914706987) (lf 8880506341988416) (lf 14914706987) (lf 14914706987)) (node (lf 6020121941324106766) (lf 16248993536104) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65922739) (lf 8316178236731428) (lf 65922739) (lf 65922739))) (node (node (lf 40185479) (lf 8739762410133520) (lf 40185479) (lf 40185479)) (node (lf 25683650215) (lf 29966245896) (lf 25683650215) (lf 25683650215)) (node (lf 25473621) (lf 8316999112361992) (lf 25473621) (lf 25473621)) (node (lf 32817729) (lf 8319477576945706) (lf 32817729) (lf 32817729))) (node (node (lf 50676369) (lf 17063668112414) (lf 50676369) (lf 50676369)) (node (lf 16794286637) (lf 16247765915668) (lf 16794286637) (lf 16794286637)) (node (lf 120549) (lf 13487825778700) (lf 120549) (lf 120549)) (node (lf 198969) (lf 8319481066606660) (lf 198969) (lf 198969))))) (node (node (node (node (lf 71303) (lf 206151) (lf 71303) (lf 71303)) (node (lf 45435525) (lf 8739901728136222) (lf 45435525) (lf 45435525)) (node (lf 25684700831) (lf 15347303339044) (lf 25684700831) (lf 25684700831)) (node (lf 28625477) (lf 5992632319232014) (lf 28625477) (lf 28625477))) (node (node (lf 11278859) (lf 13426105548816) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 8879680366084150) (lf 14641550885) (lf 14641550885)) (node (lf 5911824443228325896) (lf 16385212210224) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61707947) (lf 16378094476330) (lf 61707947) (lf 61707947))) (node (node (lf 9575653213215752) (lf 53560908) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 46488209) (lf 8881881805275208) (lf 46488209) (lf 46488209)) (node (lf 13040390673) (lf 10188757149704) (lf 13040390673) (lf 13040390673)) (node (lf 8883537143515348) (lf 12116923801638) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 7612490269928584) (lf 7470927055968280) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 94903) (lf 14524542382092) (lf 94903) (lf 94903)) (node (lf 8741146621743256) (lf 12116139466764) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 197903) (lf 6909217270168624) (lf 197903) (lf 197903)))) (node (node (node (lf 18094597) (lf 211285) (lf 18094597) (lf 18094597)) (node (lf 46485157) (lf 17340426116140) (lf 46485157) (lf 46485157)) (node (lf 11263474171670576) (lf 15348377609254) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 29151847) (lf 8596688190067726) (lf 29151847) (lf 29151847))) (node (node (lf 9434640309031940) (lf 14044987168798) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 31856089771) (lf 7050093540704314) (lf 31856089771) (lf 31856089771)) (node (lf 53843595) (lf 15971286831160) (lf 53843595) (lf 53843595)) (node (lf 66443981) (lf 41984060) (lf 66443981) (lf 66443981))) (node (node (lf 13380115) (lf 8876926486720528) (lf 13380115) (lf 13380115)) (node (lf 63794867) (lf 33876932686) (lf 63794867) (lf 63794867)) (node (lf 29181184661) (lf 11700580406280) (lf 29181184661) (lf 29181184661)) (node (lf 17144231350456) (lf 6697148158074922) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 42281613) (lf 7050088977301528) (lf 42281613) (lf 42281613)) (node (lf 65372857) (lf 29972569102) (lf 65372857) (lf 65372857)) (node (lf 25475669) (lf 6204150601765900) (lf 25475669) (lf 25475669)) (node (lf 217375) (lf 15967641958456) (lf 217375) (lf 217375)))) (node (node (node (lf 10228231) (lf 204131) (lf 10228231) (lf 10228231)) (node (lf 48587401) (lf 12806265531438) (lf 48587401) (lf 48587401)) (node (lf 11428729413) (lf 14524550246442) (lf 11428729413) (lf 11428729413)) (node (lf 24753131276360) (lf 16236883769358) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 10611335695) (lf 13218609922102) (lf 10611335695) (lf 10611335695)) (node (lf 6589011471) (lf 8741142436823098) (lf 6589011471) (lf 6589011471)) (node (lf 27567950477) (lf 16385215880254) (lf 27567950477) (lf 27567950477)) (node (lf 62247601) (lf 8315216164049956) (lf 62247601) (lf 62247601))) (node (node (lf 40184453) (lf 37772304) (lf 40184453) (lf 40184453)) (node (lf 24742807700) (lf 14522125405192) (lf 24742807700) (lf 24742807700)) (node (lf 111255) (lf 13074970474504) (lf 111255) (lf 111255)) (node (lf 32827965) (lf 22838016042) (lf 32827965) (lf 32827965))) (node (node (lf 7821947101064334) (lf 8740313239693336) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33738815147) (lf 16247764342798) (lf 33738815147) (lf 33738815147)) (node (lf 30257295520) (lf 12113439383564) (lf 30257295520) (lf 30257295520)) (node (lf 199979) (lf 31972696124) (lf 199979) (lf 199979)))) (node (node (node (lf 9293625259201028) (lf 209263) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 5372024291182269986) (lf 53516334) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 20746823) (lf 16797527500842) (lf 20746823) (lf 20746823)) (node (lf 127721) (lf 12116681580580) (lf 127721) (lf 127721))) (node (node (lf 14177456430726) (lf 17343120734272) (lf 14177456430726) (lf 14177456430726)) (node (lf 14910508559) (lf 7895893671979072) (lf 14910508559) (lf 14910508559)) (node (lf 32132404879) (lf 16386966215788) (lf 32132404879) (lf 32132404879)) (node (lf 13097123769017444) (lf 22032709668) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 41758343) (lf 8880637338491920) (lf 41758343) (lf 41758343)) (node (lf 33201942183) (lf 16247762769928) (lf 33201942183) (lf 33201942183)) (node (lf 25473609) (lf 16785836384264) (lf 25473609) (lf 25473609)) (node (lf 199939) (lf 6486180168229936) (lf 199939) (lf 199939))) (node (node (lf 7894515137982608) (lf 7049402587835422) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 21732013667372) (lf 28364587050) (lf 21732013667372) (lf 21732013667372)) (node (lf 120551) (lf 16374054811660) (lf 120551) (lf 120551)) (lf 207161))))) (node (node (node (node (node (lf 9733) (lf 203069) (lf 9733) (lf 9733)) (node (lf 84643) (lf 25005945886) (lf 84643) (lf 84643)) (node (lf 8740697631) (lf 55394364) (lf 8740697631) (lf 8740697631)) (node (lf 120515) (lf 16236615344140) (lf 120515) (lf 120515))) (node (node (lf 20573393541) (lf 207221) (lf 20573393541) (lf 20573393541)) (node (lf 16105367230114) (lf 17072526508078) (lf 16105367230114) (lf 16105367230114)) (node (lf 52792967) (lf 28366108720) (lf 52792967) (lf 52792967)) (node (lf 28628555) (lf 22322116646) (lf 28628555) (lf 28628555))) (node (node (lf 10876100109) (lf 14045667956808) (lf 10876100109) (lf 10876100109)) (node (lf 8737021485) (lf 8883529998987328) (lf 8737021485) (lf 8737021485)) (node (lf 16385086164110) (lf 5990982246471688) (lf 16385086164110) (lf 16385086164110)) (node (lf 65399539) (lf 8316590553594916) (lf 65399539) (lf 65399539))) (node (node (lf 7656974857) (lf 30102568976) (lf 7656974857) (lf 7656974857)) (node (lf 8668436978551958) (lf 15344344246284) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31765017) (lf 5991120222297100) (lf 31765017) (lf 31765017)) (node (lf 207763) (lf 6908804953305136) (lf 207763) (lf 207763)))) (node (node (node (lf 83595) (lf 211277) (lf 83595) (lf 83595)) (node (lf 85543) (lf 28495620126) (lf 85543) (lf 85543)) (node (lf 25684438174) (lf 29973575716) (lf 25684438174) (lf 25684438174)) (node (lf 62247653) (lf 5992769758186510) (lf 62247653) (lf 62247653))) (node (node (lf 53287563) (lf 42803216) (lf 53287563) (lf 53287563)) (node (lf 6588484109) (lf 8880230121902134) (lf 6588484109) (lf 6588484109)) (node (lf 31325522569) (lf 14526162962482) (lf 31325522569) (lf 31325522569)) (node (lf 12814616116631596) (lf 13492681738288) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 21647138441) (lf 55658068) (lf 21647138441) (lf 21647138441)) (node (lf 50684561) (lf 7895482965728332) (lf 50684561) (lf 50684561)) (node (lf 43603) (lf 5992631513925640) (lf 43603) (lf 43603)) (node (lf 65400503) (lf 13078997006374) (lf 65400503) (lf 65400503))) (node (node (lf 81563) (lf 17337741761560) (lf 81563) (lf 81563)) (node (lf 33470902967) (lf 14526153000972) (lf 33470902967) (lf 33470902967)) (node (lf 6237280849675981850) (lf 6485213263710220) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198933) (lf 8319478382252080) (lf 198933) (lf 198933)))) (node (node (node (lf 39129733) (lf 214359) (lf 39129733) (lf 39129733)) (node (lf 46485129) (lf 25009615916) (lf 46485129) (lf 46485129)) (node (lf 13288408703136) (lf 14526159816742) (lf 13288408703136) (lf 13288408703136)) (node (lf 62771943) (lf 6908250634084366) (lf 62771943) (lf 62771943))) (node (node (lf 38083205) (lf 17339227109406) (lf 38083205) (lf 38083205)) (node (lf 31856089765) (lf 8879680902955066) (lf 31856089765) (lf 31856089765)) (node (lf 14651005509) (lf 28371355708) (lf 14651005509) (lf 14651005509)) (node (lf 34019318445) (lf 13494560786494) (lf 34019318445) (lf 34019318445))) (node (node (lf 11415071251) (lf 21244165136) (lf 11415071251) (lf 11415071251)) (node (lf 8527424342803602) (lf 33878505556) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16796195850388) (lf 8315212405953544) (lf 16796195850388) (lf 16796195850388)) (node (lf 128635) (lf 8385998030921770) (lf 128635) (lf 128635))) (node (node (lf 81439) (lf 8738938850148376) (lf 81439) (lf 81439)) (node (lf 8471737899) (lf 14523469160462) (lf 8471737899) (lf 8471737899)) (node (lf 32815693) (lf 6907838048785420) (lf 32815693) (lf 32815693)) (node (lf 202021) (lf 25522371644) (lf 202021) (lf 202021)))) (node (node (node (lf 52236935) (lf 204137) (lf 52236935) (lf 52236935)) (node (lf 15967660887204) (lf 48788526) (lf 15967660887204) (lf 15967660887204)) (node (lf 28642218693) (lf 14526160865322) (lf 28642218693) (lf 28642218693)) (node (lf 61198025) (lf 13488097363982) (lf 61198025) (lf 61198025))) (node (node (lf 4866635143709463558) (lf 13770116599866) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468585999) (lf 33871689786) (lf 8468585999) (lf 8468585999)) (node (lf 31729226892) (lf 15971289976900) (lf 31729226892) (lf 31729226892)) (node (lf 62509232) (lf 6697147352768548) (lf 62509232) (lf 62509232))) (node (node (lf 55913093) (lf 7261194137665552) (lf 55913093) (lf 55913093)) (node (lf 32797444244) (lf 14523736024072) (lf 32797444244) (lf 32797444244)) (node (lf 126687) (lf 16373517940744) (lf 126687) (lf 126687)) (node (lf 34022746348) (lf 13079538596906) (lf 34022746348) (lf 34022746348))) (node (node (lf 42286737) (lf 30104666136) (lf 42286737) (lf 42286737)) (node (lf 17205419664538) (lf 15348104454164) (lf 17205419664538) (lf 17205419664538)) (node (lf 58981) (lf 12250873095180) (lf 58981) (lf 58981)) (node (lf 203057) (lf 16799258171452) (lf 203057) (lf 203057))))) (node (node (node (node (lf 9739) (lf 219457) (lf 9739) (lf 9739)) (node (lf 84517) (lf 7472302250819614) (lf 84517) (lf 84517)) (node (lf 8471211567) (lf 31197053032) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 5991532807596046) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40182409) (lf 215971) (lf 40182409) (lf 40182409)) (node (lf 88621) (lf 65073198) (lf 88621) (lf 88621)) (node (lf 8106588688450694) (lf 15350796159024) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65919723) (lf 12667242704938) (lf 65919723) (lf 65919723))) (node (node (lf 6581131785) (lf 52512328) (lf 6581131785) (lf 6581131785)) (node (lf 10700453750265872) (lf 8739769926326344) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 10892384785) (lf 11014210853896) (lf 10892384785) (lf 10892384785)) (node (lf 34022484693) (lf 8319476771639332) (lf 34022484693) (lf 34022484693))) (node (node (lf 9857679021583368) (lf 10878090492952) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16257413687) (lf 14522126453772) (lf 16257413687) (lf 16257413687)) (node (lf 56994457) (lf 8313288797461516) (lf 56994457) (lf 56994457)) (node (lf 206089) (lf 13080339183664) (lf 206089) (lf 206089)))) (node (node (node (lf 68101) (lf 213327) (lf 68101) (lf 68101)) (node (lf 10351222038742022) (lf 8883525435584542) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17071677) (lf 16246159497252) (lf 17071677) (lf 17071677)) (node (lf 64346853) (lf 6204150870201358) (lf 64346853) (lf 64346853))) (node (node (lf 44906123) (lf 51195928) (lf 44906123) (lf 44906123)) (node (lf 14642600461) (lf 27696602166) (lf 14642600461) (lf 14642600461)) (node (lf 8177644761352328) (lf 16385212734514) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248653) (lf 23932729394) (lf 62248653) (lf 62248653))) (node (node (lf 23794621065) (lf 58803808) (lf 23794621065) (lf 23794621065)) (node (lf 91699) (lf 30118297676) (lf 91699) (lf 91699)) (node (lf 108179) (lf 8314800089090056) (lf 108179) (lf 108179)) (node (lf 31780457) (lf 16240104994854) (lf 31780457) (lf 31780457))) (node (node (lf 41760403) (lf 8878989144779800) (lf 41760403) (lf 41760403)) (node (lf 99001) (lf 15971275296780) (lf 99001) (lf 99001)) (node (lf 108235) (lf 8174063136557068) (lf 108235) (lf 108235)) (node (lf 211225) (lf 12668290232370) (lf 211225) (lf 211225)))) (node (node (node (lf 43326085) (lf 211297) (lf 43326085) (lf 43326085)) (node (lf 61165193) (lf 27693980716) (lf 61165193) (lf 61165193)) (node (lf 25952346272) (lf 15972892725286) (lf 25952346272) (lf 25952346272)) (node (lf 64872167) (lf 8597100506931214) (lf 64872167) (lf 64872167))) (node (node (lf 27560059533) (lf 13426112888876) (lf 27560059533) (lf 27560059533)) (node (lf 16241464267940) (lf 26892341306) (lf 16241464267940) (lf 16241464267940)) (node (lf 5984586550283113540) (lf 31730751548) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12885122300288046) (lf 6204153822991396) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 18977855382532) (lf 13213483686928) (lf 18977855382532) (lf 18977855382532)) (node (lf 47008405) (lf 33887942776) (lf 47008405) (lf 47008405)) (node (lf 42567) (lf 12112902512648) (lf 42567) (lf 42567)) (node (lf 66451131) (lf 12667216490538) (lf 66451131) (lf 66451131))) (node (node (lf 10069198377858062) (lf 8739488605966360) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471209515) (lf 28357195790) (lf 8471209515) (lf 8471209515)) (node (lf 115423) (lf 8385581687526412) (lf 115423) (lf 115423)) (node (lf 197927) (lf 16793084132412) (lf 197927) (lf 197927)))) (node (node (node (lf 6977933276680327) (lf 203117) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15967660886152) (lf 17068231524398) (lf 15967660886152) (lf 15967660886152)) (node (lf 30791801541) (lf 15971283161130) (lf 30791801541) (lf 30791801541)) (node (lf 61198025) (lf 16239310198804) (lf 61198025) (lf 61198025))) (node (node (lf 27824824975) (lf 48842298) (lf 27824824975) (lf 27824824975)) (node (lf 6319525391) (lf 26893914176) (lf 6319525391) (lf 6319525391)) (node (lf 10892383759) (lf 16797534316612) (lf 10892383759) (lf 10892383759)) (node (lf 65923827) (lf 8597103459721252) (lf 65923827) (lf 65923827))) (node (node (lf 14433815) (lf 25807585296) (lf 14433815) (lf 14433815)) (node (lf 8470160935) (lf 29966235656) (lf 8470160935) (lf 8470160935)) (node (lf 126615) (lf 8175849306094600) (lf 126615) (lf 126615)) (node (lf 66447596) (lf 8176266186360874) (lf 66447596) (lf 66447596))) (node (node (lf 42283665) (lf 13215362735134) (lf 42283665) (lf 42283665)) (node (lf 8740173357) (lf 29969391636) (lf 8740173357) (lf 8740173357)) (node (lf 58947) (lf 8316175015505932) (lf 58947) (lf 58947)) (node (lf 205107) (lf 16380765708350) (lf 205107) (lf 205107))))) (node (node (node (node (lf 75397) (lf 204101) (lf 75397) (lf 75397)) (node (lf 20079518696452) (lf 8739764289181726) (lf 20079518696452) (lf 20079518696452)) (node (lf 25954186935) (lf 15346766466084) (lf 25954186935) (lf 25954186935)) (node (lf 27576901) (lf 12116139991054) (lf 27576901) (lf 27576901))) (node (node (lf 7047339141565572) (lf 211867) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600491) (lf 25012237366) (lf 14642600491) (lf 14642600491)) (node (lf 14112033289) (lf 16246162642992) (lf 14112033289) (lf 14112033289)) (node (lf 62772939) (lf 22858997802) (lf 62772939) (lf 62772939))) (node (node (lf 9573450028423176) (lf 15420594372684) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 20899323730960) (lf 27701320776) (lf 20899323730960) (lf 20899323730960)) (node (lf 13040392777) (lf 6483700898339848) (lf 13040392777) (lf 13040392777)) (node (lf 34021427925) (lf 6204154091426854) (lf 34021427925) (lf 34021427925))) (node (node (lf 7610840062175368) (lf 7469964983286808) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 21456599675446) (lf 14523468636172) (lf 21456599675446) (lf 21456599675446)) (node (lf 65385161) (lf 10189288777740) (lf 65385161) (lf 65385161)) (node (lf 203021) (lf 16241447172144) (lf 203021) (lf 203021)))) (node (node (node (lf 18092549) (lf 201041) (lf 18092549) (lf 18092549)) (node (lf 60640903) (lf 12804923350060) (lf 60640903) (lf 60640903)) (node (lf 17070649) (lf 14522670142502) (lf 17070649) (lf 17070649)) (node (lf 64342693) (lf 6907838317220878) (lf 64342693) (lf 64342693))) (node (node (lf 9432437527680004) (lf 13425303909406) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14645746189) (lf 8883528656810038) (lf 14645746189) (lf 14645746189)) (node (lf 20748875) (lf 15349992946744) (lf 20748875) (lf 20748875)) (node (lf 66444005) (lf 16242534570040) (lf 66444005) (lf 66444005))) (node (node (lf 12116140825736) (lf 65111672) (lf 12116140825736) (lf 12116140825736)) (node (lf 10774259677545490) (lf 28508203086) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 6128138514200037396) (lf 6696456399899656) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31773241) (lf 6274935689863210) (lf 31773241) (lf 31773241))) (node (node (lf 42284693) (lf 7894101596861464) (lf 42284693) (lf 42284693)) (node (lf 127673) (lf 16385202773004) (lf 127673) (lf 127673)) (node (lf 104091) (lf 6203875723856908) (lf 104091) (lf 104091)) (node (lf 210207) (lf 16241715617842) (lf 210207) (lf 210207)))) (node (node (node (lf 51726981) (lf 220075) (lf 51726981) (lf 51726981)) (node (lf 48581257) (lf 30109909036) (lf 48581257) (lf 48581257)) (node (lf 102083) (lf 14523476500522) (lf 102083) (lf 102083)) (node (lf 119401) (lf 13488094214158) (lf 119401) (lf 119401))) (node (node (lf 7189451020506244) (lf 30115938350) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16241464264844) (lf 27697650746) (lf 16241464264844) (lf 16241464264844)) (node (lf 5984586549879670796) (lf 32807643196) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62773993) (lf 6696735035905060) (lf 62773993) (lf 62773993))) (node (node (lf 40184453) (lf 15412515331088) (lf 40184453) (lf 40184453)) (node (lf 64320165) (lf 15344343197704) (lf 64320165) (lf 64320165)) (node (lf 114393) (lf 6697693350490120) (lf 114393) (lf 114393)) (node (lf 129661) (lf 8597654020845610) (lf 129661) (lf 129661))) (node (node (lf 25677872791) (lf 27420301336) (lf 25677872791) (lf 25677872791)) (node (lf 25684698779) (lf 29967818766) (lf 25684698779) (lf 25684698779)) (node (lf 25475665) (lf 12113434140684) (lf 25475665) (lf 25475665)) (node (lf 207143) (lf 16381571008572) (lf 207143) (lf 207143)))) (node (node (node (lf 9293624183622660) (lf 197999) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 14376787499) (lf 14183613110318) (lf 14376787499) (lf 14376787499)) (node (lf 8036632260609156) (lf 16383600024618) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65393381) (lf 13076581087252) (lf 65393381) (lf 65393381))) (node (node (lf 7258857692533894) (lf 15419385626688) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14910510607) (lf 27430787136) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732878) (lf 16386432490600) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8813030826419378) (lf 8597653215539236) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 48050839) (lf 8880499899537424) (lf 48050839) (lf 48050839)) (node (lf 25683650199) (lf 15971274248200) (lf 25683650199) (lf 25683650199)) (node (lf 23374409) (lf 15961199517704) (lf 23374409) (lf 23374409)) (node (lf 31769153) (lf 8600952555753514) (lf 31769153) (lf 31769153))) (node (node (lf 59064977) (lf 17338547067934) (lf 59064977) (lf 59064977)) (node (lf 21723960603692) (lf 28363014180) (lf 21723960603692) (lf 21723960603692)) (node (lf 124645) (lf 18811484172) (lf 124645) (lf 124645)) (node (lf 201017) (lf 16248963387472) (lf 201017) (lf 201017))))) (node (node (node (node (lf 75399) (lf 211273) (lf 75399) (lf 75399)) (node (lf 84613) (lf 8880639217540126) (lf 84613) (lf 84613)) (node (lf 25819968694) (lf 14523474927652) (lf 25819968694) (lf 25819968694)) (node (lf 28625445) (lf 6203738553337870) (lf 28625445) (lf 28625445))) (node (node (lf 11279883) (lf 14044983498768) (lf 11279883) (lf 11279883)) (node (lf 8199099917) (lf 25817546806) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877872648) (lf 16795918460976) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 121453) (lf 16790411339818) (lf 121453) (lf 121453))) (node (node (lf 9575653213214728) (lf 53577292) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 90797) (lf 30117249096) (lf 90797) (lf 90797)) (node (lf 11828556983736392) (lf 11703821554696) (lf 11828556983736392) (lf 11828556983736392)) (node (lf 126583) (lf 6697147621204006) (lf 126583) (lf 126583))) (node (node (lf 7612490269927560) (lf 7893139524179992) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 48590489) (lf 28356671500) (lf 48590489) (lf 48590489)) (node (lf 47691) (lf 21511567372) (lf 47691) (lf 47691)) (node (lf 206095) (lf 13080343903280) (lf 206095) (lf 206095)))) (node (node (node (lf 9710085) (lf 212309) (lf 9710085) (lf 9710085)) (node (lf 48582309) (lf 45112364) (lf 48582309) (lf 48582309)) (node (lf 25954185905) (lf 15349182918694) (lf 25954185905) (lf 25954185905)) (node (lf 31248999) (lf 6274931931766798) (lf 31248999) (lf 31248999))) (node (node (lf 9434640309819908) (lf 14594742986782) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 23264578189) (lf 7190831030108218) (lf 23264578189) (lf 23264578189)) (node (lf 61710027) (lf 16246164740152) (lf 61710027) (lf 61710027)) (node (lf 66443949) (lf 31180509244) (lf 66443949) (lf 66443949))) (node (node (lf 39660179) (lf 20438855696) (lf 39660179) (lf 39660179)) (node (lf 49112723) (lf 8741145926484052) (lf 49112723) (lf 49112723)) (node (lf 32939281045) (lf 6696731277808648) (lf 32939281045) (lf 32939281045)) (node (lf 17144231342264) (lf 6908254392180778) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 42022036) (lf 7190826466705432) (lf 42022036) (lf 42022036)) (node (lf 33470902937) (lf 15346492262414) (lf 33470902937) (lf 33470902937)) (node (lf 25475661) (lf 6274519346467852) (lf 25475661) (lf 25475661)) (node (lf 218399) (lf 16242520913976) (lf 218399) (lf 218399)))) (node (node (node (lf 10231303) (lf 209251) (lf 10231303) (lf 10231303)) (node (lf 61174449) (lf 13218583964718) (lf 61174449) (lf 61174449)) (node (lf 13578312261) (lf 28364535850) (lf 13578312261) (lf 13578312261)) (node (lf 12674634408839240) (lf 16374323247118) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10615529999) (lf 13770115551286) (lf 10615529999) (lf 10615529999)) (node (lf 14911036971) (lf 8881879926227002) (lf 14911036971) (lf 14911036971)) (node (lf 31863445133) (lf 16793084143166) (lf 31863445133) (lf 31863445133)) (node (lf 62511336) (lf 8385584908751908) (lf 62511336) (lf 62511336))) (node (node (lf 55915157) (lf 8878988071037968) (lf 55915157) (lf 55915157)) (node (lf 32797451428) (lf 15346759126024) (lf 32797451428) (lf 32797451428)) (node (lf 108231) (lf 13487288907784) (lf 108231) (lf 108231)) (node (lf 32823869) (lf 15965762910250) (lf 32823869) (lf 32823869))) (node (node (lf 7824008820896918) (lf 8881050729097240) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25145726619) (lf 16385203297294) (lf 25145726619) (lf 25145726619)) (node (lf 30257295520) (lf 8174887770284044) (lf 30257295520) (lf 30257295520)) (node (lf 203051) (lf 16248963387452) (lf 203051) (lf 203051)))) (node (node (node (lf 20573393543) (lf 218023) (lf 20573393543) (lf 20573393543)) (node (lf 5372023466279846922) (lf 17070110579758) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20745735) (lf 14523746509872) (lf 20745735) (lf 20745735)) (node (lf 119497) (lf 22053681188) (lf 119497) (lf 119497))) (node (node (lf 14177456166022) (lf 50364451) (lf 14177456166022) (lf 14177456166022)) (node (lf 14914706959) (lf 8881056097806400) (lf 14914706959) (lf 14914706959)) (node (lf 32132402831) (lf 16799283079276) (lf 32132402831) (lf 32132402831)) (node (lf 13097123365570644) (lf 15964957603876) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 48053911) (lf 27686640656) (lf 48053911) (lf 48053911)) (node (lf 6697699689188502) (lf 16385201724424) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 31769177) (lf 8319473013542920) (lf 31769177) (lf 31769177)) (node (lf 201607) (lf 12255704933424) (lf 201607) (lf 201607))) (node (node (lf 18979) (lf 7893827524258846) (lf 18979) (lf 18979)) (node (lf 21732014455340) (lf 29975199786) (lf 21732014455340) (lf 21732014455340)) (node (lf 124647) (lf 16786373244940) (lf 124647) (lf 124647)) (lf 208185))))) (node (node (node (node (node (lf 5639) (lf 205117) (lf 5639) (lf 5639)) (node (lf 85667) (lf 7050089782607902) (lf 85667) (lf 85667)) (node (lf 8740695599) (lf 58540092) (lf 8740695599) (lf 8740695599)) (node (lf 120483) (lf 8319473550413836) (lf 120483) (lf 120483))) (node (node (lf 38081157) (lf 209269) (lf 38081157) (lf 38081157)) (node (lf 16103487915146) (lf 17347405463598) (lf 16103487915146) (lf 16103487915146)) (node (lf 60661447) (lf 29976721456) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 16377557605414) (lf 28628523) (lf 28628523))) (node (node (lf 6581132809) (lf 14183106911304) (lf 6581132809) (lf 6581132809)) (node (lf 6589012497) (lf 33336389696) (lf 6589012497) (lf 6589012497)) (node (lf 8389164117101710) (lf 6202088480577544) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66448115) (lf 13491050154020) (lf 66448115) (lf 66448115))) (node (node (lf 9855475836790792) (lf 8883523556536336) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8668436843023510) (lf 29972568076) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093717) (lf 6202226456402956) (lf 59093717) (lf 59093717)) (node (lf 209815) (lf 8175442357940272) (lf 209815) (lf 209815)))) (node (node (node (lf 99979) (lf 212301) (lf 99979) (lf 99979)) (node (lf 10347922430116870) (lf 8741138678726686) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 98881) (lf 15349987703844) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 6203875992292366) (lf 64344805) (lf 64344805))) (node (node (lf 40705675) (lf 51191824) (lf 40705675) (lf 40705675)) (node (lf 14642600485) (lf 26891292726) (lf 14642600485) (lf 14642600485)) (node (lf 15971962424516) (lf 15350796683314) (lf 15971962424516) (lf 15971962424516)) (node (lf 6561611424266754092) (lf 16241460828208) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 23794622089) (lf 55674452) (lf 23794622089) (lf 23794622089)) (node (lf 98993) (lf 8739907902151756) (lf 98993) (lf 98993)) (node (lf 109267) (lf 6203737748031496) (lf 109267) (lf 109267)) (node (lf 64874167) (lf 13491315439654) (lf 64874167) (lf 64874167))) (node (node (lf 79507) (lf 39869464) (lf 79507) (lf 79507)) (node (lf 48590489) (lf 15350786721804) (lf 48590489) (lf 48590489)) (node (lf 114379) (lf 11288800413708) (lf 114379) (lf 114379)) (node (lf 199957) (lf 8600953361059888) (lf 199957) (lf 199957)))) (node (node (node (lf 43324037) (lf 210267) (lf 43324037) (lf 43324037)) (node (lf 61170343) (lf 25814925356) (lf 61170343) (lf 61170343)) (node (lf 25953923248) (lf 15350793537574) (lf 25953923248) (lf 25953923248)) (node (lf 64869095) (lf 12113707819022) (lf 64869095) (lf 64869095))) (node (node (lf 23257750149) (lf 17343522076702) (lf 23257750149) (lf 23257750149)) (node (lf 31856089741) (lf 25818595386) (lf 31856089741) (lf 31856089741)) (node (lf 10891856397) (lf 29981968444) (lf 10891856397) (lf 10891856397)) (node (lf 8882779749193900) (lf 16243339876414) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 11415071237) (lf 11839089432592) (lf 11415071237) (lf 11415071237)) (node (lf 48588453) (lf 8883534293954656) (lf 48588453) (lf 48588453)) (node (lf 45651) (lf 8385581150655496) (lf 45651) (lf 45651)) (node (lf 32831035) (lf 8597104265027626) (lf 32831035) (lf 32831035))) (node (node (lf 8463857175) (lf 8879676339552280) (lf 8463857175) (lf 8463857175)) (node (lf 8202774059) (lf 15348102881294) (lf 8202774059) (lf 8202774059)) (node (lf 49759) (lf 11701122520076) (lf 49759) (lf 49759)) (node (lf 204069) (lf 15968447265852) (lf 204069) (lf 204069)))) (node (node (node (lf 39657095) (lf 207209) (lf 39657095) (lf 39657095)) (node (lf 15966584522888) (lf 13769684058158) (lf 15966584522888) (lf 15966584522888)) (node (lf 30789702341) (lf 15350794586154) (lf 30789702341) (lf 30789702341)) (node (lf 119527) (lf 8390117441460238) (lf 119527) (lf 119527))) (node (node (lf 27821153931) (lf 14044994508858) (lf 27821153931) (lf 27821153931)) (node (lf 14914708015) (lf 7895069038252096) (lf 14914708015) (lf 14914708015)) (node (lf 16245364197516) (lf 16246167885892) (lf 16245364197516) (lf 16245364197516)) (node (lf 61984944) (lf 12116660609060) (lf 61984944) (lf 61984944))) (node (node (lf 8139287) (lf 7894512839983120) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 14524541333512) (lf 93751) (lf 93751)) (node (lf 114327) (lf 16785836374024) (lf 114327) (lf 114327)) (node (lf 66450676) (lf 8175853869497386) (lf 66450676) (lf 66450676))) (node (node (lf 50676383) (lf 33325903896) (lf 50676383) (lf 50676383)) (node (lf 17205419660442) (lf 28358768660) (lf 17205419660442) (lf 17205419660442)) (node (lf 54887) (lf 12250878338060) (lf 54887) (lf 54887)) (node (lf 197939) (lf 13494539814974) (lf 197939) (lf 197939))))) (node (node (node (node (lf 4650039322884967428) (lf 222127) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20072002503684) (lf 25811255326) (lf 20072002503684) (lf 20072002503684)) (node (lf 8471211551) (lf 31730778220) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 6202639041701902) (lf 117349) (lf 117349))) (node (node (lf 27017945737) (lf 199555) (lf 27017945737) (lf 27017945737)) (node (lf 6588487205) (lf 66123822) (lf 6588487205) (lf 6588487205)) (node (lf 102985) (lf 29976731696) (lf 102985) (lf 102985)) (node (lf 62248651) (lf 22858987562) (lf 62248651) (lf 62248651))) (node (node (lf 10876099081) (lf 52528712) (lf 10876099081) (lf 10876099081)) (node (lf 20899323730988) (lf 8880507415730248) (lf 20899323730988) (lf 20899323730988)) (node (lf 13040393801) (lf 5780013451320328) (lf 13040393801) (lf 13040393801)) (node (lf 66450165) (lf 8600951750447140) (lf 66450165) (lf 66450165))) (node (node (lf 9857679021582344) (lf 6555171302161432) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16255315481) (lf 15346760174604) (lf 16255315481) (lf 16255315481)) (node (lf 59093705) (lf 8383657542163468) (lf 59093705) (lf 59093705)) (node (lf 208137) (lf 13492657616944) (lf 208137) (lf 208137)))) (node (node (node (lf 3412485) (lf 215375) (lf 3412485) (lf 3412485)) (node (lf 5299825684776764422) (lf 33327476766) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740696625) (lf 16247770109988) (lf 8740696625) (lf 8740696625)) (node (lf 62245573) (lf 6485625849009166) (lf 62245573) (lf 62245573))) (node (node (lf 53302923) (lf 26213899294) (lf 53302923) (lf 53302923)) (node (lf 8199096845) (lf 8741141899952182) (lf 8199096845) (lf 8199096845)) (node (lf 15971962424456) (lf 16795918985266) (lf 15971962424456) (lf 15971962424456)) (node (lf 62248621) (lf 13080633310258) (lf 62248621) (lf 62248621))) (node (node (lf 23798817421) (lf 58820192) (lf 23798817421) (lf 23798817421)) (node (lf 10770410849977362) (lf 8883531609600076) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109141) (lf 5992768952880136) (lf 109141) (lf 109141)) (node (lf 31779433) (lf 16377544472614) (lf 31779433) (lf 31779433))) (node (node (lf 49102491) (lf 24467500056) (lf 49102491) (lf 49102491)) (node (lf 50688665) (lf 15972885909516) (lf 50688665) (lf 50688665)) (node (lf 128723) (lf 8314800625960972) (lf 128723) (lf 128723)) (node (lf 213273) (lf 23911757874) (lf 213273) (lf 213273)))) (node (node (node (lf 51714693) (lf 213345) (lf 51714693) (lf 51714693)) (node (lf 48587429) (lf 7895890987624492) (lf 48587429) (lf 48587429)) (node (lf 35395) (lf 16246160021542) (lf 35395) (lf 35395)) (node (lf 62770887) (lf 12663458394126) (lf 62770887) (lf 62770887))) (node (node (lf 45423237) (lf 45172268) (lf 45423237) (lf 45423237)) (node (lf 8315629705185420) (lf 7262024408537146) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5984022775292528652) (lf 31733897276) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772943) (lf 6274522567693348) (lf 62772943) (lf 62772943))) (node (node (lf 40184467) (lf 13763241597968) (lf 40184467) (lf 40184467)) (node (lf 64317093) (lf 28364553770) (lf 64317093) (lf 64317093)) (node (lf 36375) (lf 8385993467518984) (lf 36375) (lf 36375)) (node (lf 65922747) (lf 6697697913892906) (lf 65922747) (lf 65922747))) (node (node (lf 10069198377856014) (lf 26883428376) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5660817894048289818) (lf 29967808526) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114383) (lf 8596687921632268) (lf 114383) (lf 114383)) (node (lf 200999) (lf 26327681084) (lf 200999) (lf 200999)))) (node (node (node (lf 70153) (lf 204141) (lf 70153) (lf 70153)) (node (lf 87595) (lf 17343110479918) (lf 87595) (lf 87595)) (node (lf 8036632798268098) (lf 15972893773866) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65393381) (lf 6204151675507732) (lf 65393381) (lf 65393381))) (node (node (lf 27824823947) (lf 51213370) (lf 27824823947) (lf 27824823947)) (node (lf 14910510631) (lf 7262025213843520) (lf 14910510631) (lf 14910510631)) (node (lf 14919441935) (lf 31730751568) (lf 14919441935) (lf 14919441935)) (node (lf 64349875) (lf 12666411184164) (lf 64349875) (lf 64349875))) (node (node (lf 40185491) (lf 8880225021628432) (lf 40185491) (lf 40185491)) (node (lf 5588619561984085014) (lf 15349980363784) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8670640303869078) (lf 8386955540200456) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32830049) (lf 15965762920490) (lf 32830049) (lf 32830049))) (node (node (lf 50676377) (lf 14039999601694) (lf 50676377) (lf 50676377)) (node (lf 16794286651) (lf 15972888006676) (lf 16794286651) (lf 16794286651)) (node (lf 6381115388755739682) (lf 8597649994313740) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208179) (lf 8319480261300286) (lf 208179) (lf 208179))))) (node (node (node (node (lf 83589) (lf 206149) (lf 83589) (lf 83589)) (node (lf 10280714512909316) (lf 8880501778585630) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954186911) (lf 14522669618212) (lf 25954186911) (lf 25954186911)) (node (lf 27576869) (lf 21512101902) (lf 27576869) (lf 27576869))) (node (node (lf 71179) (lf 201089) (lf 71179) (lf 71179)) (node (lf 8199099941) (lf 7894517940256822) (lf 8199099941) (lf 8199099941)) (node (lf 14114132489) (lf 16247773255728) (lf 14114132489) (lf 14114132489)) (node (lf 62772907) (lf 15965777612842) (lf 62772907) (lf 62772907))) (node (node (lf 9575649051678728) (lf 17069861826636) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 20899323729936) (lf 28506630216) (lf 20899323729936) (lf 20899323729936)) (node (lf 10891858449) (lf 9776435043336) (lf 10891858449) (lf 10891858449)) (node (lf 66448101) (lf 11704606938150) (lf 66448101) (lf 66448101))) (node (node (lf 7612490269928596) (lf 8877339877325848) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 21456599675416) (lf 15348102357004) (lf 21456599675416) (lf 21456599675416)) (node (lf 56988313) (lf 11291505739788) (lf 56988313) (lf 56988313)) (node (lf 206093) (lf 16378886649904) (lf 206093) (lf 206093)))) (node (node (node (lf 5511685) (lf 203089) (lf 5511685) (lf 5511685)) (node (lf 31052353159) (lf 13217241783340) (lf 31052353159) (lf 31052353159)) (node (lf 17070641) (lf 15347303863334) (lf 17070641) (lf 17070641)) (node (lf 60132005) (lf 8174475721856014) (lf 60132005) (lf 60132005))) (node (node (lf 9434636550935556) (lf 13426109218846) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 23801976485) (lf 33333768246) (lf 23801976485) (lf 23801976485)) (node (lf 54368971) (lf 14526164535352) (lf 54368971) (lf 54368971)) (node (lf 62245581) (lf 25543343164) (lf 62245581) (lf 62245581))) (node (node (lf 12116140824712) (lf 66143868) (lf 12116140824712) (lf 12116140824712)) (node (lf 49114803) (lf 30118821966) (lf 49114803) (lf 49114803)) (node (lf 6128983214411523092) (lf 11425707740168) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6777679273082794040) (lf 6486041923969066) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 42284685) (lf 8738526533284888) (lf 42284685) (lf 42284685)) (node (lf 65368729) (lf 16795909023756) (lf 65368729) (lf 65368729)) (node (lf 128667) (lf 11426239368204) (lf 128667) (lf 128667)) (node (lf 213279) (lf 13081412925496) (lf 213279) (lf 213279)))) (node (node (node (lf 69127) (lf 221537) (lf 69127) (lf 69127)) (node (lf 61174437) (lf 33331146796) (lf 61174437) (lf 61174437)) (node (lf 104131) (lf 15348110221354) (lf 104131) (lf 104131)) (node (lf 16267921993) (lf 19079919630) (lf 16267921993) (lf 16267921993))) (node (node (lf 73231) (lf 83502) (lf 73231) (lf 73231)) (node (lf 6589011495) (lf 8881055292500026) (lf 6589011495) (lf 6589011495)) (node (lf 5984586550283110412) (lf 15972899016766) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62773937) (lf 11704343745572) (lf 62773937) (lf 62773937))) (node (node (lf 78485) (lf 17061789064208) (lf 78485) (lf 78485)) (node (lf 64320149) (lf 29972566024) (lf 64320149) (lf 64320149)) (node (lf 111303) (lf 6908799584595976) (lf 111303) (lf 111303)) (node (lf 32831037) (lf 13079533877290) (lf 32831037) (lf 32831037))) (node (node (lf 25677872783) (lf 27688737816) (lf 25677872783) (lf 25677872783)) (node (lf 33738815155) (lf 15972886433806) (lf 33738815155) (lf 33738815155)) (node (lf 12391577405141072) (lf 6697144131543052) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 208167) (lf 31165816892) (lf 208167) (lf 208167)))) (node (node (node (lf 9293625257364484) (lf 203119) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14373639691) (lf 15420568410158) (lf 14373639691) (lf 14373639691)) (node (lf 8036632797480068) (lf 16385210637354) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197001) (lf 16237689075732) (lf 61197001) (lf 61197001))) (node (node (lf 14175577117830) (lf 17068242825280) (lf 14175577117830) (lf 14175577117830)) (node (lf 8468057615) (lf 7473268886903872) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485730830) (lf 16798746208360) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 125557) (lf 13078728570916) (lf 125557) (lf 125557))) (node (node (lf 41758355) (lf 27418204176) (lf 41758355) (lf 41758355)) (node (lf 33201942195) (lf 15972884860936) (lf 33201942195) (lf 33201942195)) (node (lf 31765077) (lf 16236078473224) (lf 31765077) (lf 31765077)) (node (lf 26404953571392) (lf 8390121199556650) (lf 26404953571392) (lf 26404953571392))) (node (node (lf 59081377) (lf 41442334) (lf 59081377) (lf 59081377)) (node (lf 11126791401141292) (lf 29973626916) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 117443) (lf 15961736378380) (lf 117443) (lf 117443)) (lf 202041)))) (node (node (node (node (lf 83591) (lf 213321) (lf 83591) (lf 83591)) (node (lf 117413) (lf 27690310686) (lf 117413) (lf 117413)) (node (lf 13219823971486) (lf 15348108648484) (lf 13219823971486) (lf 13219823971486)) (node (lf 30722629) (lf 6485213532145678) (lf 30722629) (lf 30722629))) (node (node (lf 37558923) (lf 15419373043728) (lf 37558923) (lf 37558923)) (node (lf 14645746219) (lf 7191380249055286) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877871624) (lf 16797529073712) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16805829165) (lf 12255731147824) (lf 16805829165) (lf 16805829165))) (node (node (lf 19499129481) (lf 54085198) (lf 19499129481) (lf 19499129481)) (node (lf 25950509713) (lf 8883531072729160) (lf 25950509713) (lf 25950509713)) (node (lf 11828556983734288) (lf 12665894236168) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 31780407) (lf 12116929044518) (lf 31780407) (lf 31780407))) (node (node (lf 79387) (lf 23125317656) (lf 79387) (lf 79387)) (node (lf 65368759) (lf 29967284236) (lf 65368759) (lf 65368759)) (node (lf 47643) (lf 16239308101644) (lf 47643) (lf 47643)) (node (lf 211217) (lf 8175854674803760) (lf 211217) (lf 211217)))) (node (node (node (lf 18098693) (lf 217429) (lf 18098693) (lf 18098693)) (node (lf 43862665) (lf 24472742956) (lf 43862665) (lf 43862665)) (node (lf 25954185889) (lf 28363487270) (lf 25954185889) (lf 25954185889)) (node (lf 27577927) (lf 6486038165872654) (lf 27577927) (lf 27577927))) (node (node (lf 38083211) (lf 15415081746462) (lf 38083211) (lf 38083211)) (node (lf 31855040165) (lf 7261199774810170) (lf 31855040165) (lf 31855040165)) (node (lf 54367883) (lf 16383603694648) (lf 54367883) (lf 54367883)) (node (lf 62233261) (lf 31717382204) (lf 62233261) (lf 62233261))) (node (node (lf 47000211) (lf 6766276462525456) (lf 47000211) (lf 47000211)) (node (lf 63796915) (lf 30120394836) (lf 63796915) (lf 63796915)) (node (lf 16796599297220) (lf 6907837511914504) (lf 16796599297220) (lf 16796599297220)) (node (lf 8777846451450040) (lf 12117465915434) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 42022028) (lf 7261195211407384) (lf 42022028) (lf 42022028)) (node (lf 65368729) (lf 15346760698894) (lf 65368729) (lf 65368729)) (node (lf 32817757) (lf 6485625580573708) (lf 32817757) (lf 32817757)) (node (lf 220447) (lf 16379960391736) (lf 220447) (lf 220447)))) (node (node (node (lf 37556871) (lf 199017) (lf 37556871) (lf 37556871)) (node (lf 61170313) (lf 47737902) (lf 61170313) (lf 61170313)) (node (lf 5840188786643076100) (lf 29975148586) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 24755145329736) (lf 6909212706765838) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 10615537167) (lf 15419383005238) (lf 10615537167) (lf 10615537167)) (node (lf 8468586023) (lf 30113579066) (lf 8468586023) (lf 8468586023)) (node (lf 31863442061) (lf 16797532743742) (lf 31863442061) (lf 31863442061)) (node (lf 32005804208) (lf 8596691142857764) (lf 32005804208) (lf 32005804208))) (node (node (lf 76421) (lf 24465402896) (lf 76421) (lf 76421)) (node (lf 32797451412) (lf 14522662278152) (lf 32797451412) (lf 32797451412)) (node (lf 126675) (lf 18274613256) (lf 126675) (lf 126675)) (node (lf 32815677) (lf 16240641865770) (lf 32815677) (lf 32815677))) (node (node (lf 7824008820896910) (lf 28494047256) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 33737762475) (lf 16795909548046) (lf 33737762475) (lf 33737762475)) (node (lf 59096224) (lf 8315625259687948) (lf 59096224) (lf 59096224)) (node (lf 216367) (lf 16386402865212) (lf 216367) (lf 216367)))) (node (node (node (lf 38081159) (lf 199029) (lf 38081159) (lf 38081159)) (node (lf 5372024290913567754) (lf 17344989535278) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5876288089845695494) (lf 15348380230704) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65393353) (lf 16239850215460) (lf 65393353) (lf 65393353))) (node (node (lf 74257) (lf 50415168) (lf 74257) (lf 74257)) (node (lf 5442533085787212814) (lf 28504533056) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 16385086166214) (lf 16799286225004) (lf 16385086166214) (lf 16385086166214)) (node (lf 13097123769010260) (lf 16239836559396) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 48049799) (lf 28491950096) (lf 48049799) (lf 48049799)) (node (lf 8668436978558118) (lf 16795907975176) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473561) (lf 8601222870259720) (lf 25473561) (lf 25473561)) (node (lf 201987) (lf 8315767530480688) (lf 201987) (lf 201987))) (node (node (lf 20003) (lf 24469072926) (lf 20003) (lf 20003)) (node (lf 97855) (lf 28366159920) (lf 97855) (lf 97855)) (node (lf 118467) (lf 8316587332369420) (lf 118467) (lf 118467)) (lf 212283))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d8fce3bc9002842840a3098dd62f78d02143857e6af9aee3b087f5842c51a0ec9a9a1029abe15485221559a166a09aee0518961841c40a14361034409122430462b831862983fca5e2989ae223bc8a626f88ed26cc9b22dc60fb4478fcd83dc68e6a860f32d989c9442cdfa0a68f0a44260ef22988ed83ace6237d502b40a910743c9105839cf0240287f9838cd4618790d6837d1223f150e73c390e5836d11e3e64fa33c08fa142ecbde3c390b9246c8aa03589fa3278919835cd1a834cd1e2dc60cf6a09a9a81785b21b99ad5832c61e831cf9a4478fc1830cc1a015846e3068056394a0bf0bf8709827cfc21885a7b2478cbd3bdd1223ed43b311d83b1374c78e6af4bdb1e29abd258cd2214343b30ec9abd110c27619743b30ec9ad63749af611087861a79aa1110c4420ec8ef66a08dd26bd9a7a69b849e6ac83b26b586d63749af60ffa09e68d815268c84a61a780ba6ba9aa225882762f660bb3c18fd969ec40a141a0521a796e30d587c93d5c50e34b9af13bdc49e6ac83b26b59a6e1b58dd26bd83fe8279a36175878a129869e6ba9aa232082761148bdb82a865d13bc13614e87ea13ca0b240043b33749af63d59abe6bb83b26a0853e3439a6e0ffa09e68d849e6ac84a61a79aea6a88c8230882761b4878e1978fd23f58efa3c08f9e3ee845213b84fd0eccdd26bd8f566af9a6e0ffa09e68d84421279ab21029a7a129869e6ba9aa209d86d20ec812e054814668c9a1602e806e2588f9e3be8ef63f4801e2f686650ecda366a8827632083fe5b896e614385063028d3634b87821ec9af21978fd23be8f9e114896217d80ae68c80560a08ad60ec89fe07e5a7b6bb809a02a9a166b889d2265856a5254f576af84421279ab210296e25b98db66ba9a7a39a8f566a08d22142850e1ec87b681d4f573749af669b83fe8279a361279ab21a79aa209d86d21e3865e1ca8fce4478fe5374da6e3d58dd21299ae9374dabe3ad849e6ac8e663098c823748cb182dc8a602a8c6e23960af22980aa31b88e9374c4421279ab23998c2682b9aa28279a3610290c23be9006435910237f8df62978a622f58dd26b888a602a8c6e23b898682d8d426bb60b76af86ce26f9a1669e87f21fe878214e868a6a0804634885113d5da6e8279a361279ab21299aea3098e663208f562978a626b888a602a8c6e23a891e32e90ca3c18ff269e87293d5c4a66ba849e6ac8e663099abe69e872a3fa8efa4408eb637f4f0b3c28f5582cd11e3ec60af1279ab21b483fe375a09e68d82761998fce3bc90be1299aea3098e663208cb1827c4a61a686b26ba9abe6a89af63098eb682760ab3e7a0a74488fd1827cdd6101849e6ac84761299a6e6ba86d23998df643f8ef23e68fce258a09b004866581fc03614350e325d89c9162e0360e0444381f9ae231b858a6bb9abe1619a1615b9a821108136343851a8269a368279aa21a79af630c9af63b09a3601b8136343851a5b8a0a635381764388f2f4258f2d829c8a626188e623ba0a32c48a85827c06e2298136100878e09d84fe3ec8ef23c88f4a05d829a2618a5e23b609b34384021a9869a1ac9ab26a89af61e38c323b08dd613f8fb23ee8ef23c0900243f8fd61fb8df61c6866181fc586685856e6a081361629aee34384026af851a30d899601da09a6a8878e13fa07e3ec609b01d889e1a6869e68d9af62988176231a0973ca9027444902581fcef281f609304d854205d44ef04e9a3204d9a16091858604b809a06a898632085de13b9af236b9aee35290d63be90c232c8e6a3979ab2823c6aa6bd608b436a0874448f89820cd36057851181fcf2205d5adf34b850d2edcb0e2ed5a9f10080ba17684556a3cf3e07dd12a3da41f307c803607d5a7b6af886a6ac5a6b02d8c821155a636989a6a6a585e66a75a6b16e85b26b75a6369c9a8e1739a79697da626979a7216f9a79698e07e69a85b2698607f17585ae6a5607b2aa8aa60d4a0770578b7181ccdde3138e3581bcda2306606b2aa8aa605381562dc60670548d2214560633288d16369546b148878e51a504743e9045817da6e6a685ae6a041d30749919816cb9a2c88bb9807cb9a807591b0d283b5645d91a6458add5d0d7425d18add815c7a61a28c06145605334c850d813c846613604b1f4a0473a88e9e3066043241890a11c49633208459255c9622ab895580fc8a629e8c6623b532706c932534acd2a3498b7180ecb2e0cc53274c681ba4c960370d3835201560334278cc3449907932fccc22f08cbd267c96a267602f25f8a0d80ac40a10384d1809cb1e2ec60232e78902807c96e2804bb32e68bb1806c96e270601734b8515804cf6a44a8f5941ace52306433b141850e0d58d3234d8b710c9c33a2ad83251f1c92622f8a42408912241a47c31f18b6e1f0600f3438d45802c2ee0d683c1361cd623608c19359cd663618c19801c35e0ee600304989597ffc7660cc5ffb0d283b97fdc1420528b717fcc402179878a13d5fef0fe8425) (ReplayFast.packedGroup 6 0x33c8dcd844c66e1c0610f3a6a10b35d8ed1841ce4a0be866e1cf870183fc2ae0de60f720d82fa80142ab33c8dc90a7c2aa0a78055839cb9a2ee60e3240895d837cb9620283420e5503f449903d833ca6e0c5907b41e91263d760cb41e91263db4e033808e1630660ab03782352edcb9a2ed609b2bf8bad109c082109608f2c48a8181fc8ca2a0605f1c88b0a0c65cc316d9cc16b7c1466b74f9b03a8f9a4478f1180fcc263978cb17fcc0960155af7348814616085116bce0de3e1528f1b58c864a34dd33258dd16acce6a32c5aa30568b716a6cca234ba07e11c5a331b39a3169bcd1a4315a373488509521cd1217a813a13e4fb702e85da0fe8fb61158bc22f3842246594853edc3fa3e68f9e44791223e08fb61088bc65214f8b8398f89403d0f24035a330fe8c2e39a84221ca8f864488fe9521c13a17684f951dc3ae21154733ae87ed51bcf5243c8f8d51acb2a33f8e7d4a4c4161b9868a8158bfa00d84714a3c3fa17c8451466c152143519782c8f8140bd09640b510f8368f81431c9ba2dc4fd3241895d3ecc9b62dc4f573208cb93c3c5720518505353cd0e3534f0715c85113c0c90a0154efb2278a6223044f316d813a13c4ef33449ff1378c41600d804611c8bfa1a24bdb0fe8c4210846f704c820605a44f30fe851e13c44ef2c48add13ac072107c3fa107442f0fe8c2e10b43b3029a03d005c4322f684ee11e9ab20059a820ec9a9a37884ea16c8ef26b5a0ce6af88661bd4de33789abd3a1cf0e4434de30ec9a9a13b847a6ac886613b8bda2f38bc61209aea11e9ab284283b26a6861e3f28f0239a90c632c4bdb13b84826ba8f5631d9af26af8f062f6869e6b58de21b987823bc8ef939dce762ac8e853d5dabe13b84826ba847a6aca10a0ec9a9a2198f061a79af63098e662f69ad61b98ef21878cb23f28f2744490c5378c4ee1b98ef211e9ab21209aea6bd8e66842840a328947211c803a1a28de239d4ef313b80166a083b26a6840a3bc4bdb0059a820ec9a9a16c8bda3be4f070ec9a9a13b847a6ac88660059a826a8878e3be85b21bd9ad53bec3b26a684ee11e9ab221980166a0840284284f64a48fb11bdc43e10e84ee12080166a0a10a0ec9a9a10285ba16d9af268c8ca203484721bd8efa373a10a46584ee328843e1209aea11e9ab21028d163068e6a5218e0a39d4efb20a919a81283630d983620154ef316e85b66bc9a323288dd3034847113bc4ee1a39aa210c8dd23ee8f023f584ee00583b28178f063d54dd369b84ee12b9aea32080160eca05e6a0a10a374840213d84f22f5800e006845682a866913bc0160eca05e69b9a82100a10a6ac84ee3bc9aa21b484523e78efa3ed8fd26af878e3f38bd613d4ef30ec9ab26a6928e13b80160eca05e69b9a828429abe1a79af63c99aee3438ec251a8ef240087f93c9c3b21358daa6bc83b26a680168179ab23c9a10a6a09a6e13b8d124a4946b1008f9a3ec845600384f93c9c3b221c9a9937ed1223c944ef10c843a6af84ee0ec9a6e2f39ab2005a05e6a084028429a9a2198dfa13e800e832844d4a4cef23f0861d37ec3b26a69ab221984ee69b80168179a821008fb23ed8ef23be8fe63e7872a113800e51b9aa21a78e626bd44ef10283b21358c5669b8c866bc8c722f38bc26ac8016817a10a6a686d26a8869e6af9af621984ee01486823068d166bb8ec283844ef00583b28179ab21358c562f08bce2f49a6e102929268d86d26a89abe1a79af613b87821b3a10a1a28de63ad8ece51d44ef0ec9a9a21980166a0840284284ee13d9a163ec8ef240090fe1fb946a83f8eb637e4f071e08f0551bc0160eca05e69b9a82100a10a2f38bd232084fa6ba8fb63ee84ae3be8f026ac8f9e3f586d2826844d51acec26bb52931a686a66a886d26ac4f570059a820ec9a9a1a39abe51a9aa1005c3b26a680166ac8f564a3c8666af4f5710ca10a0ec9a9a1028f566b5946e69ba08e00d81460549a160989a32081928e4a485d26bc8d2e328850a20a8471823d46e69b848210c83b2102850e3488d2e370546f3d59ad610c80166ac840a51b86d26a887a61418f566b580166ac946e1b49aa21e986ce10c840a011868a301850951bc43284283b26a6946e0518152685826268c8206170928d51bcf566b5843284283b26a6840a141850e34b9af2171946e20a946542dc0d21438bf611c4f5710ca10a0ec9a9a3d581460549a160989a3208185ca4a34f573d58ef23e690b610ca10542dc0166ac83b26a68d2234b9af237085ce1209a6e0ff86d632184513d5c43284283b26a6840a3f090b618785ce3d550b784283b26a681460549a1668c85ca3f6c2061864fcf0ff86d219840173f38d2e0054fcf12b83b20058d22370401700584321e0840a142401783d80163c1c47a69b83fe1aa86a66bd9a36375827619a401711e9a6e0ec9a9a102801617085c668c9af20548d2e10c850d005e08e11e9a6e3f48efa3e783fe12b9aea320845602e9a3205480163f68f06)) (q (ReplayFast.packedGroup 6 0x253624302189c50bcc2f28906273061a2718a3cf7241791198a2ce1a3b6628702181aa00d81298a0cb1286c627f34a89f6260627b2408a0189dd0423b3627325d89c589bc2d61c7831989ac8f6279626700584d9898c9722dc511f0bf911d897cb222ec625b2ab8bb1895e0ee3178c663b5625335d8dcd893c1f60e7624b414907d40fc2c638d493324c903e26642ef0bb8055891cab6646624319c828188fd08a32c623b31988e5885c96e27f61937fb9af218b616325a89e5856cb46279613f0bb8281833cca211c512b44a8a891e5c7962d260bf41e831181bc46282f60572c38bb1278c96a278604f2b48e816a6c0a62395a3731488dd4a4c43e10ea0ed44ae0b61b25127240894d448cc5a3178e722b4894d447c2f20154ecb3318ec9446cb928565117345a06d1f1c89e1f151130f2a2150cec4120ce43f30fca191440cafe83350fb105a05543dcba28134b8f2e3a161109cc4610950f32e6a13d43ac7a64a450d71039a3542dc41242d50d31049a353c1c4123c150b31049a99110c406110439b2e58399113c3fe11346671018665198c406198466b1018669197c40619744570ff8455117c3fe11744530ff845113ec40213e44ff10084fd13dc40213d48bf22788bd230c89e23048c722788c5108c3fa10849e72e489e529bca4a29b4a672928a650e4cb960e4439f2e5839d27ccb9227c49ef2e489ed278cb9227849eb2e489e910ac3fa10a401f444801d3c5d1123c54fef4448fed425d12244050234489021401d1224014f4f4488f4d3e1d1223e1509344890d5414d0fa4144f4343e8f412a8d11a2a8508f446911540dd12640d504f449904d2d2d12a2d2501740590f5422d0164345033405903123fd09623f507342590713ced0963ce4f1b4258f193fcd0f23fc4f5343c8f512f7d11e2f7508744790e93cdd11e3cd4bdf42c8bdd2d2d08e2d250374248b492a8d08a2a84eff4218aa123fd03623f401f3bf801d88dcc82116c3fe11662330b683972e5839588bcafe2ebcb8e2eb61d72cca1d5823ca4e8234dd31038dd1521c402521519b10491996b7c4126b741d32e881d1646cba26466067104a065810c40e8106053104a05180bcb9e80b6017104a015237c8a623748eb22988e937aca5637a4283296828111cc40e11c450710485052a2ca4e2a24a832938a81260c8ae26048e322988e1239c8a62394a032e78a01145c412145450b1048509144c412144450f104850d281cb9e28149ff2e789fd282cb9e2824a0f2e78a0d695c016695468b10586897fecba27fe43b72e883b50efcba20ef43c320d83c10eec3ce0ee5af71049af5820c412820600b2e8a0090cac0560a782de0ca4bbf2e683ea2ef622b02489c5889ce7a39d99323908ec9888c1960df621f058823985bce1e85b8e752a1cb162a14ce72ca8e1e39e8e763b38e463399041886c3421ffa1e92a1ca4e0b18a85885cba2074817e08f80560bb9919856c3922d189e52a1ce262a1609b2bf8b8e0c6a15a826621325b89c9883cb2a33c8e71882ce1e64c8ece881e2024104e2b0b586dd234ca4e38a88d186cca4e0b1a1b1880cd6a38b8ed987fc37a0df82a20af817e01561fb2e789022b761f73ff8f6d87ccdee39d61ef23d899e24d903f40f904d87acb960b38395879cf620c650433a58e92306501b44690413decd6a87948773de901a21d61e73558c19878d4ae3ba94a93f5d1123f561df35d8ed9876ce4a387873e39e61d739287563a061d31db8e75873cd3a3b4501f2c6901d872d05640e4a6b2928a69871c8f624e61c34158f3d85dcb1685d61bf10286b9407ce321bf4f474078f45415d12a41549633a68e1e3b3431f10489610c3c31e2a5830d85dca4e85d607f293a07d64cce463318e7129fd78a64c85ea62a48d32348a7d85dce1a2a14fbf43e8fbd854ce1230646ff293a1750b2c2ca85443c32e882fa0d783c11bec6fa2b686fd86ec2ce42a61b72928df229b61b338c8a8583dcba283d61af0ba873a0ab832d2eecb9a2ee61ab2e68bbd042c10a03e8055869c65622660a3293a0a13ffd1263ff61a329288b6299619f02181a92eecb262ee619b0d5a12a865c6ae0de61930ab875e85ee17a0c9825a0e1618f0d58379420d12a4208aa1418d0fa418618b0658d7627261870388319860ce323b3617f1d7832585ec75e22661770ae8a850eec34a0ee61732958b7185bccc63b2a16b3a48ecd859ce4a39e4ecb3378c1a3558e963b260072e8a005858caf628d8bad801c82e8014f7f4078f7d857cb6e3b34fe34468fe1856d0a23d8d11a3d861573918e4230661530a9805584ace9a3b360cf2e383422eb909a44a82ce208a0cd3dae12a3da614f17a9f2d852ca4e2a16147065896e27161432938a7d84fc3ea2ee613b8048315837c2ce83761373828e22306613319b87c984bcb320cb612b44a9099833cf6a0e543bb2e888320be83b9074c2f607450ab2bc8a4a833501b42a9019849ce4a848cb2a847ccf23a0611b0b782e60156117) (ReplayFast.packedGroup 6 0x6fc9dfe14c9ebd7d7df5e14e855e76d5f5f6e5852e6d75bcf7d79bce15a9f690e8c5427ec414f0e8814e079651738b86b9772de76772852e7c665131d6a50f18c888d350cc22350631b2b9a319942c64e941c75a223650339a9bd193fcf4642b640f2b9a40d93eddf66fa854a7c864f71599da593ccd2e14264ef044a4eb04080558d0cca28d064e70f3a4b527ac9ea938cb3a2eb64df0f38895936dbfa3979bed23fccfa83848a32288c7e23f90ce32d64d70d5838190ee43a4274b433dd90623dc8b9606d88f62a88b4227964d30d5837d359cd663b464cf33e895d81fcb1281f64cb2c4895d931c28201564c31438d2e3488dc592fc5c274364bb025809e2a064b70d2837d92cc10e03f8055444c13e07b4267099826a062911192bccb692ad08a3e564a733e8dc9928cb66270649f0d783bd924c64a924646f048a46d925c3ce925649b067805584fd03222f435b0d6a13d925c34a0de64930f98895923cd8a3b4619330ba191922ccb603aa4873c690cd920c60e6ea647f35e8ed10bbc2f60bb647b2bb8b024e564772c280de89b647303789518e2cb8222da3898bfc8f68bf4f2b8218f2991bccfa255646b38f9571919d5ca3b795bd918cd7a16a6457915a4669189e721579b75919c51e15285466e0646314b85326ea64579159dc66d1853a76664579159b421549da5917c51e15385467af645b14b85367ca645714985226d364537cc9bc614e9e8d913d56e91294c620793e5912c826206940986ecb7686e64432bea44184ec2ce84ea1e9911c0a683b62ff038a2fd910caee2c293b1324cb8229b4c8f3248c8e2b7643f4ed8afe59e643b41389a58fbcc4e8fb4f8b3e2842190dcd7635e81a990ccba2212642f0b5831590ac8b629a642738f9565908c7ca81487c1907c5820c7641b0b5a13a8ee608f18c85a93bdc3ee86a48d73bd8fc50b0c8d60b0a08d905ccf21d8a12239d8ad2388895e8fae3ea253641335da019903cf6a8f3640b35d89c1901c82a8ec64032ca8cf225363ff32584718bccf6e3ada2f1859c02604a474b1d2a1658fec15201550b705490b58fdc82a22363ef3128ed9519cd2e143533752383ee5239336519639b8fb8ed9527cd7637153374cd94aa4cf94a2527a39a8fda4022dda3fe8428d762d98eda2708dee22c8a668fe9075900d09a8fec1f61d6864e22387fe87a834252263f78e68e9a842a12a3b48d568ff909a07da3f61ffa3f98ffe3ce28c94958fec2ce0e781b251e63f70d587ca1f386a20e0a3f3051850d8fbcdb639d63eb024a0ed8f9c8ae2dc63df8f794a98f8cc6a38d546752a94668f7e3d252c63db1d684d58f4cede52b63b31d0a3b182fc7fe22354674cf948e8e694a2523a0be519a3d252a63d722c89c58f4e3d25278b76524948a28d910251e63d31d2882a8ecc64e2235467523a39a528948e52794aa5238b765248a360388b8e1dd909a42b81f63d182ce523a3d2519888e1ffa3b1519c60651982358f4c2ce8ee947982fd48e82fa1271d2a12582fd48e8e694a24cd94aa0b38b2a5238b7633ca0be1d8a12239d8ad237b894e22c8a6641d81f6522a23251f60bf33c8b2a0d587628488e762b48dee253895e3198092037a0ee82f82860e089be1938dcd8f3cb762eb63cb07d909a2e363c72ab89fd33accea39d63c322d9f9d8efcc8a3138c198eec82606c839d844cab62ac882a84463b7208839933bccda33b8c198ecc39e519c1b251963af316a3ab3458c198e9ccee233894d8e8c02606185898c4c1b68c489e98e7c22e0e481620cf83818e6c3ce4f5639706d822d69bc1b60e4549f0f992954cec97227189c20db9a6d4cdd33a4cd8afe527533b2bc8ae64ce503340c8f958e4cc5e239638f06da2698e2ca6689289ad8e1cb82267a24a29963178c583918e0cc66237637f4268bad8dee3020e063772b4895d8dcc90227f636f25a8b498dac09e23863672cc877e8d58ada0cb63632da89c9889cb321dfa2258d7c09e8d6cc6623a49e323d89e18d5cb3233da3531df8e818d3c1d6015634b33da1d1851c196851896e8d1c8ea31789c98d0c0d211c633f80d83798cec8f68b462672488caa24aa2658cdcf6a2eb63332cc877e0cc632f28c8bad438cd7606190e18cac18607963271ada0721b2632341890a58c6e31a29b631f29aa31b330909e2eb63172a789e5873e1ce2696233207834288c432b0b983298c4cb460e4630f03184c98c2ce9a3b4630733d8e758c0c09e23962ff0b381b60c4a28f3d8a28d8bec1e264662f704f81a98bcccc229b62c333da2c18bbc8f606da2ee8a360bf82f8a6d8bbd01a24e62eb2a783198b9cb6627362e31198e5232962df024812988fe23e3fe62db3878e758b5c0be04a62d306d91198b3ce261da8e798b2d0623dd62c74108b718b0c76a39d62bf1da8e818aee0568ade0268accd76842a2022d989ca8abc9c202788e98aacc663b6507b41e830d8a9ce4e19d8de98a8dff606a629f306a29b25e8d9e27f629702281298a4c8b2))) (q (q (ReplayFast.packedGroup 6 0x5d38b9e2e8862207f8fd6465d8d65b98d1252184fa5ea812e95a4fd72e78b9a28c8a1a28b96253eecac62aa866b33e894d016cfd634498cd003c00a02789be31788ee239891e00397c6016400b107800a108405b5d38c5e02789be239805a34488ee3e08f8e82c8f5213e80063ee82c65aa400f5d3891e5f1805a34480660039196107405b01686695f1cc2e31da4ae108400f5d380661078f8e3e48f523c6800d5e9cc7632d574f2e78ba216e85c6174986e5e19703034813e07e400f003805b6358226188400f2478a5e13e805a00380ea08982c65f64fd72e78ba263385ba52184fa5e9812e00390f6958988d3eec09e26f88ee2398a5e19a85ba016466b5b0894a637405b13e801a0a6400b3108c2e3118bca2f18c1e0168006002806601e974e16e84fa3ee8fd65c0998e5f599da1a8994e1e386695c0c9be23996aa0ec99f294c97015aad6aa25297dd5dcc3fa1468fca3f0a08682c84261078422001806601e8c1e2f18c2e3108c3a5bd85825d385ba13e574f63397c663d89be29ea4455bdd6f6679570b19c8d96146973e5f9970a1078f863f1886e5f2570b310977230b975e311974e019807a5a8a59e5c257cb2e78ba25f257e75cf8b9e2e884223e18fc621b97cb187862e17481fe9624673365851a2b18aca2b38aaa19c97ca5f98f823e5a0da439a00e15d85725cf97665d08c3a674971e42199165da59d315c8ba2674970602ea5825daa59a5d7864288d86ce211658302e85f643d59d32e78ba2674600f36597ca5f98f964398672146a5825d198c6661858e66c8c3a3aea00d960c642615591f30e99173418d45615cba261588455f2cd9610c851a2e78ba25cb97ca16698ae6458f823e5a0da82c908a6479936521978e04f81fa03480ae61c85de43d591f2e78ba236a8d168188da6649987231c8c2e32d991e3ed892e5e396c664fc23e07c57cb19c972e3658432146858264b8c3a1088f8283e99126438ba264f884e21188421b397c964fd92e30e84223e3900e6438ef264b8c3a1088f96439990e94d8d02351ceba35157cb1e087a663f844219897ca375993e1ab886a6414ef31e0947119cc4322d58b521ff86721f387ca19b8ef25cba58252f8b9e968881254094e21d699061b5987295990865e39936277991d968cba24fb65832e8a582209880e507875a64186d661ca566421978e17e9935960cba296093fd965c75a13265832e78ba255681be5e3a5826004ef315d85723bca59696888168239539968e5962e893fd965cba2209880e9694ef32e894be4fb8812965467310c8ef219c857615ca5a296a94ca205a08e56365ab9688ba250265a39688ba24fb8806969e08e50765a32028822965e08e53846733bc8d96146972e643858264b8c3a1088f823e3a0da3fc814610485168058bf63018c0a64da59661ca5665e385fa19c803a118868a63f878653246731ff8aca2b384721b387361c0990619c88521c9805602180965b1830a5f265972e78ba232185f211580ae02e81fa5e34ef336584321468b9e18e972e643859a62b878a6458f8282c8ef264da06261c85d653259170fe8ac62b28ace2aa84261078bda645807a64f89be0ec97c9674c63607c57e70fe851a109841e108806601e8c2e3108c3a96596f6163974e5a8970a96797715bdd6f65f999fe674a59f29ea541965d9e6163975d95cc24607c50f73218455365c43236598365c58b9e2e8819207c90f65de863243b85b660f50f760d8b9e2e881f25de90ee178984e43d985795d884143bcb9e2e893ee54081b64ad50872e79085365c4325c5857260f8582617984a051851a2e790ee959977a96598563659862421cd2e95c4d972e78ba234185d231d93ee5408d9606d90868276597959977a15c983e2e7a59a61885d254089de61450ef60f982a965a59a6188d0617190ed966cb9e34b8c8a369659760a983e132875a1cd90f621585be53850ef2e78ba23218d9643b90863e88fc2115862202b80ba07f81ea5de6593054a015963c6b20e0658b07c9705961cb560e0658309081f195dcb562d4a57595fc7fe1f3657b3a08e7a331a1358f3cae68f3657719b87d195ccca2369656f4228fad95ac0be07a65672e78ba2054a56303481f9957cb323a0416f01d88be825816d822cd2215d9199352cc3a956a08a352655b01c9fed955e0b6239809213660c702e8c8217086228318455954c3de0e1654f23d8a1e279654b2c58e1a8506547368890e27f48db25b8d6e23689c1950c94a314809223a6397286a3958e2caea8e2653f069838194edbaa77185667ca6537142851605185a93f3cdd63f365330248c5225288e594bc3de1d7889194ac2b22a062ab317a2a9949ddda1579bc5774ddd27ae9dfa1479f25774ddd2148854676c5dd3774852e7a065239489dfa6fb854a7c965239489bba1519b59948c55e1549dd1947e51e77d85326fa651f14e852e6d5651b7ad9b8e1579dad93dc6ca09f86897dadf6a93d9b8214d9b4d93dc54293d5f6b) (ReplayFast.packedGroup 6 0x5ab900218d859610485aa3488b7e5b78ede58356df481876a1ad86ba0a18dee389a13657f8cd68c684da287812257656bb33d8e81006c00a0588b562d496ae400801a5ae87ca18d8d461fd51973758df5351cba2351952a20293fd351cba2200881250247f73519911006c7365ab87f62b28ace00687011fdc51a002843261084ea3e48f2e01c81621fd90032d596c20e047f707f994605a81325e4825221b98fd006cba221087821b396ae10c800a058851a2d58b9a465873a0fd838207f86ae5b7801a6198dd6198a0fa4008eb61fd401b01c84ea3e08f9283e8f2e197801a05a56df61299aa13a8dd63e0a0fa198519761596ae10c800a1468aca2b386b61c1a5665b081fe5b7984a5e7807213a81324658f915b7d6c218d96d321a886e64156c32e68ba20ab83f55aecba221156af0028b56058837d5aad80e2e88736216884660456a3603886a60154732d58b522b28ace2e887ca1c18845465cf2e05a50f765988726434ef32e88841365c0b643d4673207958d13dc5fa17c978e959987113cc5d217197a29599885016c822507400f2e888162019409002cd9610c851a2e78672181800a01680661078f823e58f86836a0b24228fc613c800e16a976a3488daa5d78c2e3698c722159755003c4323658672002805a14680661078f82836a0b23e18fc613c8f8e4038b9e2e88582051800e13d81fe184820e07c97b65ee979e3bca01513dc51a19c800a0168d96019841e3e0a0da3e18fc610ca0b213c80de18184f6421a59a1334fd702d84593eecb9a3edceea3b89695351c86e661485724b8cb513dc51a19c800a0168d96019841e3e18fc6668862e2e8884e215886666d88460648fd513cc0de18183fa146859a16584f23ed8fba13d8bcf36a84cd13dcba266898a602d844e11586ce2f384f61e0878a35199b53eecb9e2e89702188820e08997a93edcb9e63b8daa6379a6a818986d13ccb9e2e88fb604f81fa07c80d209097f216b97f9016c00a19c860636584322e78ba2016859a16584f23ed813e2f681fa5b080d216b96b93edcb9e2f5a0623ed978616b977d3edc5b6170986d2f5d8ee16d97b913cc51a2f598ee66896fa1468bda5ee8fb66298ba212699ea30b84223e08f8682c8fc613c87821e3878a65699b61b98d4720f884e1874bdb2e78ba264f4bd72e78ba236a8bd663796ee2f6993e5eb4bdb36a8b9e3eda0626264bd72e78c2e1088f863f18bd65b08bda5a98fb681896b92f6cb9e2e8862207f81f12f5cb9e2e8993e30b84223e18fc61878c2e1088f863f1862207f96d1016c00a19c8d96146805a160976a5a88daa5d78c2e1088f828368bd62f690865c74bdb2e78ba2320845602b80ba5c1815207e4bd72e78ba2818971e17097060548fb9016c00a19c8606365843214685aa0518bda3e08f8e3e58f86836a0fa40390e63f1805a4658bd65be964a5ee85c262986061268dbd2f5c1462e78ba24218bd65ae85c25a981f209096ad2f5e0161e08d2e2e78da631c908659296aa5df98a21728c3a62187a661d94721988bd635154732e886ce211884e51c56ab1e085c216f97a21e997925aa845a004865d5aacba21b386d2211875a5e5564b2e78ba23ee51972e78ba266896da4219882170979e3eec0be07e405b1468fba146861e1468b9e2e8884e016919666799a26618c3a34b90863698846108988231c86ce3e0a0da11451972e8884e2b28ace219964a21088461e98fd642187361c14fd72e68ba266096de609405b2138b9a2e8885652196aa5b6400b19c8d961468b9e2e8970a5dc800a160805a4658fba07c8fd55aad6aa60356df1ce83f5592cb9a2e898125b796aa65a4fd71468d9619c970a5dc800a160805a4658b9a2e8964a3ee8fd6187884e5f588662f68f82836a5825b94bdb0fe842610784222f6807a30b8c3a5bd57d7667979e30ea5825f2d10e10856d35b4979e08599915b4c84e2e68ba221996d208596e75dd96aa5e556d32e68ba260599725aac3220fd4fd71468672365970a5dc800a160805a465964a2e88fd61879882213885621998865899879592cba25b6861e213885621996de5b496271cd88453f5c51a36586725c2977200285820169196187862210c86725c2800a2e8884e3f582161249486664886665a980621087a60dd86b5521c85621799653f5d79e2158fd5465c5c617491965ed979e30e8d061088f964398d45465cb9e2e881f2959823e5ae405b16097721468b9e2e8805a17185d21738fd646581f207f862d465c0661078f9643997b6647979d3f5cba22138fd65e7977e5e8886621186e25e54fd72e78ba207c824295997f1016c51a5dc800f3ee8b9e2e8861e188820e21b81f25e7400b36586725c297721818432146859a0028f823e4a0da82c902e003805a5d38b9e2e8862207f820e08997aa04f81ea02b80d243d98913eec1fe188405b146805a0208c465dc8fba1468fd622f851a3f5974e2e78b9a18881fe4658a2228d8d7e59251972e78ba24654fd7)) (q (ReplayFast.packedGroup 6 0x60385525c346e339e801a521464b14e974517ecb562d485fa19287fe1f3864e3cd464b1b885fa1e598562208b9e2e8977619281f11e5cb9e2e897a207c825260446e31e585fa35190021b885ea63190ea6155003351879617e8b5236b975e3b4900262f98c66398eba615943a1959315400c5da400853e6208476612500336b98a211d985d1b8d8ee66885da14b86e1351c50243b865653847970028502193948d17ec64e17e46e36188476629463734b919917ec63600286e21e59ade351850260498265dd85fa53847971b886362d48b561e587ca4008dae0028d22143804e19f84122b18aca5a88c621298c1a11d8ca5400c00a140948e2d48aca2aa8f0e1a3869e0068ed639e94851e5c00a140948e3cd850a5d19986348856a66c46e319484120028b9a2b38ba22aa90020fd96c205187660cc85061438086040974e5c246372e88796220884218d86e25b494711b8c79622086362e8884211d86e21ad86525b0543b2e78ba206c903f06e94393c3d6a65cf97161589765351cb9e2e8a5711e5c796127864e5bb47972e896e61e588461cd96491e5d6e6104800a2e78ac62b28ace2e88aaa21e864a07c87963c3903e1e98e821ad84be0368d455b9caca2aa84861238e821e5903f104800a2d481463c3a41e14387a63b48be630186b640f86b95a8c00a14096e65234d471048146025850e30282a2015450335185025a8576b2d58b522e888461f38fbb051a41d140cd461408fb9378cac62b38ba20368462211467710584121f4450319d8d46213850209796c22aa8ace2e68ba20fd833212886b619b84165d3800a2d58b5221187ce051850e3028de15d7d75e62f8536667575f14b856263957570ff9a695d3cb562b3867a0a04d4719d87361da85022138b562d48ba221187ca1f38696051a41e3b58d455d0c66e21146e32d58b522e886e21f2571f92a8cb15c2cc0a015546f147984919dcba2213884219d4de3140884e2e68ace2e88aaa5b083f60cc808693a47f7667990e153984919dc84e19d8f3666146771fd8de219d9811378c7f6213946e60447f7140884e2e68ba2378946e1d983f609787f55bdc55614896f551bc7360034de3140884e2b28b9a2b38ba22aa8de209783f65b083060cc946e0039707122870951bcde22b28ace12284be1c299ae12897d261386ca1ad807a377868a30b827210a946e0a4570305185055beceea56f56f766c9af663156ef2e8847659288455b9d70e5fb855e60356df09481f11b8c6e221156d32e896255b1d6c65cb973e15197155b1d6e660f855261245035b18b562d496d214096dd5b9c54a157990d5b7c84e2e88d461cf88455b4cb560e0884e0028b562d48ac62b28ace2aa86ae1a486a63b387ca351873e003974266199be6138eb615794b1140c5023b356c73ee8796213865240056b30d0a1e95a9d6a6159855e66756af32ca4aa10a4de3378991221c99695aacf923c680e55a9d84a15a985d43de4665704fbb5b490f5351cb9a3ee94863b9969119cd28a20292c5003cba2351800e19c941d2f2cbca19944fb34384f9003c00e54e564b2b28ace1c2870618d9855521d6123ee96993cdcba20038f36016c05a53851a7064837d43ac8825fe4fdb1a387c93cdd58e003c00e3cd4fc353481b64a64f375328ba220293ed3c5cee65444bd72d58b5284c45031ab838113dd74e2f5401b00699aa3ac999d006ceba3ad99fd002d1a6006884e0028162146843282386321d6859613d8f363c584ea3e58f864228fc614097ba5e5978e3f697ae43a861a1718fc2126977d43ac2225ea4fdb30b8c766ac4fc35e3884e5a9821a18b45031408f1613a8f923cb813201c8b9e2e8816a06c81ba50f45033c584ea3e18fc63e48f2e3e3900e3e0a0da01c884e43a8fda96099066439872140849a64987ea1e09a3290c4f1760f98625de85d23c54f37959815259284c53c5d86260f884e04c8fda0818fca3f08fc63e88f163cd8dfa960982a52196b201780b203a81720718a1261454871268dc9469e51200650eb43a9935443c20202c80e543ad8625ee84ea6bc8fd91bdc69a1a7a149140c5025e396a60868619140c1321bd816a08096c503fd10e960401b006800a0588432140859618d80fe1fd96ae378d486643885264146372e887a6210450303f800a05885026158636400980e60496aa19dc852601450300281621408636400450315d80fe10c800a1468b9e2d497ee60884ea30e8f9642285026098d2e9668da66068c7232c8ed23ee450313a8f96439982230e991660340ff18e800a058843216a8596348801a1058b560df83820af82a240096ae13d80fe13184da43aa5663128c9613c91a6306867619f8de214540ff2e8824a03f9206015850221094e213cc4f25b744f736a908613244f313c85ce13d44f313c99115b7d7ba66d85ca64d56af2d586920e047972d5837d006c01a2e69606002816210c96ae400863600696de91896111e4c7921e556df0068b9e57c800a0588432) (ReplayFast.packedGroup 6 0x268c9a22ce89ad7e6d5be20795657d9cab22ad87057a5c4328235ce72bba1b5736c6422265bc72ac8ab61c0598f2ad8ab21c198866635af33768ea569ac1b62795a3368c9d69691cbe63018e3568cdcda0c29a4567fc57266d59f3319809e83b59eb0b39a6d1bac6ee1ba8add676caaa2dc59d33168c5e2a259bf1f89369242c90a25759b705181a9073c1ce8d359b356f8822544594f828994d66bc1f661059ab3168e35668c59a3a5a535664cf4208a598f118805565cd972136595b20896b14aed54a03892b9393ce4e3059959661cd5e3065983378843265ce30e04a59474dc9946208934d65ac34e0bc594749e9372651934d0efc1b2183823109ec34a7fe83be04f8279659e28213c89555c1c3de0aba17d222d706222595b240a1fa1fd911d44ae14a2c49129653e0b62a24b1b10286b51bfcb1a1bf59470d0993f06c839964de03687f592f0b382860c2a39d1e7c4e21e751a70d591a5649c8122029529200c802502591f008802607959172c7a0e1644c96a06d83928b289e5641c80a0b396b2804a05d63fcb0e86c58f7775984e7a158ef7bc9fca14b9e25639c19e637c2be0e158d772d9c4614b9c71633c352060837d631c736629c43213158a36289ed27d9878e7e458a36289ebe1e19e95628c79a1e29f61626d29213658935928b1a88e86fd0cacab60ca588f6f18a626c95887105840e1c158837c79f322989ce561edcea7e18a627e6587724280d9200c80a20058732578952314a0ed61bc34e105868a304a03503dca4a2e0903503cc0f200080f5459c6ca1ad8dde1a2516345891660155867462918e01558631d98325617c37a0a89ff20df58570b183790bdcb8290a427b0bd827a015480320093fd352c5663525123312912139bcb0a39b57671dd9765378c75a37858532dda319613c51e916584b910a43d610c2da8ee583f2c2a26d1e5cc661e558372c2a47960ac15214144271cca1110fec3fa10950d715d90d5609cae62dda31d604c2e260458232c38a812eec3e22ee48d32c488d1074c3ca074581b3a6a181605c34a0f183792b3c66e10f843a2b358130f5a00513bca4e13b580729397f32dc97ef055a27d5f9c6ca1ad8dde38d4e6f38f871e39b50a728c89ae429a3cd5f7c35e2e896a55f6c8a60b18a815f5c96a95357d306485a15eece1e3b657b70f9a1a55ebcafe2bc92455e8c3e60aba1795e5c8a622b819627157930f78bb95e1cb0e850577f3a98b715dec19235e837e5dccb6e3b4576b947a5195d9c64e33d84d55d3c75a5d1c64e22657172db83795c3c41a7da85627d7570b1ec8b715bdca2e8e256ef94d85995b9cb2e22988aa33ea0015b4e3f611c56c322b8a523c156a73a68b71488df1e72a85b67ac520f50e96a2482d20a2858a2a483520b4888a1e48256a322988ae902564b2c6a529521c34a2dc54732de8a1625aa43a8f350a741490a5047c8a622a811e2cb895151bd2063ba926950ec8a622aa40143bcb3287650eb12986b9421cb162a050032cc8a5222a8e4a0ba8add3cdc2e21dea12d0e5e40e0e54f073a683562dc4ef33ee87d1378c43218c84d9351d23a48788b64934bd715385361599f027a69bd20518f052b3c6fa11884660d8a0461f24a7b10c86b91fdc1ce25f8a011e5ca7a23a45033228d26306400b1fd800e17e889a00285fa1fd800e0f7889913dc4f662b993617a978d002c00a2b385022d48aca2aa93368b3a1821e594b12b3c5fa5b1864a3ee88ef23b8ace62f854660d4acf148946d23bd90e60f852e62b47f71d6800d1e5cb9a8f494a91b8c02200d81a9192c7f61928546158992d192d83e155985d13cc09e31788ed003c5fa0028502523800e5b184f2643983e14b856262b8fba64b44f317e800a140948e00396c613c984a148855660d8fba61744f317e800a140948e00396c6151851e1fd8fba62f401b2e78b9a58195f228595e9003c5022d58ac62e68ace2e8840a10e879600387661a386a611e84aa0fd82820e0824205f80da351400f2d58b522e8801a003a57621187cd003c01a1e5864a961800a140948e17e8ef213c800e66198c6148991113cc43a10285022d58aca2e68ace2e88aaa1c2a06e0bc920611f80560cc817e0fd401b006800a1929702961401b1e5864a961814610e840a17e85022d58b522b18b9a2b38ba22aa974e1b887ca2f5869e37883320fd8242481805603690865da84f23b5801a5374de310e840a1408b9a2e882560fd810235146e31e5864a961843a102974e14081461b88d4748180551b8cb9a2b38ba22aa86e20fd81020cc46e30958242378464b1a686e200285025238b562d48aca2b387d23518ef21c0800e661864a63146e31ac800a3cd90d21b84f372b28b521a686b237a843e1028b562e887ca1b88d223cd804e306947211988451b8cb523b58aca2aa86e13cdc00a0c74797002850252385fa600980e1e5852215597fa3ee9821351c00a140948e17e8b562d487d26158aca2b3870200399125bd99851e5d802)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce8baa28789c24b888b281f92fe2928a6641d81f62d289da0e44b3b0b392c60d08afa2ce81be4ad4b3b0e48f7607d90624268bae8f38b3a4bfa54e81f92e190ee10a4bba3172de8a1682fd1024ad549f1b783de2be8a2606da3164dc82ce90ea0be35da0f2058949e0e48b3e2eb909a415864e8c4a4773648dc582fcafa0b381b6289a0be569643b289a10a3b495a634e8d7a2de896a522a32f2eb816690e631706d86de0f7801a0d0a32e8c58d7683c8162527a42b0e482ce651549f2be8a263dd89ea3d08d9208c860652763172be834224e81b6289a3158cbcafa0d0893a06d8a26842a3174ea82ce0e481f6426a3ce674c8d2595493b2898b7a2eb909a07d905624e48db2dea32d1b7c01a3ba8ede2be86de4c596120f793d2674967623696662de8a322eb90a23d8864e8c580de038964633e88fe2558dce2c4a5a21d680aa13648db2e78ede3ba961249c926e0d5896e951a1725918a36038a3163d890a28f3968a29388da90a631760fa40655c617325ba5462e789028a6a15235b88ce8066153306a04685c60bf2de8bae82f9099674ca260b38ede3ba96122bea5b22cf8bae42681f6415864e8c4a33a364a5ad4d2cb3e2eb493b25a81b68c546df1b78b7a67483de0068ede2e993164f4a46628c910254746df67483de0068ede2be8ba64c593d291996660b383421b7a47696c967625b88da951934a59180e224e8f725ac8822547493b49c926e4068f620c6831239a828624e893e23c88b28a6a1522a265b30b38ede2be81b60e48f7607d89ea418909a364a22e2ce864e953a5af929964591dca2628d9676591a46b25b934b232a07e0dd89c51b7c3420f78ede4f482ce00693165a286de4d2839686ec7fe8ec534b3b78eea2898a3659d964625b890280889fe06b8d92547934a2088f763ef864e33e8dce35f9336180c60e13886011b7cede5a283420b3957291a871e88c881e3dc83963d88fe228d983e1b79646037a1b98edc3928c48b3e415a34f426a22d4d2c3420e6839220882ce4d249eb3dd81f6418909a27a60bf07d864e1d6a0be0e761bb1128cfa193a3d9862c1b28ed59d33b78eea584401b3ba8ede0f9801a58448df0b1a4d51d9c25e373401b00683e6237401b26188d20f68eea0f99392006953a0b391fe395946e57fa2021d98b663a6904256383422078396285a54657c47670f98eea0f69392006953a1c795fe88091fe395946e3b38ed237b8e0e34e8d5686e8c1a0a187669358162090947257c911656bc90e282476737b8eea4e495fe47f8e5651b958e207a2321d98f6e3dc95da3308f6291da5ad006c3e600688dd3bcca6629b88b20a18e4f8d389c5237ceea3b7961257aa18a2d9a109006c3e60f68eea3b7898658493922348ede3ba96120068e9a3b48d5635ea12a316835647f8e5651b898657f8e4e1c48e6a19b800e38395ae1f488de30695da81d8cce22d99c9393cede3ba961284a8dee3a68ed286e82863bca4d5234ce320b1a1823b68b6e674401b3ba94e23ba958e3b7961247f8e5651b8b7a261910228a801a28595da57c89028a688d239365af37b8e0e2bb8c1a22c906b3328955393c9861cd95ad234c9021fd8a4e2c488d20b0911e393906a13b47672de8afa28a8bae426909e07d8cc282893825ac9581044c76604465ab06ba3b5969c16209b65a3317a0ed967c35619d651714d9d1d4d5c71a1c893551e5c0a61e550174058fad237e0b694588dd966ca8288ea149962c2da204839d961c76613465770ab838564dc80a56657c715197c5637d93606298dd61dc46261d657310584121f0656b35f864616a656723d8a1224d634720894e188ac2ae954589b2daa22a80d55af0488cfa91b865262655a302f8055565d59656b95a10ade346271411304482b60c965636a3823553fd4fe06d92b194adff6260651f03481e5278ca122785ce72e19ce5946c8ca59265132ae8b7184ec72284e64f735f81a627260a322d8aef2bb8b82299589359298920aca0a193ac12623f64bb15e99b591ec51a8a8603b31788dd1d3c2ea049874e80e534706c9345918ce2e3838c194d1c1b64d1645b34d898190fca1a2676433184823190ae0462dc641f7e789966fa640f0a183818e3ca2e25aa38d469c3ea46964032c3a149892cb1e24089513c0c8aa3c04ef33a6835619b8ef126ae24a26a63eb22c9821803cb0e92ea00d8f4c9022c7a3ea645621b07da21956bc8b656b63bb2e5896a06d8a1a64483922a690363db607781d833903dc96a03d637b5d580b63e657431f497421f3634f2da83818c7c1926b757d319197d18c6c122257630f2db8381663e23a6638a818b3cca2135577f3048c0a22b977d8b2c4c637484d989fc02206a626f22d9c8987fc13e86dc0be07961b31d69cd9869c3ee226617f00d835287f617b93d86b984cc13e07960a30278381674ca8a82899d28de611365c8106136606f0b19129803cb0e852a23a608600305785157fecd221445ff3102841216549af1d084d9) (ReplayFast.packedGroup 6 0xe281b206d91ae29e95018e2c64e8e244272bf838a2e983f60d5801a4c4969a10992662df926a55b951a61081f64268bae2e38a26590a17259c56832df8b765a0614b2c5a14929aca6a62688b22d68b66274974235fa075269c2ce42b8f464288f6242681f6269831929ecb9e25ba5468d1a3d68548cde35b8e7631989c1109c82a1cc842629e63473a88d9e8d163d7010804e22a81e6280615b41581f606d8a9f0e7839a2a7a1598e7c2ce0e7638b1d8888d8d1cb9e25ba512885632f06ca431895c09e8956317026a4b98c4c8160e7629310c86b589ec73613655232089521362cd8a1696207294a3e587ac61608c61bb8f886b5862dfca7b1852a7cc606f8a499692c6c4162c6596b2dd8a655f6c96e2814bef2e7896e951a01a35b8d5a8544acf28981b68e74a7b19b87c210483561f28e9e2b38bee01397da8148e3629e4acf19b86fa0d587ca2b384661ae86b68118c5a0dda0f14bdc1be4bd592f26e89fd626c2860dda3d629a589340890c1555ca268c4549b0a899692cec73281b49a764b8311260d89a0e0474f0d0a1891b7c96e8dc401b1b7801a3ba8afa395898251b91fe4b6874e3a683568428ed257a8d3a35e8d6a3558b7a28c948e2eb8166427904e269896625a8b3e57c474f3ba801a26092da47f8e5651b86de2ce95f232495ea28c874d324cd7625ba01a951a10a8aa90411d3ceea2608b3a57c958e00692da395946e0e28ba60fd86de2be95ea2de8bae426909e07d8cc288c953a1d38b662db8c9252695da57a8eda37b989282895fd526c34289ea5aa5384c932d991fe35a89a395190411d3cafa2de8bae427904e3b48ece34e8d7a37b948e05989a222c964a57f98528e282861d395d92ceceea260958e0d0801a4b686de2be8a2606d893a57a8d76842a0f20dd8b3a8d183992cec1f6276909a23da3ce576a07e57f49db3dd81f6418909a93889e5260c6de00689da3a6835684aa10a3b4867634e8d6a355898245392ee3838c1a32492fa445890e2ce8a2a28292e23328dca220a08a1f34b3b3a6a10a3b48d3a32492fa4bb8b7a84a8dee2be8bae427904e33095562598b39324d2ee2dea12a37b8afa25a8a162eb909e4138cc22cec9a6058a4d60a18c9223492fd260c6de2768e9a3b48d5635a8d7a34e835619da10a0f78afa2608b9e5b08b3a4ea933e2de8a320598bae427904e26989662cf4b3b2e796c23a68ed23558d6a35e835619da10a84a8b3a28c8a365888b3e2d6949a53dc64e929549b2e7835619d911681d8dde1f44b3f2e794992cec2ce2e78e9a3b48d7a34e8afa2ce8b7a2eb909a42781f641395562d689662cf89a605994792cec2ce2e78e9a3b48d7a84295562d68b3a53d8b3f0d581b281da57e0e74b3b3a6a10a2be81f64268bae2cfa3162ce55572e796c23a68ed23558d6a0d58676526e5468544b4b66b9099260c6de2768e9a3b48d7a34ea10a0f78afa26093aa4cf93ae2de8a3225aa32d260c6de2768e9a3b48d7a34ea10a84a83562be8982594949a2de8a320598bae426909e07d904e19389a62d1a1ea1ff87ca1a5888d260c6de276a12a3a6a10a3b48d56260801a5558b49260c3563a68b5a2d389827fd815e82fe4d61a887d1555c1b628982ce1b789da3a68ed234ea12a0d58afa2de896a2eb909a42781f6413839e26987fe05887ca1a8a4d52d2ce9a3b48d7a0d5a10a52594f606d8a260b3838a18381f22d298420e7a1ba5554b4b07d909a8f396561938a4e5e38b71276c6de00689da2d2914e45292fa2e7a54e0068b4a27692fa452914e1b7a0be2d9a54688160bf0068b4a4bb8b7a0f7927a27692fa452914e1b78ed23b38d6a355a0be28a92e238391163068cca1938dc982fe0be4b14b4b27686de0f78b4a4dc91da47795aa2e7a43a953cd76842896e8068b5e2dba54d90ec2ce2be95a62de8a322eb909a07d949e54aa3b21ff839e674c1b2532549f61094c92d2c9da1b783de0068afa0d0949e2d78b522d98b6e2d28d763b68dee83c816206881a60dda5ae0b3a43a2ea8a3627088b28aa99d22978a6623a907607d839206b81b289e9501674d6a2674a5468b1921a81f924996bcd764eb915a455a01a953e5468aaa2c590ecb6e2d98b522d7834290e81b25408d765a8a01a951a2aa46ba2c590ec2ce35d8e920e48f7607d8f42426823208ba3ce18180e267496a28068dc6373a2aa140919e18391ad674d62a81f96692d2d49e2d98b4a28c8a3659493aa48e9236588a54667490425258d6a8fb86423734b4b90e81b24d383422d2a23287a87fe8ec94bd90ec3422be8b3a4ea8b7a2eba42b42681f66514b3b2be82ce2ce8391527e10a3b48d7a5278a3228d93aa5259622674d9d28c5c1b253d59d30b383420e48f763ef864e33e8dca36494f6180c822180549f0d099d206c949e88c94be651a1ba87a59d30d0a42a527e10a2d2cafa2cec1f64268bae8f38b7a67449db1b783de0068afa2e5949e4b1927a0d082ce90e8e8a2d9a3164bb8d763b68dee83c8376)) (q (ReplayFast.packedGroup 6 0x458a260c08ee62898b3248f924288296750c0c3de57c41170a9934e0458a928f3966a23ca51a59d830258a4a930a981164d3909a07d8a9288c8cde5564a93109811656a49ef56a880a57c41170a983de4d3842606d89ee23c81168f395b22a4870218089ea364962e33c8d7636e49ef06d82a60f7934e045a3ce27b8a921c086022a5a51a2b3d5fe3b996892a5d6463b995d92a4c80a2a195fd27bc1168f3934e1098a8656c47030e7839a2a59349045c2a60f7909a07da15a045874e20294e1045d09a85687fe42b8f46428901a07d81b64d382a62cc83de10989ee0ba8e4a1d598861c0870a8758e7a32a86a20cc869e03780c60028ace08b90022a58162871858a045993655d49ef649958d27acf7627a90622a489ed4d3c2a6109801a57193be289934d4efc01a59c534f00683de4ef934e426a3ce180a171527d60e3b996994d3c1b60d0934e0e653bf856934f202960d476c3060a9515725ba0228f58e02448c03e01281e52e3c35661b480364988012d0cb6a5fb4b132ca9121276cae665a42f72ba82f5269cd3680048cb2caa4151f1ca222d0474b288a3391b7ca1287b439301a87c50c0cb7e2e342c307f99450a9c38a2e981fe0fd842600682a60b093ce45691564ef8ae60c08c924d393ae4e789da65143030a982c24ef8b762b99156456801a4f3838a2e981fe0fd83021d28b8e289939e4eb8b2a33c896e95188ca8f991250c0c42690a42c30a989a60068afe0b0a10a35d8b663b68dee90288b25ee96862c4a0ca65a42c32bf82a6269838a2e981fe0fd83920b08b2a33ca12650e86de3db81f6330909a1d28a26476896e951a022232a0e244980be86d88ce011804a30683022958e4287e51db33c8b2a59a876281ba1211b7c74e88c94bd0b0c2a626983420e28ba607f83f6213801a2e5969a5a196823a38a4a2c48f6e3dd81f640d8fbe42689661d28a2659ca0221b781ae36482c25464b131d395190e4cafe07f801a0e291da527896e95188ca0e481f6426874a28d921e48687622c4474b8f38bae2df96890e4e5460b383421d3a2320e481ae2808aae22a91ae52fa1361d2549f2bfa38a07d949e4268b7e626a22d0a9c01a0a98a864f342a7269838a2e981fe0fd801a2bf82a65f6a28a499926a5908c9289389da59c42a70b3a31291a9266893a0120a957db0068a86476549f59189da59d51db5a696422df8a3644095193c0c7768484b1384da305232c96e3568d9e8a689ca5f689128ca46032bd89d90b0c60293d93350a9c8ca0b0a07e2c4a2720a182a63c0a4720c449db28d81b627649a7109801a57189a647695994d3cb2a8428d762d78b522d98b6e3b6934e385a2c5476cb2a47691de0e28ba607f83f633ca31284995b254a949e8f38a2690195a9527d09a07d949d269c4262699371674e30e3b349a70b3842600695c647691de269a28a32495b285d95a9269c0e228d8afe10995ca2df8b8e67489a5901c96e95186de4498d9e8f9c8ce3068776390a1218f8cd765ee638b1d383420b383928d1c1b6540604f2aba04d8c4cb1633c88ca2538ad21dd8e818a2cd768a2624f89396718b4daf23a98de61af624f06d83420e482ce4f361d306d81b253e61772dd9119109e10e10961735a1a51a5904bef21187c923cc2b285d48130aba4d5109c4260f783da00688f249b92724c5969a2fb96762048cde55c481328981b658482da204839e851909a8f3968a94696462bd89db23d89d9555cd7e27348f310983de0f6801a2df8ee658392064b691fe2fb95f223c82da54e8cdf392a3552fbc35625ba3462fb8b3e3378c6687448f32cc81b6289911a576a51a33c95fe8f3909a42b81f64158f46555a2d236488f2372895e181a0a9851ca268565b4f35f89c96c5c35694f511b28981b62bd8b8e23d909a2769056446589b2e38a2658a534f3318e463a0888637352bf1569b4d334ccd23a04b4b81d87cd29adb160869c8d109c4263b9a10e0e28ba621383f606588de5a293d249b8af22dd82ce2d296765478a6a20581be89390753bcc1be8c44a6b9358286003835629a442710983e64e4801a0f9a10e583819693582be23782ce2bf961257f91fe2df8b4a57c94e206f8ef21cf8e4a84895da0ad8a1e23d89668f3a3222794ef353888de57fa10e584a4d60d5838a54e8846209839e3db8cc23bc989a3ad8eb22d9897625c9f925d08d7e1434b4b065a4d60af88de5e5835685ca14529ecb4a8f344270e28ba60fd8356006a10e10993ce1d88a8649e93d24d393be4558b7e2b98a7a4eb8a262eb909a07da15a61087fe8ec935d109c38a2e983f6901838a2e983f684384262a192be4c5968a2dda3894afca861d88afe0b383560e28b7e8e2914a4bf92be4ad8a7a20992fa06f839e3db81f6330909a2eb8a1e4b88cf28488b2a81bce762b48dee81b638b2a187622bf82ce0d5838a8f8a38a1ff88820e78f6e07d8cc24268bae2e38a268f9896e29e924a6268b198f9d62a33ca1223738dca3918d5a36963e3) (ReplayFast.packedGroup 6 0x73c9cfe14f9cf9600d802603c562945580374c852e75f57ff320a3515fec0928e453bf3898e7548dcc2e31d892e32d90c23e1a311442ccba92180ed441e56e32e50cb0b1994d100c4024329106154852674751076ce85226cc50cb1009d126cd853a7514bdf6248cbd139cc06363440310084e691a85224ef44e71009d1273c85467474403146910a0268c6206a835210084e6749985683b44e7146809a06a835213986b20de44e71009d3a146809a06a813e7099d12442a1c686e84e6745869a1a39cd26539d1a29892fe183820e68e84b274b8e7639a9505139dd3a30f97f65fe814a0d48c621468dd61398d8e3468b71139d7f65fe83523188eaa0de9ff61a990427468c72333a0ea74b9106432a03d100c51a02681aa4428c62871a1ba48d82c61a686b21a9a446752840214898025ff9d5674f9d427fd878e3468d8e3a6a16e2268e6221a9585100c89e1008c621469d46602980e7589d5a7619ff63758c3e3468d8e3aa8e9a85b90422268c7221c8e6283a958643f84e62f75237146809a48d81a9752dd4a1489d7148dc3520de510b442923674c852275f5237155852a747510b7449d4e14f9d453d6ca6201f91091d2e4e293d92ee3b89666944943248e92362e6a0262ee96224ea80e20b3a51a81795a63d683568c2a12a07d90563558c5a1d296522ec8b3e2a9897e3b896660d58e9a90ba512213833a5d0642f90b92ee94e95a63ba965a2eea51a4ea653b3b8a43a599651b94494323ba990659680e2809962190bcee2599a51250ca42e5de65133ba965a93fc3d286a64f73ba8bbe59664e33ba965990bc01a0fa96592a7d05a3db8a9d8f9cb2a3928752847503340c83f988cc0e2288822d21dc2ee2b7471b202871a21da2318cde5a6267632f04fa43587dce928a948d338c82c62a2a1822348eda26fa30d84bc2ae95d8326021810290b611b389a1496a3ccfe92e593f64f9a8e8cb60d31d38a328cd593f205993d1e7c356834a3090cac3c68f9418b0dd85a905fe1f61e7410b2ada11903ecb3205f818a0ca80fa042829e0b7a12d0cac32a0cd64bf3768b7192ecb2a25746fb105840e1be51f330a91f1929cbd211664737ae9e561769cb1646c3c66466353115a56e32c5ed72b48aae8d45a837b5892a6a05e0f24a9e0d91add12751852e73d643b35ea30990cca2a8f362fb069a0f10b9c2e68be63238208d226a8851186bce1e8b0475f0f7875d1f5c41610487d5618c2ae61861073018689825e09605d584f24a816d530c54276654bb53093da20794b920dc83684157070389905278c9e22bd8b7a8c8488b222a45e6139e71222ddc677f852a769475f0ba875e86b97062ac888990be03683f642b20b88321a25fc339a8e627f06423367a3715b7c3ae5b748c30188c2624a8a62230989232e41d30f281d2637641720b83ce224427b0af8279902c4325f9a3262f899691e7ce8e1f8879d8c8e3222eb640735e97b98e6cb22846c3d283958e70f7a22a8e698e6060a1198f9c2e28e6c2ae1dba12d0c5c2d61c783157ffcac22a99ffd754e01a8a6a546748cd6e3064e233888c4a39d461f1878fca3e8a58140acc3e40a5d0731488e9537c98a24988bd40aca623be902a37f510b3758276442479b3439d6e1e1879a7474d0f1e1878e74844ff34384fd536cd7e27454d753794da5428ee253554db3b98ede53654df545950e3ba94dd03fc0fe10a5c2b70a9d5292f9c3170adc2a17485f67415c2b70a85c6708638b4f38ede4f45f6b4c28ede4c55f5f7da9f5e15a853e6d0633b09d82958cacc4201e84298c4cc2e10a59471b49945866c3e686697b58a2c71690b439f0b6839d861cb06861624f2de8a3288b620b02f911187ec2be067838141ed07a0bd42b30ac83de86361f309d829187bc90625661c7013803206a61bb012802e06a6177319a30185cc03a01181ed81bc152145600393f823165ac4da13280c611c5947836a0fa3f58bd2199592765d8e6267b589b25ba4f509ec37609e586f02c805e08080e9215cc2232088554efdcfa1479d1d4afd3be4af57ef0f3834a61557db34c85115a0ce1e8e655b32e8834a8814ceb3918e423068e0233a491327f8a0624481e5556c13205c54bf02e85c211553bf4ef94be151854a6fc54bf4ef9bbe157a5394efc562159854e6ea52bf4ef92be6d1856a94e52bf15592bd4efddd66d7855277f534f34c85094d2e30e3b4523f28ca3366104703426870147cc92a22f51571e9a01534dc7765d14bf31dea55d2d2cd361434a933a68b4923ce1ba1af439b0d58186069a4210c0c34220283990a9c11607f801a0e282a60c08a9223c896e3248d769518bf200b8c0e80688ea4558ed92a4c2a600681160c08cde04582a60f78426563801a2a483022cc953a88c8f6e33091f22a5a51a33c8ace449a0e222c832287c89d947cca368f38a862b343030f783012a4c2a60f7909a07d91f22a44c935a88c9147cc74e5384a9310982a60f7958d0c0d1ee47c8c9252741174d382a6))) (q (q (ReplayFast.packedGroup 6 0xb8c2e20f582ae0f7877a1e0805230486ce1a283261ad84a222642e30f5920e897883e490804e01091360e5916e0b899190e5d1ea28988a60d082da207839659291e10f5c83e481920e897875e33791be44c924228987fe1de8032014804e01096e646e860245883d674c8f351d7c75e4704a8f2de896a2898b920d081b62a7893a2a39035483c83e483920545ec8a600c8052013804245ea54a619520f1de97a146ac3422e0914e451c2ce8ee483f897883d299d04a41d899a3ac8a6520fc83e4975047901870120fd146464883e3b9880a0d090468a383960b691c243b927120fc83e456514720f832a456483f229883e4518afe3b992728a3a54a483a3ce4288f6246a9852609a28a37b91c2392a20e8778d4546ac34a00c804e0a18e1e0de83823b683ca90d514720fa39a49750474908a1e483943a4854a9b411a56520fd19220f8ee6490a25e2a6943a4848a22284913e5e592292a6c83e3b99242897a0de3dd90623db83423a38306213804e0108a9a48a979607a913e0fd81b670b4a9b2e4896a2e290362a689e606f91a920fd19283781f6426834220282ce490884e229883e451a54a5eb925e6cc88a6952923287d922548cc1165e588a6952a1f64bf4117490804e01081fe28981b604581ea70b51470c1924201380424958afe6cc92325e581ea45181b67285b332859b31728d25607f8a260fd9c2d20fd27246480420138b2243c81ea2029242213878245381b6876883e470876a1c59ca18a3c8a6493a54a49c52472299256952924589fc8a622b89c1881cb9a0d5a205888cb9a5b0591b07b9919600d80261561f74838395878cb5e2d48add872cd2246660038008bad85bd51220195bd527c01a4fb4fb73ed949e5a4614b71b8e6a7174fb73ed96123b79605749c2ce7495f4f7c38e627d3612f3b7925d6f7dbde39a9c117c5ce6a7c5598735c9985817c88e226824a7fdc3ae86d5d8704fa27e4445d7b23d88b625aa56687289e575cc3ce5d35d576419511752c75a226503b1d697b53bfca1223d8a4a2e088b63bf9082413903a75559075468ede54743ff0ff8c8642e54af35f8dc5528c4c68ff84d9524ce0e87d533f39287524cf548b3928cf61d48e8151fc3ca88842bb0aea1194f5c76a135533f2c896b9468c2e264647031c091a28099491468d1a2395870252b933e0c193d651fa0564cd53d74cf94ae4688702752a05652883d275c93d603882ce641a05e5228f5e843a12a330874a37ba0a175cc7020fa92952c0c0e22c082ce8bb8e6a74a5d5795980de8cd533f4cf8bba1c054af86a8701468d1a252b5d4b1c08ef65235d2b06d8a2223d82ce8a3a185731e01286145cb73185b61729ecd731dcc616c9c6d749cb06038a2ed52ac40e10284c9468e25e1c0519f0eb81f124fcad2390a29d1c0dd2624f83de1c0493f74a94a91c0dd2624f919e468a12d180c1b6180a1461c05d433918cc63a05d3f3918e4274e54ab749a3de52a948e0f78d3574ecdce8eb8dc974cc64e8d5a30633d8e461ac996974bc3e62265d2774994aa8f7948e2a1933634d5d277499d2b523919e468a1e224fa16d749c84e749893e5d15d27234933548fcb7a48f51f301a91f1746cb163a05cd778d9c821769e71734c8b61b7583702988e152ce18e9258849525c0960de493f1cd9cd22ee893d51fd47e52b4d4b2648d4924fc76a24f94ae1d6948e51fcee252c493f734871263fa02652b983651f933e52894920b58bbe4a5a2b686180e25258f5e3d988b628b8cc24118aee397893d734c75a1daa1e252354ab52c8ee652a5b332de8bad68ec0b224a80ea9218cbd1b0daf23a98de61b0594f3ce8fa9603c91207c539b2808da51bfd80e1bf8d3a6155107314a3013eccc8202e85da8d446ff3ec86fe14a853e7519d6212884a611d9a4275e9d0a32080b675d892e21590be433a0da3c6845a1b49d5a1a69cd6425c30a01880ed3ecc6fe14a853e6038d3a615849e7514f570278fb28a84f1f425a0e93bec07e3be46ff6039cf21bf9a3a1289b311bfcf56746980e73c86fe2478f1e74e86b21a79cd27479d16018830a1558276744847674080b674c4f576039cf21279b313c7d80e73c8f1e74084766cc4f1f30c980e73c86fe24780b64419cd2018830a03b8f1e4229d1e1559d121299d2e3998f55465c276651510730c980e73c86fe247869a7479d1615586d274484a674b8e66320910688d46ff6039cf26539a3a6cc84a611d849e74b9d027468c2232091967498c6e02a88ea2979d3e74e8e661bf869a7479d163b086d237f8fd643fe0da43f46ff02a8c6e74f9d3a39988ea1bf9cd2852830a4e6892e74a5d3f02a8c6e23a8a5e1e5869e7349d16018830a09da33a6518f49465db326039cf21299d2e11d9d02320994e68e80b61279d1a01a892a747919674e86b21a79cd2745830a09d9d3303b99463c4519724a8c223998ec22308cba73490c21a690964659d156cdc0b688d594f6539b337448556747594f60384a273c5857) (ReplayFast.packedGroup 6 0x484c996670520f26499cd482ca4e2dc51e3010804e07951df2baa1a1474c152947481357395d2006940d0f8d63e3b99631094c2520eb8f3622096de210884647483e20fd8bb22ab8ab22ad988619b8706947813e054815681a89fe328847681186ba316863a0f543e30eb8882211884219b83ae220884221191de0f888128758fb51d2c74a59851df0d58e9a8c2a08a1f451d322083ae58948130eb8882123881221088462ec8ab22ad866e12e8705204c3ae09496de2208db636c91d264791de2d98b6a21083f620499fe5d051df0eb888209483f636c96de244813e2048841474c96e244813e27251cf57588b657e51cb00e804607951c33e1806610751bf1ed970946ed88e6ec51ab53f81b24bd51870f38f3537ccdf2828517b24a9aed40ac07e40a517720094b9256c082256510f017910d0c5cb0a0c551730549ff53d6cc3e3d6438f2c1838d45bc82e937516b30d94dd012c04e01250ef01390ed231cc4623144fb14a84f91decb7a1de42e70f182e5458c23e87f497b25ea4213becc3e3be4f3722b8f353bfc2fe3bf4b432d68b41454c15e9164b4b0578b49453c612183948d18cc63266046fb1bea0c144ecb0a84e43cb008a111099c3ca0994bd71588bd5429cb7a4295133234a2b1446ca525df404b012a17d43bc04a8e8419b066a5693cde3d60424eff0419875231c0822314ef306483ca0e14c0b3918c96957417f208817d2ffd2be2dfc5aa1c04a9f92b841d27ac30a03b49e304da095256cc4684f83f924ec83a75c884920fc09e13c89be932a39113ec5b604e84f91d7dde23979de919ac66a79985d2715466b17185c27334657156865617185c26c746576dc85d26c142db6da9bc217d9b0d0acde427d485f6725411f0479d0e16e9d01047c5c616b9d35046c11a8cc410b0b682b2195810a04746573bd925d0e3ca228bf42db481810a44c82b1042c656042811790e8701042c1160b68656042838a0ac924201380420e381ea0e3851a1d78032013a10e06a866a48a475f0e38032013851a26181aa5b0a4d2006913e06d8a1a5ea466b006a4d10e3e19a48142db1958e9a8818f360ac41178888655042c116477838e497919204291920b683d280192050b6c2b2464835e0b691310e3c38e464460385086b22a0438f04591de0ac8ede2e889e90acc2b289792690b6cb9a22b8a525a942b3497926a4908c0a2ff86020ac82da48e8656369838e0f2a0f50e3cbfe01084720f28b7a285943a4878af646c8c0a01389e22eb909a41597d606b85ea17d9c2a740864614342db464924249a86020ac875e0e39206180926a50e920a490923a48791c22de8af60b6866a2eb438f0e38afe0b3920648e9b3219ad09a07d8ef246c438f0fc90ee45642b3180926a0459242453866a20f92724648b7e28991de48e91b20fc838e851909a893a3ce45682b2493438f20991c2849921e2bd911a0e3893920fc04201381ea453811649088a69528a2650e883e06d9cca5ea96c247391d222d91c920fceaa229917645a917a45c88b667196c119ac66a1958ba25b083f11d1cb2a256466b195804e010882e0f381ee92746031809796453460349a865619a860210987464644603490874620f80425e5804e07a8bfe5dd900211c9c223028da670c91b228985f2464860250e921d27ad6c249c483f06d8a9d1d1c65622b8a525f798120fc466b456926a19588ae294866a5f783f21d8a41519ac0425e5804e07a924200c943a04a866a46481b668680e2487466b1958426464465704591dd0fcd2063b992710b8c2ce06d8a2627aa3b5045c1160b89269045c66a3bd925e045913a0e2866a1e09242302804e0108afa006811e0fc85121c0865607e915206f84e2709465719a924219596a248e46570d0893a6cc914e426a21a92443f391f864220f977a3a2889648e914e1ff8a8d047cede49c411744e866a490811604787465e8914d047c3f22be83de229964a2e4924e470914e38f82da5e5811e195923a3bf921d0fcd7920fc913d045c66a5e4925e44e88a6592834219a92422be893a04587fe94b41174908a260e2a146426a3ce045922544ed13a464515f1d6a1a5450e12e49c513b75c8669343deb679f854676b4a9f06e915d19acd0e2a7866a4974d0f4818d0e4878bbe2e6878222988ae294913a5a889c686a836e5df513b44e8bba456513b0b8924293f91421c8913a284916144ed13a74a9175458d14e23d881e464514323d922e4509186284881d44dcd7a1c051333b892712a2c2c62a2503706694d9343d2060b88d0e3cdceea4974d0f51b92512a7c2e251b483f22988ae069955519ac8a622a8b1e19a481f0d082ce64442e320782e2897883e2a79241337ce1e8c14c1375b8d0e7574a9f481915a4978a261e08c0a3048a86493a3ce42681f62a78ea656c91920d099e92a7d25e2a1924e07f97ba3878ece34e8e8a35d923a46a94724648162939481f453875e20f92051decb8a2e092451d7c7625ed43d71c083975c39f5d)) (q (ReplayFast.packedGroup 6 0x1868f82836859e1cbcc8252f424f01e80b2636802e05e817262d841a09397f60c8872e1868f96422859602195a28b5840e24780ea61a472f05c98b612d802d167c49261a424f093823e16542d3024a5a103acc2e0b440b300b817213098b500bc0b200b98aa05c84ba62d40b363698d203a96be019861a3e5908a00b98aa05e817262d821e5c8858e638885602c40eb5af80661868f923c6802e62a817262d98d224b80ea02d80b3121986900bd6be019817262d861a3e08f96836908a634802e63a80f261a84966368c2e24b97a500bd6be6348226019861a3e18fc63e5908a3e490723c6817a146969e291802e636892e02c8cbe3ba862d00bd6be6348226019861a3e48f1a2938c8a1678f2e103802e61a80b603a891e2499d06632459f5af98d2019861a3e4902e181817a1068a4e2ae8aa6638859e45a98ca314809e23a81a661c42d33208cb503cc5c636540b3089806630b892e02c8cb632f8a3e03a80f22908c7631f8c7a2c2896a0b48aa241789f1186c17a146841d05ec72e1868dee05e817262d8dd22d78ece2af8aa63ed84ba39c472f1868dee05e817262d8b622d78aa6221887a63087ce3b3a0e662e8eb62958a5a1cc87621a298b21e190f5186c17a05c98b630e8b5e2d8817262d98f21cb86961f498ba05e8a562948a4e2ae8abe2a98dd26348db636b98da1c0855e5c884f2632894e248861a4438d7686e8f7a1218ca5443ca9658d95ce1f79591374caa62ec4c3b22197f51cbc70252e98b9186c25e5fd417b62a98ba151870105cc41a05e986a10398ba44398aa219854605c8c9630e8f8e3e18ff23f1872e1868dd25e085d263a94de3cbca562948c4a8ea4dd362e98aa2198a4e37486ce12687265af83060c297c25fd837616593351cbd7f662a8f2e5e080d262e88661cb4f2f083849a5af472f325847212686ce5af8726086830a1cb972130ed10e62a98ba151841e1088f2e30e98e105cd10e62a98ba151841a05c94df166870105ccf2e05c97f53cbca4e020807263284f25c8417305e986a53796be031910e62a98ba15198da30b84223e48f2e1038a522938a5a53f809296884f201598d2261972204b822205c54ff53796be44398aa62e8546636841a63294fe165870153fc17a61a80c644398aa62e854630b84223e38ff202182560dd97c253f891e04a830613a54ff44398aa62e854630b84223e4902e05e986a1038a5629497c63be98ea63c8ca28eb54df443871210680de136510f44398ea62e8dae52e925718e8701443c17a61a848a12396be636806630b8c7653f4c4324b98d102cc0b208380e91cbc3765f04663167870113ace6a21c872d05ec66229384ea3e48f1a05e8c4630e8c4230b98ca63898f263684f295097225af807202d963203a80e6247830a1e597c105ec66205e910e09497f5443c4ea53786d262c8a561b38a5a1a298ba1e08f8e403910d05ec4ea53786d262c8a561b38a5a1a298ba1e08f8e403817a443d8aa21985461fa417b44384ea05e98ca0209555443d78202e910e5c896be4958212634525749595f9537d8ba5fd910e5c884ea3e38ff23e0a0da21a87260dd97c2537830a5af95a25e080ba88d844e63685c212f98a9443c4ea3e38ff262e962663c910e1b3886a3988729443d10e19884ea3e0a0da3e398ba1068a5a295855e56c98b21a2878240396a5589c41a19884ea3e0a0da44398ba15795b262c816258956a721a87e9589cb621a8838156cc6d256c97c20588b62293837e0ab962616598aa2199335589c2525e080ba12fa23663655b30588b62903510f13a817a63280823e48f1a19896be02d963203a96be24998d105ecf964228f923c68f2e1988a4e56c972201c910e62e855e58996be02d963203a891e238898605e5627293a5426368c82589963f2478cb5589cb5a293962558cc20258c510f198809202996be5f080b60c29256443963308697825fd825262a56270ad88e156ccf964228f923c68a4e02795b2636a54274196be247806602d89ea57ecbc25f055b3293809e3208cb632c891e399a35a63c44eb56c8a4e13a466329386623e78f8657e84eb3118c3a63298e213c972213a855e62e55fb1988f9e3e195b310a807a01c97c25c88bc30dd97f5198d8c21b58a4e198a0fa3e095b288d845a6368bc210a808201998ca95096bd56cca4e00080b610aa3125af8c46636a542632466362e98c21b58abe1c48ac2112870a2d88b5e2958a5a1f3868a62c87861978662004a4a5568c0862948a5a04f95a1555c4be6368c2e32094ff8c48f964229ab1537c7122c654db52e985a14f982d52ec56214b98e1503d7ce0c296d54bdcaa66765257019830a5aa8429405cc869608d9b4058d99491d1963c45243277a5823ea8f3a07152331489bf148bd22e48c9b7614f9ba948cc56a1509e7148bdbbe7a1853a7ca5227489854a156852676d52274899b5e1479b95489c52a1539b412a7cc76019892e2a752171d295e905dd0be430a0da37ea2360008175) (ReplayFast.packedGroup 5 0x523855663884f263282921f897c22d88b5e55d8efa1c9c7d21a798f1167ccaa62d97c22b08aa65af8332093830a31093750a4c66662e80b262a802e60b8292638855616797c20a498e202c98aa62e855600b982e1a398b21aa98f21c0878600b887a60b42935f0878600b982e29384f263282921a386aa62c8f5a63c429300b982e19998ba02c98aa2af8ac262d88661c9869e62c829212c847e636986a1c186d254d8e1e39a95310a4d7c200b982e1c9869e62c8276199878662e80b262a98b62198a4e13c98ca01f8ac22a996be0cc830a4e38e1e0a4938a3d28e6a46598da12098691c9d8ba02c98aa62d88661e18a4e13c98ca19997c22b08aa663c89f22988c3e4e087ee0cc46675f0802e60b8b5e2938ac22a9884e1d698b6199869e63c89ea27c87266328a6230f87ee0cc8ece4ee47ef1e180b262a802e60b840a56884b211f9782636986a399872e43f8dfd1c9c02e60b869e63c878662e80b262a8a562938a5a4a484f226198e21558c3235490da4378fee40387ee1e0868a1b3872527cd8f262d878602c98aa00b982e1028b5e2938abe2a9830a5af97f656882565e089f263284f29508ed66368e7e6348e66085930d27cd8f202c98aa00b982e10287860c296be56897825fd82562938a624bf821663449eb63c88c33ad98b9199d7c262c86661d698b6213878602c98aa00b982e102830a5af95a211f84b25e0986a63686d21cb8fa63fc8e6a1ca46675f098b209d875a62d884e230986a1b487263f98fea836a0fa3d3866687c8bd20008459230d8b25f0875a62d80b262a802e60b847e12096be636806287c8f0a3fd84e921eca4e3d698ca06992911e1c0b262a98ba5c8855200b982e186c4321c0459f62d886610c948d0cdcac22a983320dd8335093caba2a9895d05ec16205c40b302c96be00b982e05e86b25f0806211d849e129986a62d98da02d8c8209398ca24a89ea3c4a0da11686d21a798b1093c0b600b982e1ac97c20188a4e82b891e1a789ea49198b105ec0b200b982e2938aba2a998f205e847612784a661a98b66368c26399824e257a0ad093d8da32096be02d802e60b98ca24a8cba42fa0da11686d21a698b105ec02e60b817a12798b505ec0b25af97c2018802e60b8a4e0c28476129986a63680b63208c2639988c2632a0ae247910905ccb620e040b300b84a260b402f05c98b600b84b602c97c205e841a2f0859502cc02e05c98b612d817262d802e093978201e80b263698aa))))) (q (q (ReplayFast.packedGroup 3 0x21987e61f798b61a386aa1f498f23b098e216484f25208a62632459f0a486665f0878662e80b262a802e60b8b622d78a4e10c948e15587e263884f2632859e1a386aa1f498f22989581167d8ba0a4866600b982e10c948e1f897c22d88b5e2b08aa662d859e63684b25af83320c288c21c99361167c78629380b262a98ba199802e60b8432523855663884f2632840a30a859e568847e5e0986a320872e3eb908a58f80b262a802e60b840a1e195a25e0847e61a872e3e7902229398ba1998432523855663884f263287ee24898d11fbc78629380b262a98ba199802e60b8432) (ReplayFast.packedGroup 1 0x48347271b9a0cd199c6d2167cc861144293111870102ccec25b5402f00b8bc21e1402f1e198ba02c98aa00b982e2d88b5e29397c20a4859e)) (ReplayFast.packedGroup 0 0x1fbca4e2ae8aa6968a03a024895d1e1c98e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114340),(3,114368),(5,22181617672),(6,21640823327),(7,7154040715702963204),(11,55399466),(18,42017419),(22,13215362743867),(44,7433265167522312),(58,24753123380773),(60,20218437193225),(61,7516303142908893722),(62,2300120915566213276301),(63,3912342493732356),(66,105667),(68,42021509),(69,66418220),(70,17131724417169),(71,8385585190298159),(83,11084677324422),(91,1804118820294498826),(92,55388300),(93,3331531494877115980298),(94,55388173),(95,5174534479501606426),(98,8315629703611029),(102,27560069265),(115,3735817411837107844),(116,26080788113),(124,27690344591),(125,211743),(147,31193928328),(148,25682068111),(153,6837884598166158),(158,6838846670842509),(160,12252775786643),(164,60115500),(167,6836921314907270),(169,7223873149877777),(170,33482707632),(172,2199420146695682416687),(173,7473201540044932),(174,65383065),(176,10075532649312273),(178,7507624615810182),(180,16315023723145),(182,2198338929291841003020),(184,3876957330354705),(185,27824829063),(187,6836922120737924),(188,24602290323),(189,23376050819604),(192,19662509981198),(195,19248976242696),(197,19257708261908),(199,31854777994),(201,12665898739848),(202,65355417),(205,14524545833608),(206,15283954734730),(214,23932512403),(216,6838640511356036),(227,2784586084132881),(228,1804823127164985353),(229,16240656586797),(230,14113043211405),(231,19662106279438),(232,8309017435985421),(236,32936921749),(237,11016497343630),(238,50687647),(239,4902734380209545740),(240,25146769038),(242,4185826495343698055),(245,16240926607500),(248,4548369568705318977),(252,33874083937),(254,39209687077),(255,7335878853892539431),(256,7189729393057837),(263,39203129860),(264,39217813541),(265,14112633700895),(266,39217809924),(267,20080191621636),(272,21035958691349),(275,20210785996294),(276,20217230548007),(277,20217228447238),(278,20217230544390),(279,10351222040579590),(284,30917873286),(313,8883192468707500),(314,21454584570392),(315,8670639898856598),(316,31865277069),(317,4295285077714737711),(318,20493046666767),(319,10492441101620746),(320,4530145099213014178),(321,25009673866),(322,31455795371),(323,31452124810),(324,16105367230090),(325,31455794826),(354,6836920641457284),(359,20218438507559),(370,4186037186293948975),(382,114353),(384,29046966437),(390,84524),(391,2001853407806115343),(394,20280848440336),(396,2143431995503660834948),(397,32123213455),(402,16247773284397),(405,2198157940740216610349),(407,21035958691346),(408,8315629300946988),(409,10351840919837735),(410,4295741783590068783),(412,6555170230271504),(413,33603536538),(418,16655125669522),(432,4548475807154129044),(439,850138279326084241416),(440,14041896524423),(442,4006810751191576243),(445,29046957733),(446,586227236880787430946968708),(447,22859012653),(448,88108),(454,2182033334934986783),(457,16449637535366),(459,20217631886863),(465,8776878598490248),(466,33339512897),(467,19661701529105),(471,4403688677065388068),(473,16248977302157),(478,17141265644109),(481,8318037950503437),(484,3810949247288091113011),(485,32935873173),(486,13079559566899),(487,8918857607128251),(496,25550480554),(497,2649236575264828042257),(501,17205419656858),(507,16317709916357),(509,27835048587),(512,12806291751487),(516,2291438540496316174400),(519,739295614445572338193),(525,33469329055),(527,8354665730480776),(533,12673878489058825),(541,595841864647958121852769412),(546,8315629300906029),(552,3701241504894470),(559,11406618723912196),(561,22276404709925),(562,17139657446081),(564,129749),(565,156459),(566,24202298038801),(567,55932556),(568,14595962014340),(569,15695473642116),(570,15696547383940),(571,15348110280749),(572,4548370807283344532),(575,29045396104),(578,15971962392711),(580,8388132642300042),(582,32130567823),(588,261619953289292855430646852),(590,50164918),(591,4494291604902610082),(597,31191304328),(598,5232362018853),(600,66450107),(606,61710025),(608,3699788615085265542),(615,5984022775561750540),(616,4566489796170056866),(617,53310635),(618,6146716136465008652),(619,8176061791684744),(620,4511953607518947994),(630,23380216818244),(632,11440149525961220),(633,11757088458443790),(635,7261199774809631),(639,31998186694),(640,27836124302),(641,31998186638),(642,31998184590),(643,16383071587470),(665,1946769572873640204342340),(666,3175539949974068233),(667,11970670340647444),(670,1750392831999753745),(671,4294862865249624111),(672,29046966420),(673,127701),(674,64072388),(675,1127001570016834108945),(676,4565468210143254682),(677,17344202064456),(678,7659221030466258952),(679,2003299476452690441),(680,7588219999861902358),(691,17345812677204),(699,11971017158466116),(704,2182562408059122193),(708,33482459849),(710,48318100),(718,16796194276023),(719,2162383636556623463578),(720,16453804856975),(722,53303467),(735,16241461893164),(739,12531010440324),(747,24202299093072),(748,115416),(749,59091616),(750,115353),(751,115345),(754,21041730053650),(755,8425375111137416),(757,4221926203455461925),(758,29968112265),(759,43652272712),(763,4510367901828070554),(764,17144228184729),(767,31721605260),(770,17142202322585),(772,6697285622725691),(803,8213862748890262),(804,34011454114),(815,48349893192),(816,213845),(820,8777844702417592),(823,66450104),(825,8918784316895394),(826,4566420736717713570),(827,8530729728574626),(835,6204153831381546),(842,16455554409626),(845,65372832),(848,12815647313023564),(849,14595962013253),(850,7504671296013),(851,6561611423455139883),(857,4566455576955542178),(865,4566173758384342178),(866,8915756895520908),(869,20218436406793),(870,10387031881980974),(884,115411),(888,31189195400),(890,17212950832818),(892,11971292707461705),(894,201485),(896,4566420599288202402),(904,33482459832),(906,5588619561984085017),(915,27566090380),(923,13237654558633497),(925,33484296376),(929,208757),(946,4566420531643253922),(956,23261423761),(957,115393),(959,27025808519),(960,33484804801),(961,17415879103675),(962,207637),(963,16247770126381),(965,30097572398),(966,207625),(967,13835995179436089),(969,203625),(970,150285),(973,51199120),(974,207631),(976,217873),(977,221969),(979,201493),(980,204565),(981,2309849607961800417421),(984,215833),(986,181023),(990,8918308121838754),(991,221983),(993,201509),(994,4369742692636709),(998,10384339718376452),(1000,203559),(1004,4229353628782095),(1005,33887994048),(1006,62215821),(1007,217903),(1008,3717731396601003535),(1011,10774465837557287),(1012,15973979624072),(1013,20217230544393),(1014,8809174870084250),(1016,215863),(1023,213819),(1024,17140997254809),(1025,201533),(1029,3912760047455759),(1030,215881),(1031,66431641),(1033,203589),(1034,4371124198607381),(1035,207685),(1036,43638872101),(1037,27566103185),(1038,98961),(1039,2328006287038678049295),(1040,8918925657080994),(1041,66449964),(1043,213837),(1044,217933),(1045,211791),(1048,217935),(1050,31057086600),(1052,207697),(1054,1533938094001367048),(1056,7444104811786046486),(1057,33476151444),(1058,208745),(1059,215929),(1060,201581),(1061,9293629689696774),(1065,1948973774624793100),(1066,2092913038010362900),(1068,16448427742887),(1069,12530075127439),(1070,7335878509758284834),(1073,4511953607518925965),(1074,32805066917),(1076,31858448555),(1077,16311526971047),(1080,66427531),(1081,208749),(1082,16798873380017),(1083,27553502854),(1084,59093137),(1086,6732746083607690),(1088,1750639123141246489),(1089,16039071025805),(1092,14175577119366),(1093,4367909821395862690),(1094,17347155686554),(1095,6838365632402564),(1096,21918982287),(1097,15971963998916),(1098,16796194271380),(1100,66427592),(1101,66443820),(1102,2182033468608229908),(1104,33881687673),(1105,1126911498020117295633),(1107,13217237851665),(1108,27702433451),(1109,16449637537418),(1111,59081392),(1112,21243959945),(1113,6556962062936210),(1114,11407237869474308),(1115,25953132703),(1116,6731987746365065),(1117,6768205732806190),(1118,4256190558659187269),(1121,26223133328),(1126,31452124815),(1127,14181890072719),(1128,41759374),(1129,30248098449),(1130,8880637338467855),(1134,2254039801739206746124),(1135,7825388855981739),(1136,52759120393),(1138,21245010063),(1139,2328115855856634202688),(1140,11773486375055),(1142,7223873141223953),(1143,11970670339856969),(1144,26213949583),(1148,22279223282185),(1154,17209721459866),(1156,7437386178927117),(1157,33339572300),(1160,3537026258733922351),(1161,8315216172442157),(1163,8315629294608429),(1164,4256331288622159372),(1165,3912691728257540),(1167,1750498178957590033),(1168,1025255083533475255302),(1173,90668),(1187,10351841726713381),(1188,28507736741),(1198,2327899046457281884681),(1199,16241461893165),(1213,33611420826),(1225,3716535675418321423),(1230,8283611404273825),(1231,65389239),(1233,7258430177813007),(1234,34019027084),(1235,33737496747),(1237,4041639283470139961),(1254,8425176209919118),(1263,33481140920),(1269,17142334442632),(1283,7434091262669337),(1294,65376963),(1305,32123213450),(1306,17144231334584),(1307,33337213025),(1308,3806589404092940),(1309,13219822912143),(1311,27556394129),(1313,17209720673439),(1314,65384631),(1316,66447031),(1317,21515278981),(1318,93843),(1319,11085073924654),(1320,6486455074492550),(1322,31186837667),(1323,31997649069),(1324,13288542388372),(1328,1626381703966952278029),(1333,17350652952622),(1334,8318034482592301),(1341,62493377),(1352,1774244517161117179423),(1366,4830535838628321796),(1381,2328115997152212191802),(1387,32004480654),(1426,55937177),(1440,34022453425),(1448,66427587),(1451,4229353912158724),(1452,19662107328025),(1454,33484812472),(1457,15348108695597),(1460,4150115116278435462),(1464,33604335282),(1467,8319617181244068),(1469,2093475990794936844),(1470,15418159039034),(1472,25009673869),(1473,2182315153502777873),(1477,65880212),(1479,20150940388452),(1488,8809312305101978),(1489,50688160),(1491,98976),(1493,20217631100425),(1495,16247771650597),(1497,33470893192),(1498,11704359493677),(1500,66443419),(1505,32808217284),(1509,53839505),(1513,24753937369160),(1517,50688145),(1518,66450156),(1522,39620466725),(1524,31720821905),(1526,17273598334602),(1529,4548369845210663060),(1531,55935647),(1532,4512023976262841487),(1534,16313948932745),(1535,4229353629568518),(1536,16240656597037),(1537,4512023976665494671),(1539,8387783135665802),(1541,41759380),(1542,66431675),(1544,30254925972),(1545,6677218756628),(1546,25009673871),(1549,14595962014357),(1551,19257708261896),(1552,19661164658193),(1554,8741145934869076),(1555,970258182476773200905),(1556,7984500744212),(1557,8315216177682980),(1559,6836922255742086),(1560,42021512),(1563,18151609473545),(1564,3898583210733932676),(1566,4402422449830132796),(1568,4402421487757457456),(1572,185157),(1574,54368941),(1576,8316592448919611),(1577,12668051475592),(1585,12599331998856),(1587,45432971),(1589,4257390680574286350),(1591,13353363776134),(1593,8774266178061465),(1595,4403828452479785005),(1597,4257602202076471341),(1599,66437845),(1601,33887928878),(1605,15973171958408),(1607,21244223109),(1609,8600958076514920),(1611,8390194910039181),(1612,33484295896),(1613,7049665921187359),(1615,1443442098927313420),(1617,13690644608066569),(1619,151311),(1622,19661701529113),(1625,8917963845737096),(1626,8178604548120740),(1628,2143431678293348262020),(1633,8530935482505890),(1635,155551373944326242299999611851908),(1636,14956658958014472),(1640,4566490343100471972),(1642,8883537143519956),(1643,28388538203665),(1644,15418152484383),(1645,7189454645172868),(1647,2069391371005626440216),(1652,34021124236),(1658,10068163423646225),(1660,16864779537037),(1676,4257882987718301721),(1677,16040145817797),(1678,2165426924002480644),(1681,17350658479828),(1685,18274600968),(1687,3428939870916075016),(1688,4294123993434185224),(1690,6019629290723229201),(1691,10068163423644689),(1694,48371134569),(1696,3536812811076276778),(1699,33473006728),(1702,15695473642133),(1703,20217227660815),(1704,8811376984807051),(1719,32123213453),(1724,17351061132474),(1725,31858448013),(1733,27563743892),(1740,24202298039885),(1741,20217633197577),(1747,27567676044),(1777,14937676148402),(1779,8315762691302445),(1783,4403688673844193292),(1840,3427737403530698283),(1841,10102938834054161),(1844,850138490570293909512),(1845,3176526907431739439),(1846,25952344736),(1849,23381431069204),(1857,16040144767620),(1862,17144228195000),(1864,4367839246761165986),(1865,1876317633397928465),(1866,2784589441151505),(1867,25952346257),(1870,4422058226708209826),(1871,4494292636228214946),(1872,33480880312),(1874,50684064),(1876,2235792240114557617314),(1877,33887993902),(1884,98975),(1886,813190783305485917192),(1889,7262022546824845),(1906,3428939870628241453),(1908,8174891812573229),(1923,3536599571182667785),(1957,31726066316),(1973,33481133721),(1989,4401999271676662320),(2003,4403688678676025392),(2009,14936870577318),(2010,17347410719248),(2022,7894105623395871),(2032,16798722586681),(2043,20079520532996),(2044,23667754636),(2045,6731298269631625),(2046,16311525660298),(2047,28360124552),(2048,896327513966534466572),(2050,25543124622),(2051,7931148401453197),(2052,147225),(2053,32126883466),(2054,31729752772),(2055,15489719176334),(2056,27836912270),(2057,115401),(2058,31186830984),(2059,16383070510219),(2060,181077),(2061,13353362459780),(2062,16315023724741),(2063,48349106790),(2064,27030023335),(2065,8847113526539938),(2066,2125489689979423114394),(2067,33481133752),(2068,33733826186),(2069,115413),(2070,65389216),(2071,6803251856741513),(2072,32140270759),(2073,31858448015),(2074,33611390603),(2075,31455794831),(2076,8883537141147827),(2077,8811376976942746),(2078,33611404939),(2079,28642218644),(2080,27295045803),(2081,203557),(2082,31856088719),(2083,16243745966220),(2084,9436912354597380),(2085,11440149518095364),(2086,1750639122732821512),(2087,26669745723408),(2089,201523),(2090,9579574526485006),(2091,28506688165),(2092,199467),(2093,27432946341),(2094,204595),(2095,8812954437366924),(2097,3697732239499279),(2098,174879),(2100,896327513761860304401),(2101,16318115456154),(2102,199463),(2104,15971963998856),(2105,59093152),(2106,13097123365570617),(2107,15696548432516),(2108,33750620812),(2109,25146769567),(2110,199475),(2111,42022041),(2112,191337),(2113,16174089332370),(2114,66450637),(2115,66427579),(2117,33482183344),(2118,65383060),(2119,17144223994552),(2120,33484804792),(2121,33473004215),(2122,66447547),(2124,10877042236038),(2125,8777776389260450),(2129,14537822081400337),(2130,4185826080065868814),(2131,4293623424367744527),(2132,1107159247667671765697690),(2133,8777913827689634),(2134,14536653850295825),(2135,66447515),(2136,11757088459230222),(2137,7047339142091398),(2138,66447603),(2139,15418152485439),(2140,27687461007),(2141,16863704746637),(2142,8601641915870372),(2144,66450645),(2145,9856648229432337),(2146,4403828865601927213),(2147,49102996),(2148,1893767016478941188),(2149,32931922074),(2151,7189451020506249),(2153,30249676976),(2154,115360),(2155,129785),(2156,50682528),(2157,10877042234505),(2158,14041901506701),(2159,32797451427),(2160,171793),(2161,14044990873741),(2162,31854777999),(2163,3066725961484656219148),(2164,8739896604500495),(2165,33481125529),(2168,17281662946454),(2169,14818675486108680),(2170,4902735617156455436),(2171,8178677567555720),(2172,18973426985476),(2174,45429893),(2176,129765),(2178,14175577119369),(2179,33484826825),(2180,31729752716),(2181,31998188230),(2183,9579849404391944),(2185,8918790088246425),(2186,50672268),(2187,24202299088921),(2188,4902700979855825932),(2189,20217633197574),(2190,16863704746628),(2191,21525329923172),(2192,14114656162437),(2193,29167271566),(2194,15489718126728),(2195,24202295128593),(2196,34018007728),(2197,8918854515395213),(2198,115399),(2199,127713),(2200,8812271950731930),(2201,6486037373424197),(2202,11757088458445326),(2203,1810956455393550950414),(2204,53840011),(2205,8918444620743842),(2206,15967526668424),(2207,61971139),(2208,66431689),(2209,3681986010541005449),(2212,24742812308),(2213,7047339814490758),(2214,61710022),(2216,2309849608442834131588),(2217,33618519735),(2218,66439877),(2219,4259434681170759821),(2222,66437837),(2223,33484820696),(2224,127732),(2225,1196884210842745856148634),(2226,6486455074496136),(2227,8425038900453512),(2228,8883741810847892),(2229,7047339143139972),(2230,34022478008),(2231,7050432593597062),(2232,16386434632887),(2233,17280317884556),(2234,9857681042977288),(2236,5174536752757766676),(2237,7189451021032068),(2238,33750620845),(2240,15695473642125),(2241,65398968),(2242,66443451),(2243,65874060),(2244,39219120644),(2245,14041767813261),(2246,15971962424465),(2247,32122937997),(2248,4511953607513954475),(2249,4548370188808046740),(2250,39222266389),(2251,8917952019372676),(2252,17131724417160),(2255,6836922254167172),(2256,32125832847),(2257,14162394358287),(2258,65398937),(2259,28325467693081),(2260,2165429203027643910),(2261,65399961),(2262,16864778488452),(2263,16864778488461),(2264,31729202828),(2265,33462235796),(2266,14595962014349),(2267,3811453721503374023194),(2268,31998186697),(2269,17004905992840),(2270,1894048284620624388),(2271,28325467697232),(2272,16864779538629),(2273,1071499419523797518348),(2274,17350634029592),(2275,11757019470249489),(2276,16313948932740),(2277,4902701255539038216),(2279,19662099984910),(2281,15765805044422),(2284,50691255),(2287,4422058708291650722),(2288,6901988842574396),(2289,32000810698),(2290,19735533097489),(2291,47270111824),(2292,4187377981426866377),(2294,15968868846728),(2296,66450125),(2297,65376951),(2298,30254901317),(2299,66441957),(2300,31452124813),(2301,13288006053552),(2302,3500820990655270020),(2304,32808217236),(2305,66450093),(2306,2328764795873495440020),(2308,34011454148),(2310,812667483934198867985),(2311,6905772306897468),(2313,15417622195808),(2314,8527906587098770),(2316,24202297252425),(2317,8917952018846852),(2318,66418349),(2319,5984022706571452940),(2320,15421656855129),(2322,12803045617199),(2323,8738530569809983),(2324,4401717386933198893),(2325,12117487982637),(2327,16240626391589),(2328,8918513877615778),(2329,17347421729338),(2331,52791441),(2332,4185333223974271023),(2333,61956207),(2334,2309849608439075244077),(2335,66450605),(2336,3175464079249908236),(2337,185097),(2338,970295055904879676420),(2339,34022726317),(2342,3500891359398925446),(2344,33750620868),(2346,185125),(2348,6836920374334601),(2349,42024588),(2350,17142341012616),(2351,8636899846100122),(2352,23667496586),(2353,917783781660550981291140),(2355,29043821704),(2356,49102988),(2357,49096844),(2358,8600948530509836),(2361,50675340),(2362,29045396121),(2363,6836921314120841),(2364,32126884011),(2366,6203738293303341),(2367,115359),(2368,6483561458989068),(2369,50691248),(2370,99006),(2371,25953923245),(2376,8174891000975405),(2377,2253679091003568709677),(2378,2310066203854309004941),(2380,31326309001),(2381,8319617181243044),(2383,27560064148),(2384,31328406153),(2385,60661450),(2386,34022468292),(2388,25944205452),(2389,4187376536704610480),(2390,20079520533005),(2392,10103418794548232),(2396,49903267),(2397,42021516),(2398,4494256693794402466),(2400,39489129999),(2401,15965241815688),(2402,19662508932622),(2403,32926676108),(2404,32126883471),(2405,15968868846756),(2406,7614489052653700),(2407,65631907),(2408,16315023723140)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31548,get4 s31548 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31548 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc9222638c2a05b584f308899661359df317a301676c6d688d418b1e988461cd8432062a2915c7cc2e5c759c36709659671c0860e052cb836a09d49fc51a06a4fc349f8fc206c81be4b2527f49f941606e93d9670d67e22d9639660c0868a854a756d94a6542592757a880a569591b1bf9d7d644c97214358f76f49dde14c9e9951edd7e51e9cf963cc08665c44e72fa84e563ade026fd85327b058e306ca345636df021529ddd1c2ce521c258d376085de74758cb1a79591630deba7e385d679541db04281da4d858bf6a4820272058bb9409bed62dc02662d43ff0ff8fad62dc9760ad57235c88701418d0623dd58b335fa2f945ccb7a83450db26590d91dcce9e1dc516b092917143bc06a45a4b4f00d90ed2d0cb4e2d0588f25b9d512a4c3562a446331d686315aac152817493f391893d03ec3da03e461f170861d207ca1a207479f3a8879d50dca2274950174dc880a4cc49df27785f640543670d9897685450634188fd94f0e1d24f981ba50d435b19e83593f6c96a62348af10087011f5c7d63f68ce24f048ab22a88ae5aa54a713894a5118df7e7a685ea72742ff0bf84621c158af3b9931549bcee649b58ab2c58e71623ca1289a570f5c39455621e1368b0587785ca00961ace46855a0468984acf2b3967d619cd7e1c0584b2ba8a1275e582f35ea47e18e99a1609cb928db49e728989e5604c97a951a4615fdcb2e93a57df855a579390ce4639099855c3cee6518547b1599b394a5c63a5c3460b18286121859479182d29618292b55f5d65a3b9966540dd0361c057c737b87128c157c337ba2c15ebcb2a44957ab1d4a3055e8d5723b995655e4d3d23b993c95e1c466132578323d8a12415a1615dfcee64c0572318e97215ded09e6cc5777720a14e79c4c3b30e9c8131ecc2a31e54bf5dd9d6144ec59a52f466344e86615ddc872751573f31c971f5c784215cbe5362f057277d69e461b69f6d5c8cd723388dcd08dc0e228882355a1d68659f570f33d843265a4f432418da508bcf763d0822d5c2cb662da87c95b9cb663b3524f904a2aa2684deb37389c237a89c9271cb66271524b493924a01556df35fa1155b0cd5a74856bf34b8c9e36956ab28381093b2ceca39d4fdb1358fda133568757f8eea5a150f733d90f52c0ca222c049e706e89e540cd0325aa9dfa15a9b595aac5621599bed40cdc0e786855e7ee460382d8601231d03223155af36895ad5a9cece3ed4e033808ed95a7de9a1769c9d57dcace57d55235448eea54654ff49692673ba9265343cd0e53f85461529bf953fe5267cc4d0f7819dda1549b611cbcd0e1cb852e53f472f5489df518ac5c218a872d58fc06658cc0b6320a489589da9214b9a7157ecaae2ac8ca556cdec21749c61568db26683830a6e955933a687d1555c06a68e536322b936154ddf1e6ec853a79e41fb36881f954cce6a7a65523343852277354ff7ad851e7c854e753794e614b854674454e773d852273c54df73e9d1e1479d45530c8aa22b89fe04254bf1c0888b22294be53085221559db5530ddd614f9d9952fc88a917856263d522f48b8701156c55a52f9ba61559bd952fc56a1549f11156df026f4855a7de54070519af64fed7da3b44f137e693fa3c4940552ec4aa226548f0518511520c9fe4fcc6362d28a014f8c50e056837d4f0ccce30651df2e091dd4e2d38a7779e9a1479f014e2d38a79b8546768538b14b852277053773718c8a373536322a8a0204240f72e480f54cde4524cd9bfa1499ec54cdc5521489b9d491ccce41049a32d989a148cd232643972e14e98ad48cd23262f85525c9523314985225cf522f48b92464cd852648c53374919ebe1549b95491c556156852a6e052271709e2d484cc563188dcd483c6fe75a513b4899139465d5c6138951944ed13a465856653051976d185366dd51770b39cc537fc8b628a982537ac09e7414c1318182260838a692e3c6b6459837a00e8b8d1e6c1de80b478b304879a37f878a745477319f8de90c9c77293b832544ed2267759e8614c9bbd209c50e2d2850a0d98b71200c80245d913a2068826500513b54893f1443deaa3979ea1442e46289d50ff2af8d2a85550f78c1864e74f8e81437d7866a6a401406c28644e49372c1901a3d8a2ea24d50db30d807622f502305481ed403cdb22574ff353988165084fef128a0ae129895d3fac53214e98453f9c5de3e4c05e8de48d70919111188cb1623a44fb14a820e16d84fa23586213d6cb668f1a0e53cbd84a9108ae62bc93c13c4c81a4f84efb6b38eb26b14dff1e69d591f1c7c669b470b1198709354c6461c04c7b02e8c82170a351310c5da17a9e5d30ede3617d9f2d30cc5962f4e4561c04bc3166888a1c04b0b25ba2ae88447871e19212677459f171859d294c55a6664a4329099e1291d7e267e8a626734a4367e8e6665e4667171866528fc57e1c049f33b099ed27acb5a29389ca4a448c31048a562948d223188c1921ec71239a9925219ca56294a3bd) (ReplayFast.packedGroup 6 0x36e59c37508471421d08634f590f094837934fd7d634f9fba6b19fa624a92d72a5963934fd4f234f92d5634dc4214d9c6162fda766b285ea68b4f175388f1654752d758792d5613d8d2742572f613972e79785d67b0584f7ab9f961779e495cbc5f21799e2d587c8b62b3561b1da84d1585db6e1599d95169dbf617d9b110f5c5a60f555237ec9df61599be9264e41e264898a6f953e770c93e628d9659310cc427979e2e17a9c5153eccf643b4c4353e8c421779cb953edec217d9c614a8d4ea4a88a2653b54f377c85367ac549f7ad853677d50ef1938fb541bdfb617d9cad409dd9614d9e2d2f0ce928fb8501028c0a22318dc63b4949e3738bbe3a4a3ee140a4fe3cd43930db8d2a45540a337388c637180a20e448674b686834c48ee24c54393809a4fe2efa0567c88ba67ca868212ca0ae6a49f1e43b8c362628926409839241b821228e9c8227581f11a0e25e2f08bfe6b781a674488661a054c704c820261348c72318dcd51bc99667b52d72a5963548ac0ba5ff48c733d88c544fd2d68f99969338df1a22385d611e9e3527dd8be6ea495b0849c81231c0a2371922a2318ed240e913d231cdce642990e5278c8a3388cfa7c888c612b84b274b889a6a49c320f382120878f367209baa07c89f60db83763679b46854a2d1231df2a2f08bfe7718d2e6b79d1e146819e0699c322399f1e262895a2318a3629799c14f9d6165868ede587522b0289f2a5278dc63ed8eda8c293e63b48c6a3738fb63a485027c888a65a8946e6d79229527c40a1048bc14f9cbc234b972d182c4fa70b40a3371860a0285187135888e7fd8899182ced23b69772182918670a876731a840a3a486b20de8766090936214051878c28bc22ff8192501460b3b48e923b6860a83c96a262c9a3a2f0840a31a8502894460b3b68e1e1829c2a2ff460b1828ed244fcd268c2972e3b68c6a3a4913e3734a8f52794c653c94fa4f98a8e4ab513f10284ae1409186226460b3b48d268c2972e3b6860a8098bba1aa8eda31a840a3b48e9210ca1c68a19b1e140a2cd182ceda3b48d268c2972e31aa316102913e6c78ca2368843218251eb54894e1182dd8618285b6538513f51b91b247a861244f5dd73228c9a8af5db70648701766deb616b9e51760c51a1425d7b102836e39d8e8231a90fe10ca1c575bdfae7949f9e75acc2a5ff5d630fd9919757d5120a993ed756c60a4b6914e53855f72caa1ee12a9d41174c5d222d95f5754dfa272aa0c679358af4b698ae4c240a374880a11d8c76274b5d3f8558c1a39c8a5692f5d374b695f61748a2e8f048772e8887574cc3f24975d2715e9add748ccf63735cc73268da54b5d8f28759969028c0a237192d6168a2125fccd2e4dd8da54b5c0a237192d63bd81a60659cc54b5cfb680993768158dea4b3c96e25c8da5489d2d64b3515794a9b4516dc5b671885ae71440a302895ce45580a24579c32755860e18645b716d922513ec2260869be9028d15637180a216884fa373539b10ca2a113ecfb62ef84b212b930613e9b5a21c92d9028c0a210ca4f1062e59234b89a64e640a33ed8dce2efa3160d58382028a4d20f48d2e2e6840a3228c5612c84822ec8f36854a0462ab8ab681e91522d093f2036818a015827e5c2515737197f21d69155747c146064850d455cdc65fc8bc22ff8146226888e0dd91561ad5b5b6d69abe0859a2d65ac4ca3289969745cbb60dda00d5fccfb62f08bfe7449d1637388672ef8b9a0518d2e10484c23388496219a05693fa1aa2ec8e3681c8f360db83762ab8ab637682825fc8b720369152015819e4fc5d172ff8fb67448bc237386832ef814634b841232284c2338849693fa1aa2ec83762ab8ab22ad8f3630687721b186829648512036a499744e0262ee8bbe74498f363c84d9744e05686a83768c95d0f44787055f5d7d657a5d0351b925d73ce25a8855ccf2739ccb2a1a0ad731c70270c860e7555ca30a99461715c2a63b7945d573c75a74b45d32a595cd05ec17a5ce45c31749e5e1709cb970bda12088801548bdc2e684820668b45a3168922d70cdf6a4c45c2f083821a6c45c2b3b686b24d25c273a08aae3295c2339a9f796efc3ae0fd57cf8e78f6b3daa24d5dfd9a66628a625f35307026813e10c81a94b5d2d64c38eea4c152d73b8977d4b3d2d64b48ede4b355b3034889a0f381e513edaa67279f7a13e9e9916ed5b216e85b672e5bb34a284264c25893146833945adf9245a9d7d22fcc4602088be62480e96e7e58272a45d317185d271443230c89d7d6e5c1a61c052377ec92367ee5b7324788e5441c91e24991067e95b5f2629f1d6d6c2260839cad366cc863668d956d1c36e2dc5b43104a0465f65b330c2a1f16c7d0423b45b0705183396b3dcee0dd9d7d20cc8322235ab334b9a9b15ca3f169bc3ae4584f878609291000cc2e32080ea42f90c28368f8611580027fb495b262895968ee30a501586f61ba48632d5a1b15b81520ce59ff15b863567bc07682588bd)) (q (ReplayFast.packedGroup 6 0x8758c0a11c49f748b89f52f5dbee6c4a50231e495b2569f212e3c92a2f791f10e8deb60e89be923fd0be1b4a0da88d48cf7e4825275f48c72319bea0809cad231c21e0849b1116dc5b673548578b98ed1204da426ce821e75d46db2c58b2a82b45fb2caa4ba8388f41106e18e2e3438b61f99621b499410ced40e65841c37a69f7a14d9ddd035c3822d38b620ce40a3231864e07088c603580a21299c2a2728b6a0e086b21a98e763ed41c323180a203583d6272863a2d240d7231864e02888c65358db289f81c2035840e328848a106848617b8fb5035c1c223194d636c838a0358fb612784a217be04e6a340d702881a61c088c65359ab236c838a070a27e0658fb62ca80d612d8126848a04e7588aca8e9834a43f84572c68376600438b070891e02888c6535a27e6ac8db2069870206181a2842a10e3b697723a5838a102849e12886b21a7a4623398c723278c9a47a900e7438ab620e8282630805602b86da11585fa17b9fb23088cb51b6de4678b9e4a21884e256345fb11585ee2159c2232f45ef42f90ce8368f1a88d97261b5909673a445769d85d66ad438b02881c223194d68428b6627088ce3a597723b6a10e247a27e6ac8db2069870206590260e2a3e620e9dda03584b68488bd633a86d621891b5035cb2a395949e6a385ee23f80d6444438b069870240987663208d260658cb6433907242fa0da5278e9689f818626191ea11584b62f58e6a0e2a20a27589a228e926647b438b40999ee0e280ba20e86ce88d44574098766320922a13484563f5a1961a5825277685d61b69e91070c0a223194d689f9ab236c81a61c08186070840e11d8ca2122949e1d9922a24b92d6106e10a3a5924e36941c323180a25358db2070849e1289132102841a89f88c66ac81860688fb63c592d639d8c6a1aca11a17e869e23a89c22d98b6a1f490fe743883a63083967e7892a69543973858395070c8c65359ab202881a61c08db21d9949e89f818606581a24a88fb63c592d624b892248a81c212d89b639da35a1e58c6629c9d4252294f2813838a280884620e8da60d28c0e20454f38b5981686d54d75358cfa36e54d75358db9204ce822048aca61a48132afa2bd0f8c8120f88eea3b89635535ccf63ed92a344c80a148ad6da5b5833a072508778085367b0506f7ea9e4e17d9ca9380dabe684820a68b499341b9e51235c0d223541c353c9fa5028c0a219381c1178ce1626441c317880a211d81c1264dfa20e5c92e6ae41c338085e202883960708db2128849e18e87022649fae0059fb27949f7202d8c223208e6a32c90be836845a3ed86d28c1869e6f3499312784a20708db23eda04e6a3a0b65f589927e98992744438b0e29ca5385c9222499ac1380c5e2028847617880a2161870202683966ac840a0708db2128849e194a1c61b881aa80d813e3eda3068138c6a1ac9a8e003869e846a0b65f58f1674d8e026469d7a43f8ab62cc87065e887165e44e035a79e45178c0a219385e117bd0261d98d2667b845648a45e3028839607085e20f585ee3288d2e36c8fb6369863a121a04e4fc45ef0e580a217883d634b81c236c8e1618e865212d870218d850e40c961670b80360098d2632080ba38085ee3ed9b5e395a04e32c93f242fa0da88d86ce369884632691a23cee12204a4e170708db25864d3f1da8fb5178c1c236c9ab218e86521c086e2178848a32884723ed948a8f98b1634f4e035358e565ff4d273088c2e77f476768e9fb9178c63a1c09ab2409949e194a1ba1b8a1c60708db23ed97d63c585e202184b606aa03639d813e67b94fa176975e7af898a53ca17631990fe84845e33c58fb61c0949e115813e76181aa27e80960279a8e421445740999ee91c94fa1768c2e69d821224b963d0eacc2e395973e84d41c35dc8eda8c28ed234981c21028c6a70a9d26161809a1d9a1c61ac869e06a8476127864e5a0910a0de813e47a8c9a0e29ca620e88420ea87050e2c38a71485d6718438b17b85e278b41c319381c1072da526b1853669d41c38c281c20f5863a93c41c33b48d263b6863a194a1c686e81c2328a461070c63a194a1ba8719ab23b48d263b68db20709d86368a461070c702409949e86ea1c63b4a30a3b699ee02e9d0a47a8e16386a15638089a267ca35631c92a275884560e28faa3ce81c204e9ebe2629eb1070c1c228681c9742d02667b80ba91c94fa17685ee3208c2e7af9dda20e88421b391a288d8fae4228cb6215891e8a19a75729dca679285da7ab54fb7699d961769c410e5c0a27428395527d49e7ec439753e8ed28c280a218e86521c0934e0e5a1c686e8dba491e3ee4915cb37ef9eba17a9cb12f5ddde2f59f79776deae77b85367e445a71699b6d747cc42613d72e094984d744c98e6fc5d0b1298db972ecc8230b8cb292aa55970bdcb66c48566710561b5868fb56d7ddee7e49b1f1599be1585d61679650274099e5968eddfa14d9eb934fe36a34f53eb46a93e967bd8d272d54fb02894fa) (ReplayFast.packedGroup 6 0xe5810e102859215f8e4212aa1223a0a5564b58b1641b961e79385ae7ac410f0d980a204785c20e580be35e8fb63958d7e5f58b4274c8d721468daa36b8d16132877e13385967fc8152390860a043812292c891a5fe92d629688be5878b16381887607e8c1922fdbe67939df272e9fa1182c0be5f58f1674c8fb602890229518c1a38182d241b98ae18497ae74d44cf02f80a235f8b4235e8f1674c8fb635c8daa36b8d1604f916208f8bda02181ee0d2812a9518b2a44984f26019d3e3058ea695c83ae75198ae18491fd0e5cd7a35f97d63c58fb636a8dae34585fa4b584ce135859215fa0b61d4860a41b98ae09b9476630898e0e585b27ad45c30d980a20478daa36b8d1618d85c202f88be1028c6202384aa4f58fb674c8d8e8b097de1ac8b322caa2d608f89814f5c0a20478dae36a836618d85c222f840a02f870235da1ae4859d0247a8bce48a862609298dd48ac1669204bcf08f924522fc70230c9dd21cb813e08f808606a9d5a26189be78d9dc67c7892222f45c304780a236a8dae4f580a204783662f38dae36a85c213551af6db85ae6e045c30288fb617092461aa86a609097163b34bcf36b8bcd41bd4fa6ea498f7e29be22639f853cecc6210291090d9c0a20478dae0d98f3a35e857e5554f3b0288366318840a047936236a8dae3458f3a3ed8d8e3c585b63ee850e00d876a8b084d61ac89813cec0a20d9811e36ba1ae47a85b63ee90d229dce9a3b386b29354367028811e4d88daa36b84ca3ce8d3d035c50e0098b4a10480d689c82b60d9879629d9931381cb163818e713cec0a235e87020478daa36b84ce1328d163ce8d7a1c08d6a30c85b623b909647a91ae1dfa15641b808635e8d768a1a436883814a0508ec62dc51b7485870218994ba05989932649b1141bc2565374f3b3ee8fa12f5dc820829f21264dbaa0859be9170c6aa1a999d1047c5c20478dc9169dbaa6db8bd66f9411f19480a2530811e82285a61288c621708d22104864e1279a9a23186268559c2662145a717085a6372461f00da165169c65202894c204785a635d8d7e35b85c234884121938fb60c7a15600d80268d5961a12d8f39169c5c2372861e028811e34885768228d8e317864e5f59a9a3c585a6264898e41b461f18785c237250b318a9b113e8d6c61528c433108d7a4344c433a6835681d461f028811e86ba08a35e8d2219386526a691ea0c790d218985a6264815a3a6820a5e7979a81d45c304785c21878c4202884b215f8d2235d8fba13e8cf670c919a0984c43028811e1708d22312857e36394c210490b1189d2da4c48eea4c2461f12985c3310884e46d811e0288db648a851a1608d7a35fa53233d84c233e96aa18793e607f8f2a17086263f2a0863e8955a0fe9d96780a582710555b7939b9e7ea4f2b77194fa7209f1e01c83fa3ca95594f9dc324f9963f088820672b53e753e93e67c8461f6ea9bf66db861e6c4522b0288db631091b604784c233e9d2e0288d2236d850e009803648a8899585c82a1424c4333d8c4152ec146867454b611990a152973946dccf631080a236d91b513ed4ba5859f2213e9abd585c21e0889a9153cdc5672854bb6ea84fa6844c430288c4a0478cce1048fb60289d0234891092fccbf23c08129047cc4204794f21288dc948bc6d21ca4c4348b9766310522f52e922e310555716d8f15380ce020e154fb7c7898e7c854f333d8c4152ed4ba7478f1552ecc4204784a6127a2d9493c25652e4c43493903a31054976ca9be62989bf9310cc425258dc9535c2061499c61525d49631080a20478c621028cce12c860a53092a270c460b1829a926ea821e7c854973108dca4938c42028811e1d6888e22685920268cce530940e47b813e0eb81aa26e980d503cc6210292a33559109493cc4204780a23ed9d023558c6210290b23725247026a32d385c3ce0e14c431939d1e47a411f310922e0478e160f98c427528e1547bc5b675551130908c3206494de1c04e170478c4230c80a23ed8d7a1c08e1609094dd385c5b647a411f31091120478cf61dd84c9047c0a2310911247b8c3275585b65cb8e16047887e75c916213151ef30c8d7635e91ee1c0a1ba871802623b90968a89246965511331091123ed922f33d8dc9444cc4230c80a235d8d7a35a91121c0a1ba1b8a1c6009813e23b90968a885b63b1924641091ea88984ce391a20e04a522b0f7812947be43602191b71d684c5444cc4230c80a235d8d5635e8d6a90da1ba871808613390b333391090cccac20cc4feb00b8fea5ce4c43310984e1938c4242c984e47a50ff525a435310c64e31091ea31090b386b8f15425d846642851e00b502777e9bee14c9eb93d0ddee7ab85326f84e1778d9e721779f2d380c3820d283f5349cf2632c4ceb0908ce916ec5ba5dd4ceb03483ae84c406b01a805e6f94ce742c882a93c4c7b7209f267c081b239a945d303da927209f027c79f2639a9555256db5a2569a91231c8c63804c0b3eda4ba4b54bdf))) (q (q (ReplayFast.packedGroup 6 0x10388aa35e8d6a124847e064888e14280863ee81423a690421198939142c70211f8fa230c44cf0288d5635e8d7635a80d6043849211f849a0d981921038ca265a93623de90421338d7a1c08d7618991b6169808605044cf2958702223961630c88ee660436704380d612684928b6414b2f88531035c14a0d990ee0d9864e028810e1238486813850a0528f1630280d63ee883e62f9cb224a84cd035c10e0d9848e121a04e193814a0288c0a3c585ee18e870214288aa11d88c60358d2262f9cb215fc92e5da40d719381924b6863a1c080a204384861238e2211d840e363a1568d58e8249e8aaa15f84665e8871663d80d6435457f043840e621450b0d98dae02844630d587cd0d9c0a20d98fba11885ba06485e9118c14a06484622569c31118c10e32880a2345840e1184367052819227d9c320d988aa27d814a064810e10380a24ad8cf616e850a27d98ad142cd221dd8e2222384da855857e3a090d22d28aa62aa91bd0d9c9f60528192043840e0288d16328836648984634d898850d9c9f6052819270c810e32880a2345840e1dda3064d8a135052e1ae064810e028814a3ee83661238dae11d848619391ea62f9cb2142846230b806639a860a31c96ad182c0a235d8d7a8718d5635a810e10391090d9c366064a1ae25686250d9c0a2064814a3ee810e0d985ba17ac95a4ad44733a687d21a7a1290d9cd7635e86e28718ca236a940e26b8471052e1ae064814a19388c6189414b86b819227d862627d80a235e8192043814a4ad85ba434831e00d83661d68a7613645d31d0a3f50d9cc9612596d1052c9f60288d7a1c08d7635a8192043840e3288daa4d890421d6a50a1368ce63e1895630383664ad922289992e1050cd7a90d8702052814223b90962dc45bf318859236345b3388a15684845af8d5a12263c458358792d514ccbf6363450b7809c4217a9da5064c65206444cf7ea9caa17a9eb10f8dc6214c9c41047c11e6844193064810e0f8849637243e30648dca4d88cf674b80a2312810e3258fb6043840e4a880a1099cd7e35e8fb65f58e4274685d1098dbe677c9fa21429f1d064d362043840e0288d163288daa133847a124826209a8fba06487021cb83e616b8582317a46e178826662183e1160c0a2345858116bd3623288d161038d6a442419304384ce124819209845830658d8d133c0a20438ca2345936210384ce74b98863ed450b01ca191133c10e028840e32893623de8daa133949265a44cf3288d163ce43fb043847a74b439735da2a10b8c23e88241fb16094b905dc34e2dc41574e1871e54b414f327894d048dfae6af892a7e7411f69d8532694410f04780a236b8daa0438156048877610c84c9048c0a20558d7a043811e36a8dae04882e205381fe133857e05d84aa09b887e07e9d560e59e2e16c9e490e5c5ae16f9ead07edf267c89e726a4892e33881f905dc89a09284d5053c0a20478dae055810e04882e27fc8d7e2d08d7235e851a36a8d1670c84fa0e5857e12a889a22383ae4619d563cd812e05391ae0889d99053dc3213e84aa78d9f267c08e6a7c89baa46784fa02f814e0eb808e0f7a2d62478cbe2cf884a1b3817628c96910e5c122028811e04381560b88dae35e9c3213e80be165a59205483950b8cdaa36b85929654123028815635f8d7a146810e213811e36a8dae14285b670c82e209881225fe83fa15f91ed0fecf2a18b9d523f2a0860fe9d9677e862a71045b7264963e2f5450b028815635e811e36b858247b439745b81e5055c10e028811e36b875a74b81550b8dbaa6db90b26fb4157028811e34584ce31882e2363810e36b83961d6888e226840a1c0884e36a850a18d80be0eb81e6467814e3cd81562e7a5466219c32755860e7c99e727c08e6a53ca152529450b0b8810e028811e36b84ce3188396023875a223840a1c08daa345936216d850e00d850a20b85c28558bf1170dc32755860e31e45b7028811e1708dae1c085b64ad85a726494d62f542e304380a20478dae1338c620e5875a223889a102903a0b8863602f83ae467814e3cd9116524884a19f95910b8c0a213385c20478d160b88a7614242e3028811e4d884ce043903a35d85c236b875a1c08daa3458d9216d860a36892b675c88d288a9292169816653a93de53b82e24d0460b3ce80a1170c10e028811e36b84ce0e5875a36a924e170813e46145c3028811e34584ce31885c236389be0438dae0e5808e1d68fba493889a102884e36a936216d9d721828e56621a15636895f62fc80ae7579d6e4a992aa287929d182c0a20478dae3ee85b675585c3028810e0478dae1338c620e5808e1d6888e3ee924e1ff889a1028daa3458d762f3a1ae90d86e287185b6052814244283ce23483de04a8da232784f22538aa62aa92f63c18e8a2a39511133c10e028811e36b8daa965439704380a20478daa36ba3d90d9deba1499bed07ede366ea9f263e49a91043c0a20478daa36b83661708d7a35c8d7e3ed9d323c597d6) (ReplayFast.packedGroup 6 0x1d6a50e190929633d84322a48de20f2803a165861e8a590fa8a448230698d7e7a547eb28c8a36232962100ec03a00a812a52843174a188225ac92c108fe30637b88c5060c3165fb823e0c58bce1d687ea060884a943418349482c61d68b1a0d588de6c5a1fa060912a384864294384328a4867a1e9805616683ca33399851fac23e2f39c3286c93ce2bf87e9112c1a62f5a53d08fc3165fb8bce1d688ba70c93ca559864222387fe08f8f722bb945508fcf623f8983e08f80de11298a52bbd84275548bb1d68bda73643172f3875a3cb9c3273683165a487eb0f3884e1df88d60a9966248f99050c5c75a73683ce1909c322f38bda1fa956670c9d560c5828690247eb1d6a50e73683ce2f693ca515967e01a8f2e2138eb6559871e0b58ebe42a82862e58a4a909851a755884a61087826c58f6e3dc87ea5968cc24238aa24028df22bb88ba39b8f2631f8cb52f6c01a2354a8f2a39ce52f5cd7e8d84bcf19083de752459763c8595242c1062424b171b2827e1ae48234b088224ac4af319085d12a4ce462ca8cd12a3c2865f949f72d790423278875278c8d651449af44b90061fe499b4db801a4c749933ae9afd263e02635f8dea37193764b349832bc8a6d0c5d4524f19842804831525dd3ee91293fd246d17259848cb5b788c9235d45e3b79461231e43280c91dd0aed01e0ae8fb522fc60680048ab06ea00120fc41686f48332e9881391995c51dfd5723b7956d111cbe61118d725bb45c328c85c10feca1a0fe41574d581551d8c976644475790e982d18bcabe18b464719194ad08fc71e08f417729681751d0cc225e94727065a2111c6c9be677470b2af98691bcc76a4a5463b1dd90f518bcaa68af461715089e117bccfe17b460b1bf9d8d17ad41e006960d179cca237245e31858719170cb7a059a00105fc34205f995916ec4b63a045b783291dd169cee250b45835e0904915fe38268d8e7514cda3680e8dcd142c96a23d8a12420904a26644970189b3105bcaea05b43fb06da15a3cf83f911ed05669a43fb059a1e90f0ce4a0ba87561c143ab4f38ee24f443a732a8db90d9e2de8904267032a01d098c4aa11f870508fce3e38a41932fd8bfa3a9416f2e09cd105ac2160889a0504bc21e6c3410f0f4a24683940d75908a2e59840c759096722889311028d2d25748a2e578406b043806a122816a04b8fb601a863a1c0810e12180a205a812e03580c6822848e388a04e17b819205b92d5064cdae235992e8a68d8d05bc11e15f902505ac0a235e870201a8dae5308d7635a8d56043840e04b80d6031a08a0348486194a1ae47a9216189816605a88d604fa132268834a43f82520e9816e3b3870a918416f04380c6034806a19480a282280d636b8d7a1c0840e04ba1ae47a862635d9216059816a84c834a5308d6a23589a204f90fe09487ce06a809600a8486459416b63a88126e082521798f4104bc64e01a40d7043847601ac10e03180a201a812e11f84920648262035823d04bc06a04380c6028812e05a816e098823f3ed80d230ca1322e8813e35ea4361c08096425834a0de8cea47a86262a4914e79c9f1a138958e85b8eea465416f05a812e04380c6034823e05b416b04b806a031810e028816a098911230c42638728d7a3ed416b05a8c32090889a12587428d08dc908fe1321d688328b2416f031810e028812e30c816b81980d2174875a528412f01a810e03180a2120847a04b813e05a924656c8fb505ac242372889a3288fb63459d023ce412f05a812e01a84fa70c416b04b806a0fe8fb504bc10e1208dca031810e028806a05a8d563189d0204ba06105ac47a103889a223903a0eb91e205a84665248f7905aca76212412f1038ca28d09116410a4628a9406b04380c60348cf601a847e1248bde04b8b2a05a823e63c416b028810e031806a124a306034812e05a8b162ca8cf62f7847e064840e30c8d22872851a35f82d205ba2d600c81427e883aa77c416f031810e0288c32872851a10381fe09294be0989d32099416b11f8d7635e8ec6872a06a30c80d6867406b1da8069050c5825f5406b86b8cf68c1806a043840e3728e0a3289d3274e412f52299c1048c5e2048406b33d8e5604380c603480a221387762268e228c184da22383ae33a8762079a1ae04b93be1ac8b4e4a48dca3458d8e13e851a050862e3f28fc63c98dfa05b806a05a9bea6fb85e232f416f6b09a126af816e6ae41436a49f260509f1d064c88e5aa889a33a8c31050d06e2e340d708f847e30c40c704380d612280d6043849a37281420d98fb60d9936204380d6126847e124996a05080c6064840e8ec889a20c87261bc9c3217085b61c08086060a0360dda4c50d9c0a24d8810e035849a11f849265a8ca234580c6064840e5ea948a2f7913e0d99d3a30c83c21a19bc620a87b2133c3f60df436765aa1d68f9913e187851630c414304380d6122836606480a235d8d7a1c084ce050862648591ea16e8fba48a414304380d613380a2)) (q (ReplayFast.packedGroup 6 0x3fcc51a4344fe314699b53f2d8c61c04fc7146a4f13e8e53e1c0463714686353dec51a5194f67146a4c13cec51a8a14f3714690b53cac51a4664eef1469add3b7c51a8204ecb146a051164c5921c0443710d870115ec57a1c045871618701163c58e1c0456f15b870115dc5761c0457315c8701141c51a1414d5f3578701363c51a36345131468511143c51a1434d7335c8701063c18e1c0403300c87013afc9662d9a1cd386ce1a952a2aa437476f105840a0ab876e1ad4eaf14f9f110f6c0e269c40fb0f6a5761db80f9069c1a61c04e7b3348e7d147c02e39e8522147984539ed90a14b983939bdc163979c0d390d68e1f895b522bc03a22b4e3f00e83e64f84e2b3849ba21489b79384c55214e9e69266c99a4da4dff37f8df337c85521489a0937fce12154853a37f4e1356885226df830a6c84e077fe93f937fde6e0c29cdd37edbba14e9e8137cda0e14e9a71362df7a3999fb9298c53e79d463318c8d8a7d2463314885567b945d34cd85d262094961499ce22989eb1174c5d218c91b9378dfde7b3853e7e34d8b14f9e8110cc4321cd86b516bc5ae75f9cfa1539d450a3cd2e26b403300c828d27dc03227d4bc300c8bc116cc03216c4d8700c9b4135fc032743487700c887535ec0325f74d6700c98851f5c0321f54d4700c98111c2c0321c2463b00c8639268c0322684cff00c96c133bc0323b24ce300c9109334c032855432700c832531fc0326614c7b00c8f79306c03292c493f00c893d305c03274e41cf00c81cd303c03291842ef00c82ed03ec03203e41d300c81d1302c0326234be300ca1512cfc0322cf4bdf00c98dd2f6c032663427b00c82792f5c0326174bd300c911d140c0321404bcf00ca2c50d8c0320d84b9f00c8ced2cec0328cf4aff00c90412bcc03284d429f00c829d0b2c0320b24aef00c91151bec0321be458b00c85892a4c03280d4a8f00ca045287c03281249e300c8d8526bc032306405700c8055246c91a786852e7b9491b158853e76c43f354883f2158856a6d548a71489a491dfc77e559459700e85961c0488b51983d5205d2f639e477b3fc95d918fd9be4f143f3785855e702432b18f94790a2de826e485527ae422f104840a7fc8bd107dce9a96741db633870106ac1b608b99e9042c2ce8e7828a3dc8872879404f00c84128fe40433a6934d00cc04e010803204281aa450926106ac0423b79269042c032010914249440530d283d20df403300c804f86a8bbe0f48f3500cc0320109d0100cd6a200c804e00e903a06aa4e63cd40438978052010903a481405350e921e213810a01091b2076943a2e788a6014915a46490025e583da59288162118d46762405301091b24d881ae076925e4649796205a39e48e81f61de8a2a8d34043010a25e497404322280423aa83f1010d2722468ba650e888a0ca88a600c80520138042952924a487923a37f828690181aa380491b04288a69049271232c1b20a248bb2489ad9222c64e86b810a2e7804e0109362079834a45b911921bc86e01a432b0ca8f3520cde7678e85da7214823560957622d9579202d4ca502881656347eb20288064fb47bb6648f65069c1a636247a31199f651d3c53e70d46431909b0215a9c45190c5621579b1918fc63e158855e6cf463f6cb856a73f46331489b222989b89174c55214e9cde2989e7916bc5ae151856275345af73d855673f45ab14e9e75166cb4a1ee92f5165d2be5c08889132c1522d2a0522dc403b00e863e57343170f3889900ec03a1908d7a10c8315111df4e3979f150f2df0239a9f250c5c31600e99a23b4431790e80390b0cc3651b428f4108d65060e16a85e403b06080390a2e5628e7403b00e83ba0b0828a0a3945a462918e0c5428f0a282c200e83ba0a3944e45f91820c5d8e6132428f00e828a0ee806a2358eb6849844650894322318a86512428b0b0803a1d6851a213806a0a28642174889a0f783ca84984460a389ae3bb428f0ee93d22bf828e2bf83164b792ea07d8a2a2dea37d0f2d68e4c395164f388320a98afe45c965d0a2c3ca0a28306132c03a8498642392875a33da2c210c94aa18c84ca16b8e0a82380321199985111c642174a1260698d7e16885aa2699ccd0a2c28a1d69cda0f793c90a2c3ca01a8ebe1d6803a0a28642849a50e73685d21ff844647685965ac81f64268a861faa22d165d4ca56981b25f344474ad92e24b1910228a8a1e4bb989a4be428b0f2806a3af875a00e83ba190a12673685d20f7927a0a2a3ca4e743cb0b0969200ea1b20f78af20b0884e8e28afe70c9d5620c82a6246419f067837696642c300e83ba39582c2278a1b20b0801a5a542c300e83ba3b7945601a8eae3b7875a00e8e562bc9c329199d5645099b249686420d0874e2238f6e1118ffe330843220882c20b18b3a1ad8e1219686e61e884ca1378cce66185990b0cede3958a8e59f428f599951e45c95c90a2d27a0b0933100ec03a060c3ee86c403b0608bce00e401f0a3828a007403b) (ReplayFast.packedGroup 6 0x70b4de3011802a49f4d871519da9353cd4e14f852e7824d4f76a85627b44cef0108ed108fc71208f4c0700ea30a4378bfd2a8cbf62a84b973b38b963b64aa33018aa1339c0be4624cd70d2947d117c86a01a43ff0ff845d067db9606749732f989712e4c83e39e459b1ef8599267c83e33b481b94d91391d4ccd61d4480f20388191d8c76200e428f104828d1c2d0fe00e45833398039143c50e00e450b1058dde26b43972e48509086c39644d420f2b28709081ca1a22d8206086820e160899d2a6d07e2a6907e414907641588b62e0a43e0808fd934bd0628e74c9736891592e5ce9231e4b0b2df98492a8cc7a2bf8ed1081d84a081816d1e7cbb22a9a1aa2288b9a3a6835684a8f061e79152455a0bd263d3c24bc928206f92ad25bc0e26b848a32288ef62efa25e8ae8865228c0c686a47bb4478da51c3d626693452b00b852a148853e64a452b642852a66642671e39e6d031c3d23bd80c62eea25e8ae83aa4e440c7031a02625b89d607fa25e8ae8b9a0c182663258b960b3a0562eca1aa73c8aa62ab8ab22ad8ae2807991e44891ca26381ae18d82b6450816284c8ef60dd836e6d180ae1c3a01a37a8b0a741a35a82b86060948c1e13487121ee877a8e78de23dc88a25908e5e39699ba2a847bb03887ba861470f36782ce25ba54636b8daa1c68cfe46084d63798dda21087121c388028e78f723d8a1865918d2e61e962d34bc7e65764c9703181fe32580e25084c970c1826625ba2ba8158bb286a9cf22aba01e6479122472898e18d82b6450836e3bd8c96806a35a2649461325cd9e36b91822109a5e4fb426725b8265269e23e1ca40c78aea25e03189a52dfc1fe32593e9269d46259d969a2ee93d22c0a02659140c707f81f2897a02626389a64f08ef603187e658340c707f80c672b49a72638bb22c9a1aa3b889a60fb9391263e056495898d269c1fe2698ee280981f23bd8fc22df860e34b80e25764b7f2df93d934bcd2e39a95f250794365764d2f34b8d4e6899c7e71684aa14b9c39353cd4e7179a2a14b84a270f4d4f12784b6687852e6884d2f7209a2e12d9c9d325d1aa40f4bef4c993464c64bb703680552dfd4d24a68b025334b0f40da0ae06645e732585e5070c1c22c39da21589ea52c3c52e14f9de5153c54e60e985a1559845153c54e151856264a454f666854e6424537536802e666853661149f33618f551cecb5e2d6873a27c9995269cb9a2698a6b0518dd262449a72d289ca0c78bb22c78b0e62d49933be8eb6264491357a8a2e57646935798a2e57546131589b61131caae839416b2d28f7a244412f04b801605a86110d8c3622cf418b06281522e688ca4128a6a2d08b7e1318fba37144c729a89a62e6818a05488ca9358b7e93f9002474a1b62d9904a2d08b6a2138dc628f8fca13186922fb4b7f2e6818a05488ca4954a6b2e6818a05488ca93f8b7e4958a692dfc9fe6038aae43c4a6b2df8b9a0628152232841234ba5920d58b3e35c8a692dfcb9a0628152232a4fe1049db62448d2e96483565c88b3d067cb0e0678bb529ac2922df48cb2d298922ae90d5062c18a2d2874b8968a01184cd4e689418b896818a2ec443710d8b7d062cb262c38b1e897a01e062a4fe2ef90ee21388660ea925614c874a18480d645b88c91d2c6123b88a6a1d250ef5468ee254748cb184874a29a8ee2590945e03580e22324a6b51896465a281b289b418b2ec8a0a2ab8da206290ee045412f29a812d462e2966718129461c2be0a88055460c96e35b8b3d45fc2a20af804d45bc85a7c8515b243914f333a2e1282e25a282514304f80d20154c1302d8f9a03c416b05a8c12005473b67999e22dc43332a9833105acc1205a428f322828d10cc66e10c436719b873a1ad4267099836604a426702f82651d4c7525e14ea73798ea5206c81a5634d4f085820a6834a6b0848d4d04bca6a089812d44fc05a202512f7b29cc230d512b2e8948509bddb6354826d03dcae603d97790a0c28201551273a68461353cc1229a82026ed4a633538a627d085227b44a631558a61353df927ab852a7c64c377ce9e3e1759e7d2f3cc36353435b0d682f220e49732fd89722f3511f333a2cd446df1a6f885267ab4e070d58b3d146c51a3815117146948d1c0c51a6c1443310c8701222c51a22240431468041139c51a13944cb14684c9166c51a166419f0678701444db4e1c0444b1128701263c98e1c0403b00e8701052c51a052510b146a2f5191c6461c046e314686e10e5c51a0e54c431468c4143fc51a5854ce71468ce543ec51a4f847631468761361c51a36146f31bc87011d5c7561c0431f146831d43de48e1c050ef14693f1437c51a50150d71469481434e1fa1c04827146882542dc51a8c850b314697013bccef21c04c7f31f8701425c51a8724f571468f55423d8b21c0508314697d941bc51a4d3504b6268701410c51a60a4b4b1468b49409c51a86e419b0668701408e47e1c0501f5f48701400d1a61c04fff146a075)))) (q (q (q (ReplayFast.packedGroup 6 0x3e1838210e8c723338a7e2a49e820f280ae11a8c2a78a88fe32c406f0c5864e00a8c3200e86b21a7835215486aa38a807e0e183e69548c623638d167a2806e3958e264a48a7e0a6927a05993a90a6c03a267855230c884e37f84b211f828a78a8c7630a86d2269406f00e8352193831600a8c321aa899e1ac869e38a807e1549cde09d806e0e183e60fb8e16954884e3f28a5e237829a3d28f0a83e8ff60ef87e21008dfe12c847e0f2922e78a440349d81664e943bf7378276266865e37f86d211f9e290d4c64e00a8c320c586b20e183ee01a407f193802a30c831600e86b20e183ee01f852201a407f0ef864e00a8c320c5869e6e8802a00e864e30c83161ac83be6ea83860fb8e169548c621e386aa1008d8e0d48d1638986ea4a495366c9807e3958fc26ea8c3233d875e31d8c2a32c90be430a0fa3d3844287c86d237f847e1c344030c5864e00a8c321aa9baa00e86b28c38c6208b884e3aa8d563388f861fc8c7233395364028f721d78c2a349435330c86aa3f0878e19686b20e1a30e318923208b8d8e3f28d1e34588de48286ea26683520d38dfe023847e162870e04186d21778bda52d43bf00a803a1938c320c586b20e183ee14e80690c5c03a193802a30c85d21a9869a4cd8c6248c822e0c583be5d383ee0da806a154899e14e802e8358d8e2e58c7233388a67a043bf3849efa1499e910a2c28a14e85267c94317193802a30c85d21a9889a0c5803a00a864e4cd85d230c86a63f08e620efa2c2318822e34e83ee0f993024b9947201a8eb64bc930e2688ecd0c5c03a00a864e4cd85d230c86a63f08e621a6893237590ca4a4884e07f831610083ee223806a3ad87ee30fa0ea3a18ffa404872a1fc86ce1e08849100c64e22b4317193802a30c86a60c543bf00e864e00a8c324328ac64bf83be0f384012b1c64e00a8c3217486a65ed43bf00e864e00a8c324329656174a2c21a9a22a4cd81fe0598fc239894424ed84020fb967a28ca24e42b8f460ef9505174c75a00a864e00e933630c90ca4a485d259583860f992fe0598fc22b1860e8b08e625414ac700e864e00a8c32432929217496564cd953630f803a0e183e64bf81666ea9b763f083ee385a5524cd8c328b08f2e2b195a212c847e37e870e3998fb217096792b1d3b24ca801a4ed4aab3d0853a1af4a7f54d85261549eb116ad1a616a499f154853a79b493338a9bc9229cc2680f8eb63758f1e430470f1c39b651fbd5361489b891bac6ea6e6475f6e48f566fb470f6da85226db46eb6f085226fd46e744691a66eb46bf3d09b8614b9b51180d72a151971116fce7a24c855e1d78e6239a9e1d13dc4f6636855e1549dc113ddba66f485466d244477c8855e77343931ae87a685e40471c38546011402b1d68029011c8a6693402b5ed8fba3bd802a00e80460e4809a16f910a3478d1a345864e8c1974e7559c3213d860e29f9b450e4c02a0e4404700a80460e4c6ca0dd9745011c02a3b38e92267883e2e5a12a3aa803a1b8809a49190ca4a4927e193a50a5d18cce01183de0f383761af868a1b98c96135812a247806a0e48522111898e4438e6a3989ee9111dc76706a14a40a9c690e4c4462639c9a707902a722402b00e8c5a1808ec6193889a74b83de1b890263ee8d5600a8daa1ba83922aa8ac623b809a3e18ce2253812a44746eb36a90261b88aa62ae8a561fb851e2538aee026812a1ee439300a803a31686023b1864e74b889a40983923838aed00ac60200e864e74b8d564098c0e180864e2238fba00e889a0f3836e74b90263b1a1a646b8aca91e809a021802a35591561b883760f7890e1ba882a52846eb2fe8e1e86086b645986ee1b986ea3298b9e2cd4acb3558c5a2b188ee1a78aca33851af2ae8a561478c7a1a78acb45395922124603316803a3638aca6918d163468d1e46b974e0db92f653d860146bca4e0029b465d34acb3468d1e46a8aca6d18d352b2caaa2b296b946acaa62af96b9469c5521489b85466d81e5fa856260246fb52486f93becefa6f451977829bfe1579f912dfcb7e46a9285464df7a1509bd1463dafa6b0853e6a151831bf9a3145bc37e93483521414bb72b08aba2968bb5456caae2ad80d9353cd4e776474f63598d2158874d454d49e454853e1589dad454dee214b9e15450da4a14f9a591d3c74e63550ff702853a7b84fdb60080390f8c3e23f650d714b97e941fd07e6e4856a7b9507f14f853a70350637689b7e1579e99414deee7f1852e788503f7899c161579fc940dd99a5d8855e6165003638943e06e93ed3f6db0a6c0852e6c44e5b2d291be37a491b63b853e1589dbd1d9c91a1d9493324c9c123989bd524cce5e6f7439724c8e5a0e54fcb13999a93f0db7e6e985226f44f7b4bd8bb10f2c3ca3dccf72154853a37e8e6a79b43cb0f298ba14995327ae4f733dc9ba61489b7d3dccf0639a8f571489bb93c1ce6a6e44efb6df852e6d24e7b7f09f763979f8137acb4a41b9aa2141450f348850d190c642) (ReplayFast.packedGroup 6 0xe4878e56540772d78b6215b87d200b8abe2b0849e1c18b5a293817a82b89ce3b580b201d998a196996d01dcabe2b0870601d899604d838a55440b32d78b6215b87d2293817a82b849e00b8ed60b080b20ef8b6224a84a61ce444312881722af8ac212787062d68a4e05ea0ae09389ce2d88b5e110846a12586b21b48ed612a856a66296d6265953e554892a43a873912aca4e05ea0ae5d2839255488b6552413704da0923c88f3282c90e613f8bce1e38ec265741730938171125d73615a996111ad94215a9731110d87e15a9719093c40a2d88b5e026824e03684a21f487ca11d81466438bb5036c586129809a127817a1028b622d78a5a2ae8ac21ac8ed61f487ca11d81466ac805612880da091910a09482ae26184426078abe2a98e7e293817a82b846a1258589110cabe2b087062d78ed62d8873a5ba995211092ba4d6449712584aa24a91f240b90ce1d09a02399997d12ad6ce39996fd125cabe2b087062e396ce5b296b602c86bd11ad962662999666996d63998b8d093c5860c5802e09386b20cc853e11a43332af8aa612784a639f8b5e3b5831600b9956290999a67e878e3ad95c1093c31600b84a61278a4e05ea0ae128833212599ce65e97e265599e25bc892a0c2824e1e39365125c58614f824d0c5c586026840a11d814641084a22ed424f129849e293817a82b8abe2b09962662994266584a211d9ffe5b5833a1c1987e24a86d24d440c70318acd05ec17a12a84ae093417b2ae8aa605e84a61ba429b125999a150973905ec4f60a680aa29392921028b5a296817a13a831633e84d604189ca051805513ac17a0a68a4e4a49b9627a417b05e84f6186829a29384ea3aa92922ae8abe2a9831614a88c22288ca67758fb505ec4f613a8eaa293829a4a4840a2958aba2af803a14985d20c5817a14a8cfe8488ca623c8fc61e9888d05ec29a00e8526174831602a840a2968aa61808179174c29a02a8a4e4a4840a12985d1149c6b21a6861614946a75db856a67e45272af803a1ac946a0a684f613a80aa29392921028b62296872a0c58cfa1c384d604180560138146808837e93983ee01a8eb621e898e5ef44f71208aba2a9847e25744eb33e84ea0a680aa293929210286b217444eb14984ae0a680aa1498a4e4a4840a1a985d105ec4ea13d817914acaba2938aa60a68fee0c58cda230452733e85250c5ca4e00b852a13c83151cac72a6404527149869a0a680aa293929210285d11cad96229385561ca84f265e470f2ae8aa68c645d32968aa62d3890a015452718685d2181829a02a840a2968aa6149852a13a870e15586025ce45270a68abe51a85d218180aa29392921028a5a2ae8ac22a984f20c5802e2308cda257890a11f80561c185261cad9621549735149d0e2228852615480691c3c29a18180aa1028a5a2a9852a13a86025d845d30a68a4e2ae8aa63fb829a174861a2478a4e64e990263e992a37584f20c5802e2308c7233699223998c2632ea10237d45d31749902185d0ea128824d174caba2a985d218590ea1bac4a225745275db97325d685265c646bf1b49569185c29a34e80aa1028a5a2a9852a13a972a180c1460158cfa24245d334e85d200e8b5e3b5829a2d8860264298fa27a857a00b87d21e39589180ca4e0a692922d68601174c29a29392922d685d2180c58644445d321a990902cc0b25bf446b0dd98090b0c46a66282c25ce446b2af8ac21c185d21808ec2196846a5cc86165c6465b652988a185c78e1b49525180d9d611a976d174d73611a996d162cabe2b087062a98e7e675996e652988a6728ec2149c6d23999569143c4ea5ce84f75d885565ca44eb13a8a5264244eb154856a64a44e7283898d125c53e14e976111ac0762658616436444365d86d262544032d883790efd9d63b099890e4d73a3b0976d0b0c1360b0435300b83170c5973a14897290c5c53a14999090a6caba2a9895212c894d09dc4a63a042634359809052cefa14e9061030c52e5c4406f3fc8c3100dcaaa76a855e1af402b193806e104802a00e814a030850e00d802616286b284a8ff1057c60215240c301b875a052850e009a1a600e802a01a8d2243e84f60f78e3e3aa884e03087821fc900a3c9815e9488e6a69e9971057c0c2052803a00a806e143815e5b18d2243e807e0da8d6a1048cce2f8414b1d6806e348803a1398d8e3188c5a223870a0e440c301b8ff200e407f8c3a4d60e08b6242d406f00a864e30c83161aa802a1938c320c5803a1ac869e3858c6208b843a01b8d163638c0e223a4d64478c9a16280c2098884901bc64e00a8c320c586b210e822e162806e00a864e30c831600e869e0d48e2a01f86ea30c86b26c88fc209d9b768c3822e0a6814a13983be37c8dfe1258f4a3c299463fd870e13a84821d743bf12c8c150a6c0ae6dd8c32318822e3558ce23e18cce11a87ee1d78f061c38c2a17197fd01bc03a193802a30c83161aca30e1a783521548e2a01f8c6208b86aa267806e3558ce2)) (q (ReplayFast.packedGroup 6 0x111cbbe01a40f379685c64b280f1070c44693e406f31686b20708c325b1815e3488612363854601b8762154406f1ac81c201b455346f86ae22345471ac81c230c8d22316861236388a205796c608b8b4a62480263ed86ae0b185b20ad444711185461549b55184c6b2070859b30c96c60578c41070c6b23ee81c1139c46a44f44077728522361438b0d583333ee9741070c376539415b04f918503ec76e03e40cb032815a44e81461ba415b07080ca0e2815a8b08405070c15a3b6838a032a2c2489806a2468eb607081ca1399151070c4b612f81c21d9886a39a8331139c06a2468eb608498021d3837609486ca35384ba11a876639783310e2c0ca2288eda2eea4fe1b8a0263ce84e686a83761b2859a0e2a13212e8dba6ac874e07282124c5459b03284e686a83761b2815a2ee88a28098f3a93f8eda8b089920e288a21b8a13212e8dba6ac874e0848865139c0ca2e68a6a454438b0328b9a44e854e1c040cb1ca870e2ff83d603284ba2ec859a1ae40cb0f5870e01484e6190a0262ee86fe0e28eda2288f0e056a2c240c80ca40d903e6248e5e18788661de93ce26380e206289921a483f1139cb4a054863660340cb8b0815a1c38eda1bf838a184a0260148bba0f58bfe3c386be2d281ae1ce84b6187918a16f888a03284e5184ceba15a885a18496091cec70e0148eda2ff83d68b0873a1849bfa2638eb206283311cec5667819a523ac82024c546ff1ca870e22883d62ff8b4a3c387a61ec87b61b186ba12e84b640c920a0df82528098e5a190983640d86fe662973a53196d5184d0329368e5e1848e6d1cac70e056872a01488411cac3d61c390421908eda056a2c20e28866014880a016818a400470f056a2c21b9ceda3ed432b1e9a106760415b1b983d60ca8506056870e0fb837d1c3c6e60f5832a3c3806a1bf8de90cac6e62ff83d62d28f0e1af832a22183ee01a86ba1ef8b721bfd036158856a5c4432b0ca86e71b9814619386eb192854e62446e719391391afcb620d58de916bc40a002452b14a85ad136d256136424f021813e09346a75e4939119cc8d6515466b5e89539198cff200d465b2aca375195c8a22ef8de1185c8a23888d8d180d11e33385e632943a30e890fe15a853e6e345eb7839a55176cd5237342db47187e247d42b30ac82da6b540170ac80160b6dfce24a9fd50acc2b26b4892e7f442b324988b9071c1c61958c3a15a82d9071c66a0ac413b7a19c96790813a17680ba32081c66539a9d174c5ea86285d27d545eb86285561489ef1174c53e7a3428b0a2875d16ec0d284c45ab913801a25d458b44685aa1b9455f0fd9855152e16e581454302d8f9a6cd443735d8029063c18e10d452b0518ede4209b45149ceca2d29b45146c15204f866113fd6224ea80e24bb426f76d83ea0df8d5208b834e0768c1a09b403700d8f4113dc40a1049139111c4466ed44eb29f87ed12bc09a44243bf41483be14f856276e44ab19c92d9101c1461014403485840218941cb0729142158852e6a244973388d8d11fd5de06d941111ac85a01a445b2c88e81110de5a7af9cb63ec9fb9101c33a3ed44032868a3259b43ff1f687e647543c32cc8cf27b5894d0efd086414439322880690e2d1960e2856a1589b510e2db1e77b4367070a436052433b8c28519052c14a63d433717a96050ccc64e58243170c58332150856a7a643336df853e46443177a99bda14e9f790bac12696142c32fb927909dc49e09d429b1daa11d0a3c4be16e415f057854a154855e60e427b0d2a4b609e8379093c0be01542470baa33219b836611f83c105cc7da41140db2e28a65031cb82268a5463b38ed22598b6a37b8d3a0e091de05889a902cc7768c18e0a33d864e52a948a1e88c1501dc64e1288172127833601d8a4e05c80da09792fe16184a602c8376091824e14f802e8c58cee031424f05c80da0dd84a602c80761278a4e05ea0ae673997a67896f25f8892a0c29395091c0761278a4e05ea0ae66296d60ce999624a9395036c17216180b210086b21a680da0cc83161bf4173293817a82b807602c8a4e2d689ce59587865d29762262975101dc64e01d80b33188476129849e10280b22958a4e2ae8abe36b91aa3298c7a38d40b3129849e2d78abe2a98e7e37496a501dc0761a68b620e08a4e05ea0ae01d869e5df8b5e3b580b2127840a2af8aa602684a61618e7e14f802e11d81461288bb6091a31619381372288fb502cc076293817a82b869a1a78a4501dc076655824e2d8999a02c802e0e08476627828e127997a1b4856e1018a4e05ea0ae673889e1ac86a630f8dd604d87823f38fde82e8fa642e81723408f2a5ec428f2958c8632099f66788c560a3417362780ba116413737586d23f1904267d97b232185f602e83fe3409d8102cd99a655849e65e8a4e05ea0ae6738b5a2738b622d784de0a6878e1f4803a21a882101dc47612881722d68a4e05ea0ae09389ce2d88b5e110856e00b87d21ac8ed601d974a5ce9732) (ReplayFast.packedGroup 6 0x3aa8c22158853e60c80c62758c92105840e7679d923208cb643090ce401909241c8d4228e8d0a2ea89da49990761e487f1031ce961d99cc63698c0231c8ca232d82ea76490be157a0da27d894607284d23f58736203883a35340c333e913102ecd9235d83a502dc91e44c409304782120f8408300b8fea14e80c101ed8020694073118959220a88821a894b1018cdde1a28e2e1a586f9017cef6013a25e219404f8098bba49ea4fe228804e3b6a30a37b92da12a92e24bb928a4b196b20d08f6e33091de4bf8e1a74593124069349013e0262ee927a93f88a23558d6a4b692e24bb928a45282ce013a05689789a24bf93123b38b8222d872237b90aa0a180c6303404f93f928a0b3a0264b88b0622892ee34e92fa23492fe86b9312284896a23d8a4a2e088b60e540136b29abe6848d0635240074829a45000c06a89786ea000806a001884e93f86828c284aa2109f91001c06a00086ea3bd92d9000c0027ca9fb208882160899bf272d9ac675f806a0f49161000c3ee01e9ac612f9fba02d9cb602f80067968c820009fc602080626fc9fb275f82527e484a277f83d601c842e9648f823e58782836a0fa42284b67de86d6676805e0049fa619780927d8867a01340b702080626fc800679680ba0809ac61289bf277f83d601c84be12d9fba7de80f23e0a0da676a2367e486ce1b49f621e98839020c0626fc80027f1807a6b184a20f5863672d820a7ec407b0189bf20879fb1018c00679680027f186ea6ac9ebe75f807a6b180b60209f7a03980ea129809a7ee8392320910a72d83766a79cee3ea80620c28f1a03b891e24a80fd03ac07a02080060009fc636c84d1039c0067969f7a02d80027f19ab27af858677f848672d82527e485d61b5844e4708f9d020c4ba7ee839201e9ac675f9fb20009fc66ac9ebe0019e5a1ba821224b9cb60949f9217597563eb908a03a9dfe12b858501edd7e00180027f18db201a88a212d84a27ee9f7a39a9fba7968c8202180027f19ab27af86ea77f8c2e11082524429f927de9dfe17586d65f28451017cc2e2488cb5001c48a6b186ea7ec806a08782126fc9cb675f83d216e4003001800211da475001de5a91d82720939ac67ec80021299fba24b805e72d89de17d8bc60019631017dfb20939ac600084a67ee892e1279f7a09c80820399bf20178f923f9854217c9ebe1b48079039c00209c824e6b19fb21279f7a1ba999a6679a1a04c9ebe49e80e60ab806273b42730939ac67ec8002666999e08782126fc9cb675f83766869cee1279ebe0189f7a0c280e5093c4a200040ff82d9fa5020c61a000407b7e49f621e99041019c09e44240030199ac601e84b60199ac601e854603f80666b1807a7ca8bfe44e84c277f9fba021851a1ba999a66785c60c8a2d62479892000407b03f80666b19f7a02f9dfe1ba999a667808273b807a093815209c827e8ca80f210a9fca3078c467e9894a95080928b78a7201382de12f8c8e0cb8bfe0db89f109fc0666b180fe1269e5a77f8f82836928e45a42730939dfe0209cee01e80fe0199ac602f9fb21ba9fba30b8c768c48f8e3e586ca3d4908a32d891e2489fa60248c6623aa2de0138a5e0c182720a5424f77f808273b807a2c680fe0199ac67ec86ea0f5808609382721079fba30b8c768c48f8e3e586ca3d4908a32d891e248a2d67e9830631988ea2978295020df7a0199ac60b89fba0d78f8210780666b1808a03f80be364849a0139e5a09c827e7d886d212f9f2a1678f9e020a0a62f2435f0b89fba0199ac6836849a796808a7de80fe0d786a27d8866612f9f29107c4be44e435f02f883e2c5841d0b8c0fe0199ac67ec9dfe3648caa30b8c760208f964228cb232d8d8a0d79fc9020c08a77f86ea108842a01c80826fc9fa604f927e0dc82ae26d8ce68dc82e1107c04e09383d50d7c91e24887967e940f31079dfd019ddfe01980f27ca835e173848e1329e5a7de841e77f80fe3e0a0da4a388cd173dfb27ee8c2e2a744cb03c84ba7ca435f03c9f2a7ec80fe36486ea666999e17385de05490422d2980e0d784c9177ddfe1239e5a0199ebe0f580e604c84ba7de40e71778d963ea8f1a34480b603b80e62888d99173ddfe019923503ccd921818dc203c80fe181851a2ff913a1ba999a66785ce79691d24108f362d28eca6d1a0f5173c6062ff9dfe7ec82260198c1224789267e98c52027855223a40f31818bfe7ec822603f80f27ec82261818d921bf85ce7e48cea75f46ff7ec86ea3708cfa6e591064a741330c29acd03fe47603f9ac604c9cb61229fb279689de3408d126a69ebd03fdcb603f84870849fb103fc13272d9dfe1ba806a2ee927a0199d7e0dd9cee0c29f7a12e84867ee9e5a30b80fd0fbc06a0fb9d7d04cddfe2ff9cb66fc81327ec820a1bf9ac617d848a79646ff72d9fb26fc820a04c86fe7ee9fb272d85f61239e591bfcc2e31d892e61b45f702e85f649046eb75f83ea01a44ef82d929219684ed154e05601a45471249e59))) (q (q (ReplayFast.packedGroup 6 0x193801a00e80720518f6501cc07a942887e3bd800620b864e006809a00e806a03180ae1f4869e3b685d23ad8e628c1806a70c9d5619c968e18381b201c842644240af3bd8006102a50a193807a3a6843e2a3882e02b803a01a884e333863236f8ca236880e6148855678c9c724008629039c06a00e80722df90023ae92b604e81be4a240af3a88b66102919e4848b3d01ee50a21f8ef6001882e20a864e00681621ff840a00e802a31889be26e8fba0db837611c80ae03a8aae2ac92f61eb8e9e2a38c0a0398cce1798602467a07e0379c327559002183807903ac0ae9428ef6001801a3ee802a0db847226f8376318887e193840a2a080e61eb867e33f802a0db89ba001882e00e8bf62cf919e70c9d56400860e5e2978e6d140e71f48e9e23c40af006836e00aa50a26e8c6221f8ef6001840a08380ae1a787ae20540af9428ef6001840a318801a00a836e0838f02395882a3ee89ba26f887e20b864e02681621ff87d22878d1a33185e62cf976646780de03b80ae001803a6ec806a400807a148860e71a9c4a75a9c6d01edc7e7229c927139c8e71e822a24886d23cf93f6550a146551401b193915e1d6889a0f780ea1d6a50a001882e20a807a237a4d60a186b28c18f2e00680e6557968e542944e59e98422e1a2f201a40e73cb945603c950e55880e690693c503cd67e739907654499ae559401b01e80061d6889a942801a20ba4d61aca30610988d503ac75a001807a93586b28c19c31006c02a03a807a0069d2270c401b03a875a00e855a942800620b882a01e801a16887fe03c80fe5d98cf61608dbd03fc06a16884de75586721df860e06c839e3dd8fbe17f86d26e8856a7bf40f312c8dcd03bccd22fc40eb00e85a2143a50a2e68e5902cc152603407b29d8005006c00619e866e1a3801a193803a223832a168401b001864e00a868e1a6866e19e803a223832a1ea87ae0d4923226c8e4d002cbfe44e854e1928529001c64e0028436001400b941807a001800a752887e1ff83ce0f983de318802a00e884e35680b2006806a3908ff20f284b203a40b31028d668b08d7a1a787a2212407b001800a75283760db887e01e802a26e840a356863a8b492f501ec7fe0f383e60f7806a00e884e204801a1f89695002c03a193807a02c800a21f94e5002c006002864e01e8c3203b803a00a89ba26f851e00b88960dd933a6d18ea61b140ef00e802a30c89ba147802e5399b463569af102cc07a193803a30c800600a89ba26f851e00b800a22683764ce86c26d1407b00e8ff2001c64e03b803a42c875a22683ce2239d2e01e800644e80f28c1869e02c884903cc3ce0f787fe213801903bc64e00e85a22ff8fc636f8cf603c401b235881270ca38a00682a65ac8f6a598407b19380ee1d6807903bc03a3b69772437a58e301407b74b913a13d8eda01e8ed231a8afd001c64e00183ce7524007001884a94140c7031853e1489f11001c03a1cca3b25ed80ee032800a03f80068ec80ee16588823f640ff165888234d40073b78cee1c2906e1af800503bc7325ed83ba00e864e22683de37384b201a8cf603c80ee3b680eb33e80e903cccee3f190b241084820719d5503bc4b2315840a33e8cce03a8aa230340eb5159c322049d5618f817e138860e0f69635039d5624f1871e5a340c779b85567a940bb84a8356632407b44e9d4a2238eda1a783ce01e884a1198e521c18ad6453407b168913a752888e3228ca21359a6e00e806a18c8c9a5ee8eda1a797720f783ce3b4884a2d982fe4628d4601e85221559ea671c8e6a263407b01c898e39a8eae79b4073725853e71640632bf80623838ecd018cafe2788ed100bc0b600281a6031818606880e603a802e0f383760db86ca2c686b6387807244e85368c2888225c8062353949a16a8f1101cc0e6031802e0dd86b61b2836e068818602d800a0698d6226e8ec643181761478072220806100bc0ea03980c6068818602d800a234807a3588d82337802e2d8a15e0dc834e3838b1a1068b3a33883262f48e522458ade2cd8b9e041996500bc0e602d807a22680c606581a626e8d82358807203a81a2061800a00b837a0a88cde2248e923b1883e1ae818202e8ce22f5a42a11ba1b66038bc2134402f00b90c503acef602d40e71d680b5031cd760f5407384a8e9a0d58071030dfae7b7852e784402f098802d02ec73652686fa2348ece20f86ca1ae8ce20158bd20ab86ee3bf89162cda1e102dc1a635d915235d83d606581a60328e2e068818622880c21d980ba0efa10a44ca10e3a5a4a203180b67318da66008c0232882ea0fd89f625184d21a580e902dc0c635d81a60f581960308766843913202d81a2061a3e222889863aa89d6324a0225fd84160398cbe39a836603ac73620e8d4e628846a56340e7105806a43090ce401907228e98024999bbe62887f1031cd7606983d606580c21d980ba0efa10a92888b222880ca38ca3e25a18a4a47a806a843913202d8e2e37b81a20618986) (ReplayFast.packedGroup 6 0x57a40a32ef805e2288be63188c5a35a80a22828dca809a08a12d976a18585be03540a30018c5a31888a236b8c32070a522343a25e0628e5e80980a1049c40a3a48c0e3b341032288a3e03bcd8e2e68c4244d403f00f825686a403f81588a28f482d207e808244d8d5e1638bba3728da2017808681588a28f4804e8b5812a63c849293f803e26b810219f80ed040c0068978842040880a04188060164103041883204085c9041c00643b94e1040d12e20c89220859cbd020c8a22ee8f39015d0f6069857283c400b0158b622d58b6e02d800a26f808230c835642d40830028d5a020810233d8105040c00604d800b02d8102015835600241030018056228977206b40b700180820158b6e2da8b562d888a202d812604e849e128865244a87020d583720db81022109182758860a4e48852483413b04980b601588a20018b6e2da8b562d8912a1c0835621084e6353412702da36201540b7001808201588a226f8d5a35d8db602d8fb6041c6da01c40b7001834a0d584e62108661020c00601588a2102841202d806a0d58225015c192015810604e812610485ae02089b104ec00605e800e26c4127064810635d8d5a317805622881561948db6061862e33489b28d581dd041c0060648d763568c5e01588a20838106049822208a813a104876a01a814a21a91fd04eccd22a3838202981520a3813908acc5e01a822601ca30e0298151089c0060ff82d9088c00604d8191049c00635d88a20498c31041cdb6041421f1da85ed083c0060648d76228820e82b8d3e0018d5a10285b204dcd7604d420f01582c68c34193001805683c8192228a10a06bcfb633d86da8b08dce09d8e26128865a82b419301583d62d289c9055d6c62ff815e26c41532ca862104ed9323f48795049c1523ed410730ca0f22288ff20548139015c19601540f313d8dda3738502371405704189be22880561028c6e03c81262bf8a8e055849e12984a2061819238985ee8d7419339f865a73241870018fb5055c0062d48b5e3718d2a6bc86e633d876a2e4412726f810601580f204993760018c9a327a1e21028b5e02784a2403a0ae1bd818644c88762f481922118399049ccce26f8db903cc1062d48b5e1c080561b68c6e102810626f88a203c8dce0018cce2bf8fb503cc00601586da26f88a21b9805631b84a212786da102810602788a21ac8dda1a78a7223c95928d789a22cb90e200184761279f6601a86062b88ab6102816203c915a06b815618996860498b7680041571278006189812628995f21f68eea571412700191ea20e854a04987da56f4127001958e58084e20559e9d015c0060418b522d789be0328c6637680561c08a7202da35e2ca8e35015c0060418b522d788a21c080b60158a863ed4057061800626f80ca8d78cfa02781062d78b521c08c6637680b638d876a24288a2083894204984560018056461837a0fd88760d6893e61d420f242a02a25784d201591860bca041041c9be26d809e4bd820e2ae8a5a293817a14d821e104814603280568d78106933421f083821e05eca4e05ea0ad087c9be153825e466420f00189b60038b71080c0063c541e300197d5077c0062e884cd011c046255804d071d1365dc41a38a08e322a2a15e43488e505dcb663b441730018eda37b817223195fd05cc0064b694e206b9772368890e3008bf628a8b7a2bd891e3b48e9a563a06e45c941e078879a05d82ca46293924d2837a03881620eb88be69841132d98ebe3b4816644d40731da807103fcc0e2e540db284896a2928aea22d9826036404f00180fe068921a56681c658e8bba228939e588811264d834205c96423b896462ef804e63fa20258b8aa23388b82077962a2688c96408954e1f685e1077c3fa4518e8a4084173071a25e58e411307181de58e40ff06881728978bba4e7921a0d5811206896421c88ee25918e9a3b3a30a080a1aa06280fe564912602e8a0a1a582524e242030688ee21e79645077e4fe50841130688172044a25e590411304596463b881a1040e0fe61881120408a91071c1a22e9817106fc60e06e85c1068c00657640ff3458c5a2cf8da22d280fd060c2ae091417f33d876a18684d905dd1a20b99816077829d05cc00658e8eea01a81762a5964205c959905dd63a3ba964200189624b5408f021808e2ff41532718bfe34c841235b8cd22d9a30e01b80a60548cfe331993262a8b2a0ad41532d48b5e3a78de904ec0063a68fb504ccde637686c5011c72e774892e0118121047cbfe445913903fc50a28740f32a4828103bc35628740eb0018669039c17201a40c72ee88a24e940af0b3a18500edf3e6a5892a7cd402b21b845e7c1401b30d9e621719fd9001d03a1d6801a00a88a21938005006c01a193913a2ff814600e864a1538526226407b184a4d5001c006223889a006803a0d5807a1e986b61ae837601b8bfd01ec88e226801a00e851e44e8c3223b802a43183761eb86b501cce763a08e462bc401b1939d4a006836e)) (q (ReplayFast.packedGroup 6 0xb081f272b892672a415706191368c281235be95c5033c956048804d017ccce26b401b033801a01789624c440e724a804d017c05e3958275033c05e4b182b600680e609d401b00682b5011c356109837900dc2be0218385006d3163b9805e4c2401700d805e005801a01180ce43c81ce09b8aae2d289fd033d13a09683d500dc036020e026013403707f891e020818a00d4083011801a005913a0f58082495403724781fe011801a005808a0c1861e93f8036020816a0f54037247804600680164958bfe067875686a8dce0dd8035022cbba054404700588a2011818a02280ce2eea25e073805e05580d6054804e32b80e20a59a566bb9abe1588eba3e24157011808a073815601741cf09b83ea8c7916d055c1562ee80ce011818a228804e05480e20a59ae9055e25e2ee80ce013808a3688d9e8158046062841200680162288db268da4fe2efa1aa2ff881a01783763bb811605581520388992313a0728c987362a380ee5b84157013817a0a7815609f896d033c08a815801a00588a22408b1e8929872403809e2ff408b0118b9a022826e0fa90f22328f5a81e408b011801693f808a2d292563714047006801644ea4fe2ef80460729255011c05e006801644e83d6228925645486e2084a1321d3401b10280162288b9a006804607382420948586370a4fe3678b4227ea13245880ce64584ee01380a20d582922cf425309081ce93f8bba011801a00588a2815a1aa8098dce4a4991e094804e8b5856e028a4d61a687c1090c1ce006801617641cf011840a0b881d60b7809a09081ce2a482a20de42df0b88046006801619482dd0b8c046006801622884ae0b784a26458016006804622884ae0b7849e128805e897804e82d812236e82de67f83a20c5907e28b886a39a81f90b7cdc218d85a1011c01a0058046373400700183890b6c0060cc42cb00184010aec00611f42b700192d90acc0060cd42a700196850a7c0061a442970018911016c006016428f00188090a0c0060ae427f00191cd050c0060504277001862509cc006380426b00191e9098c006649425f0018acd095c0061a9424f0018801092c006485424700189ed003c006003422f001920108ac00647e422700191e5088c0060fd421700195dd083c00650441fb00195e1079c00657b41df00195f106bc0064df41a7001957d064c006505418f001938105ec006579415f0019379055c0064e341530019391052c006561413b001957904dc00647f4133001961104bc006210412b0019419049c0065004107001941d040c0064c840ef0018845035c00658340bf001960502cc006563404701180b202f856e001810e0d5974102fc00601180b201d8b9a04383563ff974102ccb661d240472288046809a0b6013801a128810e02840470068016373401b2288b9a006874a2d68b66011805e12c84a604b809a4e64047006865212c83ea09a401b315840a00588a20068d9e36c8b4286a804607582421688636964818e0d8404700688a22d08d9e315840a0118e06964404722880160068db24c185a1006c0161298dc5005c0060058daa86a8a0a00683ae210804644d8e9a2ec90962ab89fe2da9741011c006006801636aa1aa28283ae21188422288c4a19ba25a8a689fe3638b662da8bb21f48ab219b873610c82fe45f403712c84c21b28cf613084b281c86b5006c01636aa1aa8098a0a3128bb22ab8b268a6801a02f824a130a29633384b200d401b0058daa2ec8aae27f897e2da8b668a68aa62828db62e68bbe93f81e664780d2011801a81b96e219f87d5011cb6a2d991365b986120868381006c0060058daa2ec8aae27f8b661188bbe017a4fe2c9a25e809804e36d8046038801a4059391006c01636a8a0a2efa4fe2ec8aae27f897e07980d20178b26897a02601388a236d810613f8a2e0064047698810500dc6ca14286b5005c0162da8b662ec8aae8a68aa693f88a200d9916815a03a0138b9a028867601184625c2882615d8dca368867e31f404700188a200d9916013a05680ea4fe02880162da8b662ec8aae8a68aa62e6884602c8bea0118102209857689e40b30058b662da88a200d9916013a05680ea4fe02886762ec8aae8a68aa62e680b22098c7e15d8da217995f902cc0065d040a3001812221080b20ac404700187d21f3868621140172ec8aae8a68aa686a8bbe93f88a200d9916815a03a013a54627f8a0236b912202880463188e060018122210801602cc85a44f40472e68c3201183766d1813231f40a318da59235c8e05022c0b2281403f37c892a13a403700d88a2815808a00fa3d210285920208656306825613187f5022cd728098bbe02040372288bbe00d8d72815a3d20288bba187925608b8dca30c8da28058c7e935808a2ec99722ac86ae1dc40a3186803722880a200d840a1288dca3458da22bb8126363403702888a200d8dae3458c3205780ed00dc00681588a2028a3d2013a1aa2ef805e2828dca822825212d976a00d814a28b8862) (ReplayFast.packedGroup 6 0x2a88ce200281de324824a00a80128808aa233881d256b82b20758bdd002c012007802202ca20204d8aa2002801a07480920ac824a0128a16144826a04b80261389ec9002c01e002824a09a801223482a62b981bd002ca26004801e23482a62b98b7635d800a215816209a860e22a402b2438da22b98b760068a322368166427904e044a372283804e05c88b634e90a5008c01e01a87da048401f00491363b68176007803253fa202383802200a8aa226ba5460b24033007972200491363b68ed242380f2092865200682ca28c8226268402b44d817601889ca4dd8586015401f49580120079136055845e21b8eda3b48e9601a881a1a786b21aaa30e7bd857a099402344d80223b6401f00491363b6801e00680231949db64d286b22ff401f035813602c802202f80120ac83c6054a2022be801244d8ed2423824a2de8bae4278cc24269056068801208a822e44d8eda3b4908e0928b7a04d8e8a37b81763aa806a0a9898223187fa013900a35181de25a80f609a89e60d188fa007402300491363b681c60de86a207680b23b48e923a5802a00c8516008812e1e240230de86a209e893a394837a0df80960bb80228658d7d00ae20200440230ed837a0348159004c18600a80ea392a35601a8022011807203e802a03a81868f9804e1cf845e2168012006925a080825603880ee0be80360239aaa0eb9a2a06e811a412966d046c186008925a004802a03a804601a807203e808e8f9804e0068256038873e072845e050857e6ab408f1cfa3e633d97aa3829256186875265c8c7e02340fb1f687e656e40370d29a3e0ed80368b540ef088812e759407300a80ea06180468f9804e117806a216801200682020608836095816a06c91768e7402b01a802200a925602f87e65a5402b1b380120068202061802a1838cf61da861a65a8dc900ac6ce0088186395806a02f969611787e633d876a1bc861a7c38c725c79dc1004c1865f0818601180fa095807203a82d6072825e00481e22e0845e21b806a216865200890aa5a582861f987de76d8ef256fa30e03b802a5b886967d140730118012117886e0728652061a3e61cf85320509f09011c0be008c18604f80220138b2a33c8046194a1160aa8b1234585fa0048cd239c8d162ca8a862bc82d20534047008804e061811a078804609583c20ab800a1124047008804e06180722a1825e2dda3e603a845e3b9801a0b5804659d8a2682680de087411b06180722a1825e2b98022013a3e63b9886e0068b2a080804659d829a06e8e4617086f101cc01a06180220138cf22ca820201a8a868f9825e01181de0a68ad239186f218381ba2898ae62dd8bae04c909e42b8eb63308f4627688b282a8745011c022013818633c8b2a04f897a01c40230118a2a28d81e200680131948196004802230c8bfe066a2720c7404701182560a08046095825e0618b32080a34a8d5948a37b8ada03a98520a1a366046801a29e83c605ad70e0414047247818605a8046038801a19481ca097818a078801206581c22c3418b5f088c505ac1863d890a28f38169011caf6061818a072825e2dda3ce4278cc207380460a1830e5f18a6d073c25e8f390a22478186078814208f8935072ca8606140470808b768f390ae3d181ca041804644080b1072c34a3358fa20e0801a183a21d062caf6061806a3b9845e2a1a2c20c3831a0978dee0a182d60b388c603a970e07888360d295ca1f68fa105aca86097413f49b8135033da8214f917a7f840a76be89267f9405b24b89226b9853e69f4027009805a0a3409335d800a9288ed1009c7ea0a340230028199004cbbe065801239389d235d86b28b08185004c00a00487264078d525fc8645004c00a6194003000809212e848e00481f26a94013024816a01a400303380920088002004806a0099a121599a5211d849e0629aa5009c06a0048092008813e01a8012024844600880b6005816a0098b1e25796be36e40270198026029a4d6141413f0f58476127818a0c5401302480b6024844604f84a6004413f02784463f8802200681ca442874e0849151008c09236d8021024c446006895a024806a04f88a2005a4fe1b881e9024c44602440cb82d80ab8a09291024c4fa006402301a8022228809203385522384093033802602780a602a80920f58dba935a015024c0ce02480238098069004c0ce49580b6008804e82d8066009809e00480930738069004c0020fc888a40c892e004406782da39288e80c9008c0ce49580b6024855201981fe008802602981ee00597f609c41ff4a4a5a283b8c660324093033925602d801a154929202484f267c80c9024d29202481fe0fc8642084820a68441ff96880260c74093024976907cc18a01a419f0068016400418b228818a1c4a026067a0b613441cf228a05680e419f033818b36d8db201a80020058bbe05a9a666b29abe34189de68ba4fe07c40130049a5105acdb62efa05622892561298cfa032804e8e0801a03880162eea4fe))))) (q (q (q (ReplayFast.packedGroup 5 0x9840531e08245013c3560084043935802100ce30a008c03200880064cf952900cc03293f800500cc04e04986ce0938006013802200c88a20058042020813a06981b634b404f0088032001871693f801601080825029d2a56a40230018022052803293f801602081260698b02006402300c800693f88a2005940a09295aa0208022006c01a86a40470b1838100cc0324dc4043816801b0fa801900fcb86036403b2ba8a9900dcb82081400b002811500aceda009c00a44d401324788e1003dd2a2188109000c7e6000400b00a800a5dc8ed23b68e963a6811e1ac800e43780060de83d2009812e298400f00e800b0048ff2002802a0d492320048006014800d004c00a00a8011002cd7600240332ee8005002c00a021803649f80062eea026187400b00a800a13d8ed23b68e963a68e92047803200186aa36f80161ee403b00a8cee168400b001803a000803e86aa4fe0db800a3a682d9002c02a6bd800900fc03a00a859900ec04235d803600fa31612b80ca02e8006000803600aa02693f804e067802604b803a1489c6500fc04235d800200d802a10e8006809804e019804600f8289011c02a0048ff1010c40a3558cce03f4037010802d00ccc56017402f86a800500ac03200d802e5da803600c802e00184a6128a026228804e82d8029010c3ea00140372d2804200180322e68ed2348807e43e836a3de403300c81460ce8fba00cc65200188a20018bba00c8036011a0263ce404736d802e011a0261c6404700080c2255804e6a0852e17a403736d8b9a01d84a202684ae00da47a043804e82d8e9a028403300b915200c80461288036013a0b60338001012c8a200140477b79fea14f9fad00cc4a6454402b000803200a853a6a040337eb9c0614e9edd00bc04a00c804e35d80b62708b4a011802d012c006897803201386520068a2228b8bba86a83d2005879e4e88216509964e5c1959d011c4a61288002016918e029892614f9ed900dc4a602a895500ce026001402b7009a167018956039402306da38e74a8d2e419885e3d18235007c5a650a401301ea129003cc42009812e162400b009812e1014007001a1ae0044007004800a8438e9a092a12a07da30a0d5811637b8c5a34e8d56003981a12582a6001801a05996f60138906332801e93583b21a895922538aa63ff401f003a256332890641a894e0218aa60864007045a30a07da12a3a68652074806e001a4d5002c02202f8012007802223482a68808136) (ReplayFast.packedGroup 4 0xa803237b805200d81ae07985b65ac403700980320d080220588006005801a64f9501008c02e0dd8006020801260880020588bba0068a2201781b601580228e380e24198f7e3d1823200d93ba06380260c08031015c04a01780020588006020801a01580c60168179015c04a006805e06d80060208a220588bba0098032015a15a3cfa2324ea405f012800205880060208bba93f805e50c8aea0068a2222d816e8e180e237b802a4cb405f00b83760018082004982293f9449004c04a02780126dc8c669004003012802e0dd8162001808293f801600680020388b060178062064820e05b8b8a04aa3ea1b74063012805e00180820068002038816293f801601882ba085a23228881aa23d8f3e2d18479018c01a001808205880020388022001805e00581dd017c006020801a000816293f80163b8805e016a25e59c405b0388059017e25e517405b28881aa23d805a2d19a69016c0e241790663d88f4602b887208e400300b837605880060208bba93f8016006805a000804a4ea93324eb80238e3a1c28e540030378002008405b012815e04081ae2e2a38e416904e90f88b222d9822063402300180de3aa8bba05f83a9006c01a001400b0028021015c782)) (q (ReplayFast.packedGroup 3 0x2800e2c182ce0e39d2a50d8b020a1871232a80420d0881e1f181fa38e8459003c00a0228005002c04a0068006020801200381b62ee93aa8e390663df8302962800a4d7933e0ea400f06d8a220388b0600340130018016077804a00480060208bba93f801600696524eb8a2e0388b0600880524008109008c04a00480062ee80164eb82ce0208b0600680e2594800201380420a183123d78cc20bd804659a4013001a4fe005943d000c00693f80160088012000943d004c04a00880060059651000c0220018002005967600180820068a2e008802e0dd80126088bba0058026) (ReplayFast.packedGroup 2 0xcf8029003c01e038802e003944100bcee21c8907a5114027012801a03880264d2945e50c944a0a1872241e402b001808200680e2008800a004a4fe005801e00a8b0a511401f012801d00acee23a3803e5104023002800693f8105003c8b600e82f5002c04a001808200488f6000801a))) (q (ReplayFast.packedGroup 1 0x20801200294324cc80e2000944a4009849000ca8600280062eea4fe4cc8006815802200280120008006020a4fe006802600382860108382) (ReplayFast.packedGroup 0 0x128006005801a93f8bba))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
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
  have Z1153:=zu 22 0 [23,18,30] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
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
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  intro h16 h63 h64 h78 h84 h87 h90 h94 h104 h110 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31548 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,28,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1573,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1573,Z1573⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 57 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1076,(R (R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1076,Z1076⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,27] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z354,(R (R (zp true [31,62] [32] 0 0 (by decide)) u63 63) u127 127),Z354,Z354⟩,⟨Z1172,(zp true [31,47,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R Z2044 u104 104),(zp false [54,57] [40] 1 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2973,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z559,(zp true [7,47,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1409,(zp false [3,57] [46] 0 1 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3322,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 35 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u90 Z926 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1622 u87 87) u127 127),(zp false [17,24] [46] 0 1 (by decide)),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1105,(zp true [26,35,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1867,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1867,Z1867⟩,⟨(R Z2755 u56 56),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z381,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),Z381,Z381⟩,⟨(R u120 Z1242 120),(R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2075 u56 56),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u84 Z1444 84),(zp false [5,30] [40] 1 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk45.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3395,(zp false [23,30,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1019 84),(zp true [21,28,41] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1659,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1659,Z1659⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z281 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1131,(zp true [28,31,41] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1939,(zp false [27,54] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2777,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z455,(zp true [7,14,59] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R u90 Z1290 90),(zp true [41,59,61] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2203 u110 110),(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3103 u128 128),(zp false [20,23,51] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(zp true [11,31,41] [] 0 0 (by decide)),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1466,(zp false [6,20] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3488,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1035 84),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,(zp false [20,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z321,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),Z321,Z321⟩,⟨Z1154,(zp true [28,59,61] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R (R Z1990 u104 104) u110 110),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u120 (R Z2889 u104 104) 120),(zp false [17,23,27] [] 0 0 (by decide)),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,28,61] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1357 90),(zp false [3,20] [46] 0 1 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3176,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z776,(zp true [11,47,59] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R Z1513 u94 94),(zp false [9,20] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3545,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 29 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1578,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1578,Z1578⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u84 Z181 84),(m.conC 2 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1093,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1093,Z1093⟩,⟨bk107.1.1.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z360,(zp true [35,47] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1209,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1209,Z1209⟩,⟨Z2050,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨(R u90 Z2982 90),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,(zp false [5,17] [40] 1 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3351,(zp false [23,27,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z958 u20 20),(zp true [14,47,61] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1626,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),Z1626,Z1626⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1109,(zp true [26,37,61] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R Z1885 u104 104),(zp false [24,51] [40] 1 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2760 u56 56),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z387,(zp true [47,59] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u94 94) u104 104),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,26,35] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1448 84),(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3417,(zp false [23,53,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 44 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1023 84),(R (R (zp true [21,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (zp false [18,39] [46] 0 1 (by decide)) u104 104),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z287 78),(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1140,(zp true [28,35,47] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1959,(R (R (zp false [29,39] [46] 0 1 (by decide)) u94 94) u104 104),Z1959,Z1959⟩,⟨Z2787,(zp false [17,18,20] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [7,21,31] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1472,(zp false [6,24] [46] 0 1 (by decide)),Z1472,Z1472⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,20,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3495,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1039 84),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1771,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1771,Z1771⟩,⟨Z2662,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z331,(zp true [28,41] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1158,(zp true [31,35,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R (R Z1995 u104 104) u110 110),(zp false [33,53] [46] 0 1 (by decide)),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2893,(zp false [17,23,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1362,(zp false [3,27] [46] 0 1 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(zp false [20,30,53] [] 0 0 (by decide)),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1517 u94 94),(zp false [9,30] [46] 0 1 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3555,(zp false [30,33,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z905 u20 20) u26 26),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1586,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z186 84),(m.conC 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1097,(zp true [26,28,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1849,(zp false [23,51] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z369,(zp true [37,38] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2056,(zp false [3,6,20] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u90 Z2987 90),(zp false [17,53,54] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z608,(zp true [11,14,31] [] 0 0 (by decide)),Z608,Z608⟩,⟨Z1432,(zp false [5,20] [40] 1 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3372,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z970 84),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u64 Z1632 64),(zp false [17,54] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zp true [14,26] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1113,(zp true [26,47,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R Z1889 u104 104),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2768,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z402 u104 104),(zp true [59,61] [32] 0 1 (by decide)),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1276 u26 26),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,(zp false [3,18,23] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3065 64),(R (zp false [18,30,39] [] 0 0 (by decide)) u104 104),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,28,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 Z1452 90),(zp false [5,53] [40] 1 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3434,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1027 84),(R (R (zp true [21,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [18,53] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,27,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [21,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1145 u94 94),(zp true [28,37,61] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1966,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1966,Z1966⟩,⟨(R u120 Z2819 120),(zp false [17,20,27] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),(zp false [3,5] [46] 0 1 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z752,(zp true [11,37,38] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1492,(zp false [6,30] [46] 0 1 (by decide)),Z1492,Z1492⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,23,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3501,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,(zb 53 4 (by decide)),Z159,Z159⟩,⟨Z1044,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1044,Z1044⟩,⟨Z1779,(zp false [20,53] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z344,(zp true [31,41] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1162,(zp true [31,37,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2017,(zp false [51,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1391,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1391,Z1391⟩,⟨Z2242,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2242,Z2242⟩,⟨(R u64 Z3277 64),(R (zp false [20,39,53] [] 0 0 (by decide)) u104 104),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u78 Z816 78),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1528,(zp false [9,53] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3575,(R (zp false [33,39,53] [] 0 0 (by decide)) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1604,(zp false [17,20] [46] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1101,(zp true [26,31,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1858,(zp false [23,54] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [37,61] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1238 84),(zp true [35,47,59] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2064,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z2064,Z2064⟩,⟨(R u90 Z2991 90),(zp false [18,20,53] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z615,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z615,Z615⟩,⟨(R u90 Z1440 90),(zp false [5,24] [40] 1 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3380,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 39 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z988 u87 87),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1643 64),(zp false [18,23] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2575,(zp false [6,20,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z270,(zp true [14,35] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1124,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1124,Z1124⟩,⟨bk109.1.1.2.2.1,(R (zp false [27,39] [46] 0 1 (by decide)) u104 104),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2773 120),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,(R (R (zp true [61,62] [32] 0 1 (by decide)) u63 63) u127 127),Z406,Z406⟩,⟨(R u90 Z1283 90),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2195,(zp false [3,20,23] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R Z3099 u128 128),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u84 Z1456 84),(zp false [5,57] [46] 0 1 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [5,18,54] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3463,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1031 84),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1731,(zp false [20,24] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z308,(R (R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u87 87) u127 127),Z308,Z308⟩,⟨Z1150,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1150,Z1150⟩,⟨Z1975,(zp false [30,53] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2873 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),(zp false [3,17] [46] 0 1 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3169 64),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z767,(zp true [11,41,47] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1506,(zp false [6,53] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨(R (R (R Z2482 u104 104) u110 110) u128 128),(zp false [5,23,33] [] 0 0 (by decide)),(R (R (R Z2482 u104 104) u110 110) u128 128),(R (R (R Z2482 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(m.conC 3 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1063,Z1063⟩,⟨Z1784,(zp false [20,57] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2671 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [31,59] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1166,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1166,Z1166⟩,⟨Z2022,(zp false [51,57] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2958,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,38,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1403,(zp false [3,53] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3318,(zp false [20,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z820,(zp true [14,26,31] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 29 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,28,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1574,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1574,Z1574⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 57 3 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1089 u87 87),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,27] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z356,(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),Z356,Z356⟩,⟨Z1201,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z2046 u104 104),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2975,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z565,(zp true [7,47,61] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1410,(zp false [5,6] [46] 0 1 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3324,(zp false [23,27,30] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u90 Z927 90),(zp true [14,41,61] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,61] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1106,(zp true [26,35,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1878,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1878,Z1878⟩,⟨(R Z2756 u56 56),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z382,(zp true [41,47] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u120 Z1243 120),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2102,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2102,Z2102⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1445,(zp false [5,30] [46] 0 1 (by decide)),Z1445,Z1445⟩,⟨bk45.1.2.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3399,(zp false [23,30,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z1020 84),(zp true [21,28,59] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1668,(zp false [18,30] [46] 0 1 (by decide)),Z1668,Z1668⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zp true [14,59] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1133,(zp true [28,31,59] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1943,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1943,Z1943⟩,⟨Z2778,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z459,(zp true [7,14,61] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1293,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1293,Z1293⟩,⟨(R Z2204 u110 110),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3104 u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [11,31,47] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1467,(zp false [6,20] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3489,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z1036 84),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,(zp false [20,30] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R u120 Z2659 120),(zp false [6,30,51] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z323,(zp true [28,31] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1155,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1155,Z1155⟩,⟨(R (R Z1991 u104 104) u110 110),(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp false [3,23] [46] 0 1 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3189,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u78 Z804 78),(zp true [11,47,61] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1514 u94 94),(zp false [9,20] [46] 0 1 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3546,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(m.conC 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1580,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),Z1580,Z1580⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z182,(zb 59 2 (by decide)),Z182,Z182⟩,⟨(R Z1094 u87 87),(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk107.1.2.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z363,(zp true [35,61] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1215,(zp true [35,37,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2051,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z2051,Z2051⟩,⟨Z2983,(R (zp false [17,39,53] [] 0 0 (by decide)) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,(zp false [5,17] [46] 0 1 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3353,(zp false [23,27,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,(zp false [17,51] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,62] [16] 1 0 (by decide)) u63 63) u127 127),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1110,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1110,Z1110⟩,⟨(R Z1886 u104 104),(zp false [24,53] [40] 1 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2762 120),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z390,(zp true [47,61] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u120 Z1247 120),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3052,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,26,47] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1449,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),Z1449,Z1449⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3418,(zp false [23,53,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1024 84),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [18,51] [40] 1 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk113.2.1.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z288 78),(zp true [21,28] [32] 0 1 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1142 u94 94),(zp true [28,35,61] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1962,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨(R (R Z2809 u56 56) u63 63),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [11,35,41] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1473,(zp false [6,27] [46] 0 1 (by decide)),Z1473,Z1473⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3496,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 53 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1040 84),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1772,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z1772,Z1772⟩,⟨(R u84 Z2663 84),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z333,(zp true [28,61] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1159,(zp true [31,35,61] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1996,(zp false [33,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨bk49.2.2.2.1.1,(zp false [17,23,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,31,61] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1365,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3209 u94 94) u110 110),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z809,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u63 63) u127 127),Z809,Z809⟩,⟨Z1518,(zp false [9,33] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,27,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3557,(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z906 u20 20),(zp true [14,37,38] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1589,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1589,Z1589⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u84 Z187 84),(m.conC 7 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1098,(zp true [26,28,61] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1850,(zp false [23,51] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z372,(zp true [37,41] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R Z1225 u56 56),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2058,(zp false [3,6,23] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u90 Z2988 90),(zp false [17,53,57] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z612,(zp true [11,14,38] [] 0 0 (by decide)),Z612,Z612⟩,⟨(R (R Z1434 u20 20) u26 26),(zp false [5,20] [46] 0 1 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,9,23] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3373,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z971 84),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1636,(zp false [17,57] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.1.1,(zp false [6,20,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z263,(zp true [14,26] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1114,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1114,Z1114⟩,⟨Z1890,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z1890,Z1890⟩,⟨Z2769,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z403 u104 104),(R (R (zp true [59,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1278 u26 26),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨Z3067,(zp false [18,53,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,28,35] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp false [5,53] [46] 0 1 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk109.1.2.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3436,(zp false [24,30,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1028 84),(zp true [21,47,59] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [18,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1146 u94 94),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1967,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1967,Z1967⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1347 90),(zp false [3,6] [46] 0 1 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3153 u127 127),(zp false [20,27,53] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z755,(zp true [11,37,61] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1503,(zp false [6,33] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨Z2435,(zp false [5,23,27] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3503,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 53 5 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1051,(R (R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1051,Z1051⟩,⟨Z1780,(zp false [20,53] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨Z2668,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z347 u87 87),(zp true [31,47] [16] 1 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1163,(zp true [31,37,61] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2018,(zp false [51,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,37,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1397,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1397,Z1397⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3280 64),(zp false [20,51,53] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u78 Z817 78),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1534,(zp false [9,53] [46] 0 1 (by decide)),Z1534,Z1534⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3581,(zp false [33,51,53] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 34 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z921 84),(zp true [14,38,59] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1610,(zp false [17,20] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(zp true [26,31,61] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1859,(zp false [23,54] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [37,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1239 84),(zp true [35,47,61] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2067,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z2067,Z2067⟩,⟨Z2993,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z616,(zp true [11,21,41] [] 0 0 (by decide)),Z616,Z616⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp false [5,27] [40] 1 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2294,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,⟨Z3382,(zp false [23,30,33] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u84 Z1016 84),(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1646 u16 16),(zp false [18,24] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,20,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zp true [14,37] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1125,(zp true [28,31,35] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk109.1.1.2.1.2,(zp false [27,51] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2774 120),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,61] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1284 90),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2196,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,⟨(R Z3100 u128 128),(zp false [20,23,30] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),(zp true [11,31,35] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u84 Z1457 84),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3464,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1032 84),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1742,(zp false [20,27] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R (R Z2651 u20 20) u56 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z309,(zp true [26,31] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1151,(zp true [28,47,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1976,(zp false [30,54] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨(R u120 Z2879 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp false [3,18] [40] 1 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3171 64),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u94 94) u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z772,(zp true [11,41,59] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1507,(zp false [6,53] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨(R (R Z2483 u104 104) u110 110),(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,⟨Z3519,(R (R (zp false [29,39,54] [] 0 0 (by decide)) u94 94) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 54 5 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1064,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1064,Z1064⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,57] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [31,61] [16] 1 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1167,(zp true [31,41,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2038,(zp false [53,54] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2968 u26 26),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u94 94) u104 104),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,38,61] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1404,(zp false [3,53] [46] 0 1 (by decide)),Z1404,Z1404⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3319,(zp false [23,24,27] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z828,(zp true [14,26,35] [] 0 0 (by decide)),Z828,Z828⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 29 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1575,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1575,Z1575⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u104 104),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z178,(zb 57 4 (by decide)),Z178,Z178⟩,⟨(R Z1090 u87 87),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z357,(zp true [35,37] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1203,(zp true [31,59,61] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z2047 u104 104),(zp false [3,5,20] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u90 Z2976 90),(zp false [17,30,53] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z579,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z579,Z579⟩,⟨Z1411,(zp false [5,9] [46] 0 1 (by decide)),Z1411,Z1411⟩,⟨bk43.2.2.1.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3326,(zp false [23,27,33] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z936,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk113.1.2.2.1.1,(zp false [6,18,20] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u63 63) u127 127),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1107,(zp true [26,35,61] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1879,(zp false [24,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z384,(R (R (zp true [41,62] [16] 1 0 (by decide)) u63 63) u127 127),Z384,Z384⟩,⟨(R u84 Z1244 84),(zp true [37,38,47] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1446,(zp false [5,33] [40] 1 0 (by decide)),Z1446,Z1446⟩,⟨(R u45 Z2312 45),(zp false [5,17,27] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,(zp false [23,51,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1021 84),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1672 u94 94),(zp false [18,33] [40] 1 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,23,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z284 78),(zp true [14,61] [16] 1 0 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1134,(zp true [28,31,61] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1955,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1955,Z1955⟩,⟨Z2780,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z2780,Z2780⟩⟩,⟨⟨Z463,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z463,Z463⟩,⟨Z1306,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1306,Z1306⟩,⟨(R Z2206 u110 110),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(zp false [20,23,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z724,(zp true [11,31,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1468,(zp false [6,23] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3491,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z1037 84),(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1768,(zp false [20,33] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R u120 Z2660 120),(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z326,(zp true [28,35] [32] 0 1 (by decide)),Z326,Z326⟩,⟨Z1156,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1156,Z1156⟩,⟨(R (R Z1993 u104 104) u110 110),(zp false [33,51] [40] 1 0 (by decide)),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(zp false [17,23,30] [] 0 0 (by decide)),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,31,38] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp false [3,24] [40] 1 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3205 u110 110) u128 128),(R (zp false [20,30,39] [] 0 0 (by decide)) u104 104),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z805 78),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1515 u94 94),(zp false [9,23] [46] 0 1 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3547,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z883,(zp true [14,31,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1583,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(zp false [6,9,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z184 84),(m.conC 8 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1095,Z1095⟩,⟨Z1833,(zp false [23,33] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z365,(R (R (zp true [35,62] [16] 1 0 (by decide)) u63 63) u127 127),Z365,Z365⟩,⟨(R Z1222 u20 20),(zp true [35,37,59] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2053,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,⟨Z2984,(zp false [17,51,53] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1420,(zp false [5,18] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3357,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,(zb 38 1 (by decide)),Z35,Z35⟩,⟨(R Z960 u20 20),(zp true [14,59,61] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1629 64),(zp false [17,53] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1111,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1111,Z1111⟩,⟨Z1887,(zp false [24,54] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2763 120),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z391,(R (R (zp true [47,62] [16] 1 0 (by decide)) u63 63) u127 127),Z391,Z391⟩,⟨Z1254,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3057 64),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,26,61] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp false [5,51] [40] 1 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3432,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z1025 84),(R (R (zp true [21,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [18,51] [46] 0 1 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z289,(zp true [21,31] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R Z1143 u94 94),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨(R Z2810 u56 56),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z748 u16 16),(zp true [11,35,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,20,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3498,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,(zb 53 2 (by decide)),Z139,Z139⟩,⟨(R u84 Z1041 84),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1774,(zp false [20,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨(R u84 Z2664 84),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,(R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u127 127),Z335,Z335⟩,⟨Z1160,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1160,Z1160⟩,⟨Z2000,(zp false [33,57] [46] 0 1 (by decide)),Z2000,Z2000⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1371,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1371,Z1371⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(zp false [20,33,51] [] 0 0 (by decide)),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1521,(R (zp false [9,39] [46] 0 1 (by decide)) u104 104),Z1521,Z1521⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3559,(R (zp false [30,39,54] [] 0 0 (by decide)) u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z907 u20 20) u26 26),(zp true [14,37,59] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1599,(zp false [17,18] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z189,(m.conC 6 (by decide)),Z189,Z189⟩,⟨Z1099,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1099,Z1099⟩,⟨Z1853,(zp false [23,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z374 u16 16),(zp true [37,47] [32] 0 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (zp true [35,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2060,(zp false [3,6,27] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2989,(zp false [18,20,23] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z613,(zp true [11,14,41] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R (R Z1435 u20 20) u26 26),(zp false [5,23] [40] 1 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3375,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 39 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z972 84),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1638 64),(zp false [18,20] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,20,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [14,28] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1115,(zp true [26,59,61] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk45.1.1.2.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2771 120),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z404 u104 104),(R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1279 u26 26),(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,(zp false [3,18,30] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3070 64),(zp false [20,23,24] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [11,28,47] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp false [5,54] [46] 0 1 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk109.1.2.1.1.2,(zp false [5,18,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3460,(R (zp false [24,39,53] [] 0 0 (by decide)) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 10 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1029 84),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z296,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z296,Z296⟩,⟨(R Z1147 u94 94),(R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1968,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z1968,Z1968⟩,⟨(R u120 Z2867 120),(zp false [17,20,30] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1348 90),(zp false [3,9] [46] 0 1 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3158,(zp false [20,27,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z756,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z756,Z756⟩,⟨Z1504,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1504,Z1504⟩,⟨(R u64 Z2449 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3505,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 54 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1057,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨Z1781,(zp false [20,54] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R u84 Z2669 84),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z348,(zp true [31,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1164,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1164,Z1164⟩,⟨Z2020,(zp false [51,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2942,(zp false [17,27,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,37,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1398,(zp false [3,51] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3283 64),(zp false [20,51,57] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u94 94) u104 104),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3582,(R (zp false [39,51,53] [] 0 0 (by decide)) u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u90 (R u84 Z923 84) 90),(zp true [14,38,61] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R (R Z1620 u87 87) u127 127),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,37] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1103,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1103,Z1103⟩,⟨Z1862,(zp false [23,57] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2734,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R Z2070 u56 56),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2999,(zp false [18,23,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z617,(zp true [11,21,47] [] 0 0 (by decide)),Z617,Z617⟩,⟨(R u90 Z1442 90),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3388,(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1017 84),(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1656,(zp false [18,27] [46] 0 1 (by decide)),Z1656,Z1656⟩,⟨bk49.2.1.2.1.2.2,(zp false [6,23,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zp true [14,41] [32] 0 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1127,(zp true [28,31,37] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2775 120),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1286 90),(zp true [41,47,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,(zp false [3,20,30] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3101 u128 128),(zp false [20,23,33] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(zp true [11,31,37] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1458,(zp false [6,17] [46] 0 1 (by decide)),Z1458,Z1458⟩,⟨bk45.2.2.1.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3465,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1033 84),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1748,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1748,Z1748⟩,⟨(R Z2652 u20 20),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z310,(zp true [26,35] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1152,(zp true [28,47,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1979,(zp false [30,57] [40] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(zp false [17,20,54] [] 0 0 (by decide)),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,26,61] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [3,18] [46] 0 1 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z773,(zp true [11,41,61] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1509,(zp false [6,54] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [5,23,51] [] 0 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3521,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z172,(m.conC 9 (by decide)),Z172,Z172⟩,⟨Z1065,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1065,Z1065⟩,⟨bk43.1.1.2.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [31,62] [16] 0 0 (by decide)) u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1168,(zp true [31,41,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2041,(zp false [53,57] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2971 u26 26),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1407,(zp false [3,54] [46] 0 1 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3320,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,26,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,31,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1577,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1577,Z1577⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 57 5 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1091 u87 87),(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z359,(zp true [35,38] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1204,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1204,Z1204⟩,⟨Z2048,(zp false [3,5,23] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u90 Z2979 90),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,59,61] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1412,Z1412⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3328,(zp false [23,27,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z957 u20 20),(zp true [14,47,59] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1625,(zp false [17,30] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1108,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z1884 u104 104),(zp false [24,33] [46] 0 1 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2759,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨Z385,(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),Z385,Z385⟩,⟨(R u120 (R u84 Z1245 84) 120),(zp true [37,38,59] [] 0 0 (by decide)),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u84 Z1447 84),(zp false [5,33] [46] 0 1 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3413,(zp false [23,51,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 44 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1022 84),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [18,33] [46] 0 1 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z285,(zp true [14,61] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1137,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1137,Z1137⟩,⟨Z1956,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1956,Z1956⟩,⟨Z2785,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2785,Z2785⟩⟩,⟨⟨Z474,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z474,Z474⟩,⟨(R u90 Z1335 90),(zp true [47,59,61] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [20,23,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z736,(zp true [11,31,61] [] 0 0 (by decide)),Z736,Z736⟩,⟨Z1471,(zp false [6,23] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3493,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 51 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u84 Z1038 84),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1769,(zp false [20,33] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨(R u120 (R u84 Z2661 84) 120),(zp false [6,53,54] [] 0 0 (by decide)),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z330,(zp true [28,37] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1157,(zp true [31,35,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R Z1994 u110 110),(zp false [33,53] [40] 1 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,31,47] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(zp false [3,27] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(zp false [20,30,51] [] 0 0 (by decide)),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1516 u94 94),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3553,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 11 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1584,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1584,Z1584⟩,⟨Z2522,(zp false [6,9,23] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z185,(m.conC 0 (by decide)),Z185,Z185⟩,⟨Z1096,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1096,Z1096⟩,⟨Z1837,(R (zp false [23,39] [46] 0 1 (by decide)) u104 104),Z1837,Z1837⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z366,(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),Z366,Z366⟩,⟨(R (R Z1223 u20 20) u56 56),(zp true [35,37,61] [] 0 0 (by decide)),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2054,(zp false [3,6,17] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u90 Z2985 90),(zp false [17,51,57] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,14,28] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1423,(zp false [5,18] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3359,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z962,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z962,Z962⟩,⟨Z1630,(zp false [17,53] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.2.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1112,(zp true [26,47,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R Z1888 u104 104),(zp false [24,57] [40] 1 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2764 120),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z393,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z393,Z393⟩,⟨(R Z1275 u26 26),(zp true [37,59,61] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,(zp false [3,18,20] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z3063 64),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u90 Z1451 90),(zp false [5,51] [46] 0 1 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3433,(R (R (zp false [24,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u84 Z1026 84),(zp true [21,41,47] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z290 78),(R (R (zp true [21,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1144,(zp true [28,37,38] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1965,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1965,Z1965⟩,⟨(R u120 Z2816 120),(zp false [17,20,24] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1342 90),(zp false [20] [40,46] 1 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,23,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,27,30] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1490,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,20,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3500,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u94 94) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,(zb 53 3 (by decide)),Z141,Z141⟩,⟨Z1042,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨Z1778,(zp false [20,51] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨(R u120 Z2665 120),(zp false [9,20,23] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z341,(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u127 127),Z341,Z341⟩,⟨Z1161,(zp true [31,37,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2006,(R (zp false [39,53] [40] 1 0 (by decide)) u104 104),Z2006,Z2006⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,35,61] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1385,(zp false [3,30] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(zp false [3,30,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3276 64),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u78 Z815 78),(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1523,(zp false [9,51] [46] 0 1 (by decide)),Z1523,Z1523⟩,⟨(R u49 Z2505 49),(zp false [5,27,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,(zp false [30,51,53] [] 0 0 (by decide)),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z908 u26 26),(zp true [14,37,61] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1601,(zp false [17,20] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 63 1 (by decide)),Z194,Z194⟩,⟨Z1100,(zp true [26,31,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1856,(zp false [23,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zp true [37,59] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2062,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨(R u90 Z2990 90),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z614,(zp true [11,14,61] [] 0 0 (by decide)),Z614,Z614⟩,⟨(R (R Z1439 u20 20) u26 26),(zp false [5,23] [46] 0 1 (by decide)),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3378,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 39 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z982,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z982,Z982⟩,⟨(R u64 Z1640 64),(zp false [18,20] [46] 0 1 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zp true [14,31] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1122,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1122,Z1122⟩,⟨bk109.1.1.2.1.1,(zp false [27,33] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2772 120),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (R (zp true [61,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u90 Z1281 90),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z2178,Z2178⟩,⟨Z3076,(zp false [20,23,27] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z699 78),(zp true [11,28,59] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 Z1455 90),(zp false [5,57] [40] 1 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3462,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,(zb 47 5 (by decide)),Z88,Z88⟩,⟨(R u84 Z1030 84),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2642,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u94 94) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z300,(R (R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u87 87) u127 127),Z300,Z300⟩,⟨Z1149,(zp true [28,41,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1969,(zp false [30,51] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R u120 Z2870 120),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1349 90),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,27,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3162 64),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z758,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z758,Z758⟩,⟨Z1505,(zp false [6,51] [46] 0 1 (by decide)),Z1505,Z1505⟩,⟨(R Z2457 u16 16),(zp false [5,23,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u94 94) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 54 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1058,Z1058⟩,⟨Z1782,(zp false [20,54] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R u84 Z2670 84),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [31,59] [16] 1 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1165,(zp true [31,38,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2021,(zp false [51,57] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2946,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1399,(zp false [3,51] [46] 0 1 (by decide)),Z1399,Z1399⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R Z3290 u56 56) 64),(zp false [20,53,54] [] 0 0 (by decide)),(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1541 u26 26),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 27 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R Z1621 u127 127),(zp false [17,23] [46] 0 1 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,17,27] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1104,(zp true [26,35,37] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1863,(zp false [23,57] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2754,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩,⟨⟨Z380,(R (R (zp true [38,62] [16] 1 0 (by decide)) u63 63) u127 127),Z380,Z380⟩,⟨Z1241,(zp true [35,59,61] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R Z2074 u56 56),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u63 63) u127 127),Z618,Z618⟩,⟨(R u90 Z1443 90),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3392,(zp false [23,30,51] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1018 84),(R (R (zp true [21,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1657,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1657,Z1657⟩,⟨bk49.2.1.2.1.1,(zp false [6,23,27] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z275 78),(zp true [14,47] [16] 1 0 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1128,(zp true [28,31,38] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.1,(zp false [27,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2776 120),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1287 90),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2202 u110 110),(zp false [3,20,33] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(zp true [11,31,38] [] 0 0 (by decide)),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u84 Z1459 84),(zp false [6,18] [46] 0 1 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,20,27] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3467,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1034 84),(R (R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1754,Z1754⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [6,30,33] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z320,(zp true [26,47] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1153,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1153,Z1153⟩,⟨Z1988,(zp false [30,57] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [17,20,57] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp false [3,20] [40] 1 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u94 94) u104 104),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3174 64),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z774,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z774,Z774⟩,⟨Z1510,(zp false [6,57] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),(zp false [5,23,53] [] 0 0 (by decide)),(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩,⟨Z3540,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 57 0 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1067,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1067,Z1067⟩,⟨Z1807,(zp false [23,24] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨(R u84 Z2674 84),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z353,(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),Z353,Z353⟩,⟨Z1169,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1169,Z1169⟩,⟨(R Z2043 u104 104),(zp false [53,57] [46] 0 1 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2972 u26 26),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1408,(zp false [3,57] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3321,(zp false [23,24,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1572,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
