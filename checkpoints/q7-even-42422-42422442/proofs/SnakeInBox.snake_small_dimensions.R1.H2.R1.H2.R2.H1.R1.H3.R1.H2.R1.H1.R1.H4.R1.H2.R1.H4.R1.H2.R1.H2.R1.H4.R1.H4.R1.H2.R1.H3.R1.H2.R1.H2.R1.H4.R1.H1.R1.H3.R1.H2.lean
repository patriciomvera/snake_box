import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s25333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139132686376) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 109955995041820) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 122604942131212) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 801730897652367396) (lf 2007157) (lf 2007157))) (node (node (lf 110512261111943) (lf 1144037463741677664) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 7379517371482252951582) (lf 15772016811) (lf 15772016811)) (node (lf 729111) (lf 765686706665242632) (lf 729111) (lf 729111)) (lf 3457291)) (node (node (lf 7600842263877932630150) (lf 900799095412162576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289650596080848748562) (lf 9150593959243499175976) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101305045) (lf 855760899175481356) (lf 15101305045) (lf 15101305045)) (lf 3375433)) (node (node (lf 10671546503) (lf 927825091356950552) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 100060658843700) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015)) (lf 107212047613968))) (node (node (node (lf 1335435) (lf 139651063988268) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 954873077803057180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405666967695) (lf 122606552743972) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783987) (lf 1044926379994775590) (lf 17114783987) (lf 17114783987))) (node (node (lf 2885787659) (lf 819734300642738192) (lf 2885787659) (lf 2885787659)) (node (lf 59927477755949) (lf 9150539910550412492830) (lf 59927477755949) (lf 59927477755949)) (node (lf 2023575) (lf 8560226073697495678984) (lf 2023575) (lf 2023575)) (lf 3391773)) (node (node (lf 10035389073414974177288) (lf 711652306021744664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716799950764785684) (lf 123151745187884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1013431976714764448) (lf 7674701295563557027852) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597)) (node (node (lf 10268876937) (lf 1008889885857775640) (lf 10268876937) (lf 10268876937)) (node (lf 97926681115941660810297348) (lf 954876376337989684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 91270202916902) (lf 128108474212521) (lf 128108474212521)) (lf 89620398571544))) (node (node (node (lf 10000375941) (lf 113262784528436) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 1117015860944044060) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395921) (lf 6051162634893771505672) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443613405) (lf 1071950177185005610) (lf 16443613405) (lf 16443613405))) (node (node (lf 42334217805837) (lf 7822176171160722800656) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743847) (lf 783718699239850024) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564368537) (lf 9002677717688710758412) (lf 14564368537) (lf 14564368537)) (lf 3227943)) (node (node (lf 936836693155233932) (lf 7379409281792660979736) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282306713) (lf 116553870311468) (lf 12282306713) (lf 12282306713)) (node (lf 1990891) (lf 738668408241160206) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 33537050976269) (lf 819741997224149020) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 129753110380592) (lf 1957999) (lf 1957999)) (lf 10939105308))) (node (node (node (lf 11208302727) (lf 1008916280780783688) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 900806791724892190) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728659) (lf 87970057420808) (lf 1728659) (lf 1728659)) (node (lf 1148553160883421374) (lf 1098976173398392882) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87420906365067) (lf 8264925050528321617936) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 900812289551695912) (lf 131404458746023) (lf 131404458746023)) (node (lf 104576584825608356753915930) (lf 8560027917512914272268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522869)) (node (node (lf 117108257235091) (lf 819738698689380376) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307647519) (lf 95662612316206) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676933) (lf 87970862825492) (lf 15906676933) (lf 15906676933)) (lf 3424633)) (node (node (lf 105014032031887) (lf 1144006672784883740) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595147913) (lf 9150593983432754987092) (lf 128106595147913) (lf 128106595147913)) (node (lf 9372022478413690945710) (lf 765702100633337892) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 878294296917508126)))) (node (node (node (node (lf 155655) (lf 107214061027372) (lf 155655) (lf 155655)) (node (lf 352291) (lf 123151745187868) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 855762000096509966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712114405) (lf 936838887815741476) (lf 16712114405) (lf 16712114405))) (node (node (lf 110511187370117) (lf 6198790635077291409424) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 9371765731446508404766) (lf 26941055131661) (lf 26941055131661)) (node (lf 974871) (lf 74770817613832) (lf 974871) (lf 974871)) (lf 3440913)) (node (node (lf 1187857) (lf 954842291477512208) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 900815587817930796) (lf 16308920467) (lf 16308920467)) (node (lf 778319) (lf 1062926485121531916) (lf 778319) (lf 778319)) (lf 3375437)) (node (node (lf 1253401) (lf 1143997876691959832) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1116992771199516724) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1098959680723976212) (lf 1908841) (lf 1908841)) (lf 107212047745040))) (node (node (node (lf 7158066364012550996100) (lf 107214061273134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 113254932774940) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297806) (lf 122606686961702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372063017957968363702) (lf 855777391849898026) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10403029131) (lf 1116971880478375952) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 783718697226567720) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385289) (lf 720654015100207116) (lf 5973385289) (lf 5973385289)) (lf 3359007)) (node (node (lf 79724190736521) (lf 83566373601304) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512780695877238806) (lf 927841584031383596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 876645) (lf 9003074034455920082956) (lf 876645) (lf 876645)) (lf 3424599)) (node (node (lf 14563942553) (lf 8265069170114444247064) (lf 14563942553) (lf 14563942553)) (node (lf 1026937276696404162) (lf 1008922871206674484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150634525732254580904) (lf 1071947981517602854) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 107212584681496))) (node (node (node (lf 13221666949) (lf 123158389325876) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858284177) (lf 630578718649188360) (lf 114912858284177) (lf 114912858284177)) (node (lf 1933532) (lf 114354578489392) (lf 1933532) (lf 1933532))) (node (node (lf 79174300680324) (lf 783705503087034384) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810447) (lf 9371729708147047514152) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711885001) (lf 87970325856268) (lf 16711885001) (lf 16711885001)) (lf 3244331)) (node (node (lf 10403094675) (lf 9150296712871999160344) (lf 10403094675) (lf 10403094675)) (node (lf 2039961) (lf 954876376337989676) (lf 2039961) (lf 2039961)) (node (lf 1597603) (lf 7010528438015769264142) (lf 1597603) (lf 1597603)) (lf 3342697)) (node (node (lf 10478164998020038606860) (lf 1008893184392282140) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874311) (lf 9150512912042392404040) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 1044939577892864062) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100066497314844))) (node (node (node (lf 11208417415) (lf 116561319460940) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 1008893184392396830) (lf 15637749927) (lf 15637749927)) (node (lf 102762089264516544363790356) (lf 6125057697579801018376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 25770786912) (lf 1044949469739221052) (lf 25770786912) (lf 25770786912))) (node (node (lf 96216999387271) (lf 900799095143563280) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 9150485872852442087464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810587) (lf 747674507178983436) (lf 1810587) (lf 1810587)) (lf 3522871)) (node (node (lf 116558434312338) (lf 954846689523761176) (lf 116558434312338) (lf 116558434312338)) (node (lf 1432213954964668462) (lf 1116988373152989230) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15369543845) (lf 6272631656766815633428) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 109955994976284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906121) (lf 630578720192692232) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709713) (lf 8560054952304818077732) (lf 15906709713) (lf 15906709713)) (lf 107212987334686)))) (node (node (node (node (lf 1138821) (lf 13086851116) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 100060658843676) (lf 1400995) (lf 1400995)) (node (lf 61028331806735) (lf 10738196528) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023543) (lf 1098968476816998436) (lf 2023543) (lf 2023543))) (node (node (lf 110512261243017) (lf 7822104113566684741648) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 954849988058906654) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777863) (lf 7674647250169005228040) (lf 1777863) (lf 1777863)) (lf 3277077)) (node (node (lf 26939175854089) (lf 7822347307946563190800) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299827) (lf 1008901980485435436) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827023) (lf 855760899175579660) (lf 1827023) (lf 1827023)) (lf 3539277)) (node (node (lf 10330573011789929414664) (lf 7822239225953552613400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 954873077803057204) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 765702107344224292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 900827137522073616))) (node (node (node (lf 4630585349) (lf 1144021519413788718) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 139646433067036) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523156041) (lf 14160461872) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872496543863466164312) (lf 1062942977795948586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476885643) (lf 711647909451644944) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994347) (lf 92364077367336) (lf 34637904994347) (lf 34637904994347)) (node (lf 8120967257) (lf 7674485122781442850828) (lf 8120967257) (lf 8120967257)) (lf 3490079)) (node (node (lf 114908697059465) (lf 927825091356753944) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388723) (lf 1144014369366392876) (lf 16577388723) (lf 16577388723)) (node (lf 1892581) (lf 855771899660582926) (lf 1892581) (lf 1892581)) (lf 3440987)) (node (node (lf 2080612379) (lf 9150539907251877609496) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 1144037459110920244) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 936842191719497770) (lf 16040960235) (lf 16040960235)) (lf 927848735823216664))) (node (node (node (lf 1006706695) (lf 136352529055796) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 756691603917439006) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085524113) (lf 8781280757807751200776) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800687) (lf 134148203708464) (lf 8523800687) (lf 8523800687))) (node (node (lf 1171471) (lf 79169937834000) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 954855485616848936) (lf 61027123585039) (lf 61027123585039)) (node (lf 761931) (lf 1062937482385784844) (lf 761931) (lf 761931)) (lf 3178801)) (node (node (lf 1220629) (lf 7379454317788934766616) (lf 1220629) (lf 1220629)) (node (lf 12752142506) (lf 1008922871206674476) (lf 12752142506) (lf 12752142506)) (node (lf 7315693605) (lf 855761998687207438) (lf 7315693605) (lf 7315693605)) (lf 3211631)) (node (node (lf 10551960965571011592206) (lf 783718697226534940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 1117005965339246668) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 1062963872007028816) (lf 16040943791) (lf 16040943791)) (lf 113254932439068))) (node (node (node (lf 13745036271621) (lf 954876383787122766) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 819741997224329246) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 7674584199774221926408) (lf 134704470204565) (lf 134704470204565)) (lf 3252619)) (node (node (lf 113811198713999) (lf 1008885487811067920) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189365801) (lf 1116985074618302504) (lf 26941189365801) (lf 26941189365801)) (node (lf 999920077649821850) (lf 765688905688498188) (lf 999920077649821850) (lf 999920077649821850)) (lf 3244351)) (node (node (lf 1237015) (lf 783709901536215064) (lf 1237015) (lf 1237015)) (node (lf 2089151) (lf 1008901980485681198) (lf 2089151) (lf 2089151)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (lf 3383707)) (node (node (lf 10805829785) (lf 123151745122332) (lf 10805829785) (lf 10805829785)) (node (lf 8560262138234951729288) (lf 1004393985495842824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15973810384) (lf 90163980402724) (lf 15973810384) (lf 15973810384)) (lf 107212987531294)))) (node (node (node (node (lf 1138823) (lf 123158389325868) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1116992771199516700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465358) (lf 107762877718596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130803) (lf 765703200144965670) (lf 16712130803) (lf 16712130803))) (node (node (lf 7379454317793297612932) (lf 756683904920027152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 7822347315643144585246) (lf 33538393350181) (lf 33538393350181)) (node (lf 1827015) (lf 1071931485487333384) (lf 1827015) (lf 1827015)) (lf 3473689)) (node (node (lf 44531361882121) (lf 9371900831738748370960) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661720085) (lf 109955995041836) (lf 33538661720085) (lf 33538661720085)) (node (lf 12986944728738600517712) (lf 1062926485121630220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490127)) (node (node (lf 10805780631) (lf 7822320290746845429784) (lf 10805780631) (lf 10805780631)) (node (lf 1663171) (lf 116553870311476) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 855774099891798052) (lf 15638257865) (lf 15638257865)) (lf 1144021517400522768))) (node (node (node (lf 9463472261) (lf 109964249595956) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1144027563506122780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523123217) (lf 127558314950704) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114393) (lf 882798990016872490) (lf 16712114393) (lf 16712114393))) (node (node (lf 24740957921293) (lf 756683905188560912) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 1116985074618040360) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120901657) (lf 666609713886167052) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 114909770817677) (lf 1143997876691763224) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 1008916274136809516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1062937482520002574) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 10671579275) (lf 9372062965723380514840) (lf 10671579275) (lf 10671579275)) (node (lf 15503794375) (lf 1116992771199696950) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 104464342564912) (lf 1941613) (lf 1941613)) (lf 1116982327987077144))) (node (node (node (lf 4764852231) (lf 1008913531129298998) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 9371702681051725103134) (lf 57727649128487) (lf 57727649128487)) (node (lf 696403) (lf 7674485120582419595272) (lf 696403) (lf 696403)) (node (lf 140204310388927) (lf 1062957271447273520) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 25840603750411) (lf 1116971880478507024) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015105904783) (lf 7379517376979811090472) (lf 105015105904783) (lf 105015105904783)) (node (lf 679963) (lf 738667307924226060) (lf 679963) (lf 679963)) (lf 3195187)) (node (node (lf 46731190542357) (lf 8264898033328603856920) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465551409306) (lf 1144037459110920236) (lf 104465551409306) (lf 104465551409306)) (node (lf 16443580645) (lf 738678309751390228) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 927833887449874460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135164195684672269221896) (lf 1144037459110920268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718415) (lf 747687702123823140) (lf 17114718415) (lf 17114718415)) (lf 123156241842204))) (node (node (node (lf 40134926082057) (lf 1008922877850550356) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 954849988058710046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9002984002601856041108) (lf 747672308961034248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3514795)) (node (node (lf 113810124955783) (lf 819734302119346192) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215841098488869093392) (lf 9371873823335123632168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321693) (lf 8707628891700623392780) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 10268893331) (lf 9371729699350954491928) (lf 10268893331) (lf 10268893331)) (node (lf 12819226783) (lf 9150539919346505515054) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 81367887380500) (lf 16577798375) (lf 16577798375)) (lf 3178881)) (node (node (lf 15100813471) (lf 954858784151683100) (lf 15100813471) (lf 15100813471)) (node (lf 13893197963) (lf 1004417075240370184) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 1044925280483147812) (lf 16577896691) (lf 16577896691)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 90117) (lf 1008913530189774888) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 5100699676) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947140) (lf 116007872462860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528305913909) (lf 9002812838871671652388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84122371432581) (lf 1144050657881211000) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053937981793255562) (lf 7822239229252087496734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 680007) (lf 765686707470549000) (lf 680007) (lf 680007)) (lf 3178765)) (node (node (lf 7600842271574581174410) (lf 7822320286348798918672) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11289920812058490978322) (lf 9371954888128416448552) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843421) (lf 882782497342357516) (lf 1843421) (lf 1843421)) (lf 3408201)) (node (node (lf 12282224791) (lf 954846689523826712) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 927841584031383604) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 855765297222090772) (lf 16577781927) (lf 16577781927)) (lf 878288798419763216))) (node (node (node (lf 1597579) (lf 95668450787374) (lf 1597579) (lf 1597579)) (node (lf 92370051022980) (lf 1008916274136809500) (lf 92370051022980) (lf 92370051022980)) (node (lf 131405532717199) (lf 116009483075620) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 1044926379994873894) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885804043) (lf 927820693310242832) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416781) (lf 9371900839435329765406) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002143725928598) (lf 8707800026287440527368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3440925)) (node (node (lf 10035389090457605750796) (lf 756688302966538264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 136347495333932) (lf 1499191) (lf 1499191)) (node (lf 1013431976714698912) (lf 7674728317161321299980) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473749)) (node (node (lf 14563877013) (lf 1116976278525280280) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115943859833552900) (lf 1008919572671742004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016073) (lf 91270203015206) (lf 16712016073) (lf 16712016073)) (lf 107212584615960))) (node (node (node (lf 11074117765) (lf 123151745187875) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427527) (lf 1144037459110920220) (lf 127005338427527) (lf 127005338427527)) (node (lf 53331750363153) (lf 6124949611188743929864) (lf 53331750363153) (lf 53331750363153)) (node (lf 16376496348) (lf 1098971775351881770) (lf 16376496348) (lf 16376496348))) (node (node (lf 81000834017453136196747268) (lf 8264898028930557345808) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 25841409253391) (lf 7600842277067709333544) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101272265) (lf 738678309214519308) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 936836693155233928) (lf 711652309108768792) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711606441) (lf 123151745384492) (lf 16711606441) (lf 16711606441)) (node (lf 1925315) (lf 747675607495917582) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 10478020865789331144716) (lf 900806791724777500) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 130852622024752) (lf 69826438324303) (lf 69826438324303)) (lf 13086588956))) (node (node (node (lf 10134610055) (lf 1117002671837872200) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 86866519228446) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 855771899257929736) (lf 1744981) (lf 1744981)) (node (lf 8523817057) (lf 936853181466918972) (lf 8523817057) (lf 8523817057))) (node (node (lf 96216999387275) (lf 9150368766067990708240) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 7600959370658021179432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 117108257235077) (lf 900803493190008856) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672815) (lf 927837185984856110) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 882793497827508244) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 105014031999119) (lf 95660598984732) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 9371954912317672259668) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960233) (lf 7010528450110397169700) (lf 16040960233) (lf 16040960233)) (lf 89620801224734)))) (node (node (node (node (lf 155659) (lf 5100634147) (lf 155659) (lf 155659)) (node (lf 417827) (lf 136347495333916) (lf 417827) (lf 417827)) (node (lf 100344827939109294114897932) (lf 87970863013908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712114389) (lf 1044925280483246116) (lf 16712114389) (lf 16712114389))) (node (node (lf 110512261111941) (lf 684626311150501904) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416811) (lf 7822320294045380313118) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038938879508502) (lf 855758700152225800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3457297)) (node (node (lf 9346855575561) (lf 1008885487811264528) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 95662612267052) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1040479) (lf 1071933684510490636) (lf 1040479) (lf 1040479)) (lf 3391821)) (node (node (lf 1261021641035644936) (lf 7379517368183718068248) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551768223) (lf 1144014369366392884) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500509225) (lf 7674701299961603538964) (lf 66527500509225) (lf 66527500509225)) (lf 878297594512916496))) (node (node (node (lf 1089541) (lf 954870335063883822) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 116553870311452) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092566125265038) (lf 1044957720237375526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 882798990016774186) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 1143993478645252112) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 92362466754600) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120901717) (lf 639588116121894924) (lf 8120901717) (lf 8120901717)) (lf 3408159)) (node (node (lf 88520417992845) (lf 819738698689249304) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512784544503480342) (lf 954863182198259756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942181) (lf 7010429358823966933006) (lf 942181) (lf 942181)) (lf 3490135)) (node (node (lf 14563877001) (lf 9150512885654113337368) (lf 14563877001) (lf 14563877001)) (node (lf 1026930679425286276) (lf 1117009263874179124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 93469226172458) (lf 7449976939) (lf 7449976939)) (lf 878301993096364056))) (node (node (node (lf 13221798021) (lf 136347495333923) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 756691602306826270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206735) (lf 7010393326728413020168) (lf 15101206735) (lf 15101206735)) (node (lf 2089087) (lf 127550328635440) (lf 2089087) (lf 2089087))) (node (node (lf 9664831626) (lf 79168327221264) (lf 9664831626) (lf 9664831626)) (node (lf 34637770711055) (lf 900812289283096616) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270233) (lf 87970325954572) (lf 14564270233) (lf 14564270233)) (lf 3260715)) (node (node (lf 12013707411) (lf 9371657641756916432920) (lf 12013707411) (lf 12013707411)) (node (lf 136351657033880) (lf 1008919572671741996) (lf 136351657033880) (lf 136351657033880)) (node (lf 8929278100447367282850) (lf 78069352497166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195245)) (node (node (lf 85837127663780156267462668) (lf 1116979577059786780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538449985582) (lf 1071961175657136190) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 107214597963804))) (node (node (node (lf 13356032135) (lf 123158389325900) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 1116979577059901470) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726248130400632852) (lf 6272631650169745866760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 1098992666072973372) (lf 3162371) (lf 3162371))) (node (node (lf 113809185431687) (lf 79169937899536) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071952929991475342) (lf 9371846801737359360040) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826971) (lf 747674507984289804) (lf 1826971) (lf 1826971)) (lf 3178813)) (node (node (lf 954846693886673028) (lf 1008889885857513496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564855) (lf 1144009971319865390) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 738671705970737172) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 5100634140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 87970057707528) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15973843176) (lf 8707628904894762926116) (lf 15973843176) (lf 15973843176)) (lf 819744752982736926)))) (node (node (node (node (lf 1204357) (lf 116559171977260) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 927841584031383580) (lf 1466531) (lf 1466531)) (node (lf 61028197523471) (lf 104464342736958) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523817079) (lf 8560226089090658467876) (lf 8523817079) (lf 8523817079))) (node (node (lf 6198790635083801870468) (lf 9150269686876188377104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 1008893184392658974) (lf 33538124898317) (lf 33538124898317)) (node (lf 2023641) (lf 882780298319200264) (lf 2023641) (lf 2023641)) (lf 3375385)) (node (node (lf 44531361898505) (lf 9150512881256066826256) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 1116988373152940076) (lf 29140480991253) (lf 29140480991253)) (node (lf 2089183) (lf 882782497342455820) (lf 2089183) (lf 2089183)) (lf 3359055)) (node (node (lf 1261056275853262856) (lf 8264961083723387158552) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 581699) (lf 1008916274136809524) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 90170691289124) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 107212048007184))) (node (node (node (lf 2483134469) (lf 100066497314868) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 954876376337989660) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 14965768240) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130805) (lf 1071950177184907306) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624500363) (lf 6715326490739862650896) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 927833887449907240) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510288921) (lf 720657313635139596) (lf 6510288921) (lf 6510288921)) (lf 3522847)) (node (node (lf 114909770817679) (lf 954846689523630104) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819292327) (lf 109956263641132) (lf 12819292327) (lf 12819292327)) (node (lf 1925349) (lf 882793497424855054) (lf 1925349) (lf 1925349)) (lf 3539291)) (node (node (lf 2080595987) (lf 9371900836136794882072) (lf 2080595987) (lf 2080595987)) (node (lf 5302198343) (lf 1144050653250650164) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059)) (lf 954852741401444376))) (node (node (node (lf 2617319431) (lf 139648916504628) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 7822176178857304195102) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399313) (lf 720654014831771656) (lf 14027399313) (lf 14027399313)) (node (lf 8523800639) (lf 882809985133166640) (lf 8523800639) (lf 8523800639))) (node (node (lf 25840603766799) (lf 927820693310373904) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105904807) (lf 1008898681950601256) (lf 105015105904807) (lf 105015105904807)) (node (lf 761883) (lf 1098966279404814348) (lf 761883) (lf 761883)) (lf 3211569)) (node (node (lf 15944596496403) (lf 756688305382555672) (lf 15944596496403) (lf 15944596496403)) (node (lf 12752142490) (lf 1117009263874179116) (lf 12752142490) (lf 12752142490)) (node (lf 7852564517) (lf 1071934784022216718) (lf 7852564517) (lf 7852564517)) (lf 3260783)) (node (node (lf 10551960982613777399830) (lf 92362466721820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 1008922871206674508) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 1071984265401319528) (lf 17114718439) (lf 17114718439)) (lf 113262784528412))) (node (node (node (lf 22541666230281) (lf 1008919579315667022) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 900806791724957726) (lf 15637749897) (lf 15637749897)) (node (lf 9003002018649834406084) (lf 8560027915313891016712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260675)) (node (node (lf 96217938911371) (lf 1116971880478572560) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365777) (lf 1144006672785178664) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810525) (lf 765688906493804556) (lf 1810525) (lf 1810525)) (lf 3326271)) (node (node (lf 2080579607) (lf 6715398552731947221016) (lf 2080579607) (lf 2080579607)) (node (lf 12819292335) (lf 1116988373153185838) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 747678906030800916) (lf 7449927751) (lf 7449927751)) (lf 3473791)) (node (node (lf 123705863954585) (lf 136347495268380) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 122604673695752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15839592656) (lf 855774093315014692) (lf 15839592656) (lf 15839592656)) (lf 927848736225869854)))) (node (node (node (node (lf 1204359) (lf 136350381572140) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 1144014369366392860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644900102929432590) (lf 1004393987374891044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114800375) (lf 91263492030502) (lf 17114800375) (lf 17114800375))) (node (node (lf 7379454317793767399558) (lf 79167790219280) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055082509) (lf 8265069173412979130398) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023647) (lf 7674701293364533772296) (lf 2023647) (lf 2023647)) (lf 3490073)) (node (node (lf 44533509398541) (lf 9150593946049359642640) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325524299813) (lf 5100699692) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709890961569) (lf 1071933684510588940) (lf 123709890961569) (lf 123709890961569)) (lf 3539279)) (node (node (lf 10268893321) (lf 8265042148516679974936) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 123151745384500) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 882795697656070180) (lf 15638257833) (lf 15638257833)) (lf 107212584484888))) (node (node (node (lf 10000343173) (lf 10939367476) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1008922871206674460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412305) (lf 104459175182396) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712016089) (lf 936842186350624810) (lf 16712016089) (lf 16712016089))) (node (node (lf 42333143965709) (lf 756683905725431824) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 1144006672784916520) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101272277) (lf 666609714691473420) (lf 15101272277) (lf 15101272277)) (lf 3326245)) (node (node (lf 114909770817673) (lf 711652306961285144) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499305) (lf 1117002666804314156) (lf 1499305) (lf 1499305)) (node (lf 1990887) (lf 1071944681774759950) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 1302683) (lf 756691601501437980) (lf 1302683) (lf 1302683)) (node (lf 15503843527) (lf 7822347328837284118582) (lf 15503843527) (lf 15503843527)) (node (lf 1639370194860933164) (lf 107762877497392) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 1116999920173121560))) (node (node (node (lf 4765048839) (lf 1116999922186387510) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 783713199668428830) (lf 57727112241161) (lf 57727112241161)) (node (lf 1745107) (lf 720657313366704136) (lf 1745107) (lf 1745107)) (node (lf 140204243271902) (lf 1044949469739221040) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 25840603750407) (lf 1143993478645383184) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458746027) (lf 7822239234749645635624) (lf 131404458746027) (lf 131404458746027)) (node (lf 1007691) (lf 738667308729532428) (lf 1007691) (lf 1007691)) (lf 3227955)) (node (node (lf 46732801155093) (lf 9371702677753190219800) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661785629) (lf 1144050653250650156) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 747685509006147604) (lf 15638241477) (lf 15638241477)) (lf 3252619)) (node (node (lf 88521357615247) (lf 954855485616750620) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877768) (lf 1144050653250650188) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718383) (lf 7674593222366639472676) (lf 17114718383) (lf 17114718383)) (lf 123158389325852))) (node (node (node (lf 79791760605864921497911300) (lf 1117009268907638868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 1008893184392462366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 7010510420318724866056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 113811198828687) (lf 7600878292670588829712) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369121227842879504) (lf 8265096200508301541416) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241820749) (lf 9002776796880513089548) (lf 6241820749) (lf 6241820749)) (lf 3342661)) (node (node (lf 10671562903) (lf 819738698689445912) (lf 10671562903) (lf 10671562903)) (node (lf 17114325167) (lf 9371900848231422787630) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 855765297221992468) (lf 15638257863) (lf 15638257863)) (lf 3244417)) (node (node (lf 10805780625) (lf 1008901980485435420) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 1044957718224109576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 1062939679261065252) (lf 16443662515) (lf 16443662515)) (lf 1144021518340046878))))) (node (node (node (node (node (lf 155653) (lf 1116999921246863400) (lf 155653) (lf 155653)) (node (lf 303139) (lf 113254932578332) (lf 303139) (lf 303139)) (node (lf 100344237589254090412032012) (lf 122604942229516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712114419) (lf 855774093315112996) (lf 16712114419) (lf 16712114419))) (node (node (lf 92918464454789) (lf 684626310076760080) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 8264961087021922041886) (lf 26941055131685) (lf 26941055131685)) (node (lf 974919) (lf 7010528434717234380808) (lf 974919) (lf 974919)) (lf 3293455)) (node (node (lf 7600842271574581174406) (lf 9150485859658302554128) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282388627) (lf 95661001654316) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 936825693676109836) (lf 1810645) (lf 1810645)) (lf 3424585)) (node (node (lf 12282159239) (lf 1008889885857579032) (lf 12282159239) (lf 12282159239)) (node (lf 12819226783) (lf 954863182198259764) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1062930883168141332) (lf 15503777959) (lf 15503777959)) (lf 878294295977984016))) (node (node (node (lf 1335443) (lf 107214061076526) (lf 1335443) (lf 1335443)) (node (lf 125355601207458) (lf 1117002666804314140) (lf 125355601207458) (lf 125355601207458)) (node (lf 8781650092566125297862) (lf 122606552842276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 8560226090190170095654) (lf 17114783975) (lf 17114783975))) (node (node (lf 80396297311661228071944203) (lf 954842291477118992) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538124849165) (lf 9150593953745941037086) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777753) (lf 8781587002582412951560) (lf 1777753) (lf 1777753)) (lf 3473693)) (node (node (lf 10035389090457605750792) (lf 83565836730392) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638307680295) (lf 139646432870444) (lf 34638307680295) (lf 34638307680295)) (node (lf 1013431976446263456) (lf 8707745985290935238668) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539285)) (node (node (lf 10805780617) (lf 1143997876692156440) (lf 10805780617) (lf 10805780617)) (node (lf 125908377215173) (lf 1117005965339246644) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016041) (lf 855775199403425830) (lf 16712016041) (lf 16712016041)) (lf 878297595049787416))) (node (node (node (lf 13221601413) (lf 123156241842228) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1144050653250650140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085573321) (lf 6272523563778688778248) (lf 123709085573321) (lf 123709085573321)) (node (lf 1999084) (lf 104457765879856) (lf 1999084) (lf 1999084))) (node (node (lf 79174300680324) (lf 9150341744470226436112) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810471) (lf 8264925063722461151272) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950553) (lf 747685508469276684) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 936836693155217544) (lf 7822131139562495524888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1384601) (lf 136347495530540) (lf 1384601) (lf 1384601)) (node (lf 1990851) (lf 765690005200125966) (lf 1990851) (lf 1990851)) (lf 3228009)) (node (node (lf 10478164980977407000588) (lf 86866519113756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 954873077803089992) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 97867272781874) (lf 69826438094895) (lf 69826438094895)) (lf 107214061027356))) (node (node (node (lf 11208351879) (lf 1144024269602144328) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 927828389891768350) (lf 11342766245) (lf 11342766245)) (node (lf 64327135043605) (lf 882793497022201864) (lf 64327135043605) (lf 64327135043605)) (node (lf 25770836088) (lf 936856480001851452) (lf 25770836088) (lf 25770836088))) (node (node (lf 113809185431691) (lf 9371729694952907980816) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458745999) (lf 7822320299542938452008) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810643) (lf 8781388846397831544844) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 83572884127876) (lf 83567984345112) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216672799) (lf 954858784151732270) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 1044923084413141012) (lf 16443547845) (lf 16443547845)) (lf 3506553)) (node (node (lf 8191075032088930599054) (lf 3490021404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906181) (lf 9372062998708729348180) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960209) (lf 7231889378995314442276) (lf 16040960209) (lf 16040960209)) (lf 107212987269150)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939367468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 139646432870428) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 87970863112212) (lf 1695823) (lf 1695823)) (node (lf 16443547861) (lf 1062939679261163556) (lf 16443547861) (lf 16443547861))) (node (node (lf 110511187435657) (lf 684626311687372816) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 8265042151815214858270) (lf 33538124898341) (lf 33538124898341)) (node (lf 1777875) (lf 936823494652854280) (lf 1777875) (lf 1777875)) (lf 3522833)) (node (node (lf 26939175854093) (lf 1116971880478769168) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834789) (lf 927837185984806956) (lf 33538661834789) (lf 33538661834789)) (node (lf 778271) (lf 1098955282677366796) (lf 778271) (lf 778271)) (lf 3440973)) (node (node (lf 10330573011789929414664) (lf 819738700165857304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564833) (lf 109956263641140) (lf 1564833) (lf 1564833)) (node (lf 13282196222757368004680) (lf 7674728321559367811092) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 89619861766160))) (node (node (node (lf 1409359877) (lf 1008913530592428078) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 123151745384476) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 122606955397162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147497) (lf 936842186350526506) (lf 8121147497) (lf 8121147497))) (node (node (lf 13624254603) (lf 6198817656675055681552) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 819747494782402600) (lf 1433647) (lf 1433647)) (node (lf 5973385241) (lf 639588116927201292) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 114908697059469) (lf 900803493189877784) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388647) (lf 1008906378532012076) (lf 12282388647) (lf 12282388647)) (node (lf 876647) (lf 738678309348737038) (lf 876647) (lf 876647)) (lf 3539287)) (node (node (lf 7969714099905612644488) (lf 9371873814539030609944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670170696942895236) (lf 1144030862041055284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 93469226270762) (lf 7315742763) (lf 7315742763)) (lf 900827138058944536))) (node (node (node (lf 7231862348606289805445) (lf 136350381572148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 6715371534432717832222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448465) (lf 7674476113383164837896) (lf 14027448465) (lf 14027448465)) (node (lf 8523833455) (lf 129749620326448) (lf 8523833455) (lf 8523833455))) (node (node (lf 9463480452) (lf 819734300642869264) (lf 9463480452) (lf 9463480452)) (node (lf 61027123585063) (lf 92364077432872) (lf 61027123585063) (lf 61027123585063)) (node (lf 9150593986187708924056) (lf 855771899526365196) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3309867)) (node (node (lf 12013723795) (lf 756688303235072024) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 1117005965339246636) (lf 12819259563) (lf 12819259563)) (node (lf 7047258181) (lf 855761998687109134) (lf 7047258181) (lf 7047258181)) (lf 3342701)) (node (node (lf 10478164998020038557708) (lf 1144001175226662940) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 936856485370658884) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 109964249595932))) (node (node (node (lf 1122313) (lf 136352529055820) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 1144001175226777630) (lf 11342749833) (lf 11342749833)) (node (lf 102762974708232082422267924) (lf 738665108900970504) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 1099008059235991612) (lf 3187075) (lf 3187075))) (node (node (lf 96217938927759) (lf 927820693310439440) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 954855485617045544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728667) (lf 7010510422517748121612) (lf 1728667) (lf 1728667)) (lf 3195197)) (node (node (lf 116558232961156) (lf 1116976278525018136) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564847) (lf 7822239238048180518958) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 113254932512796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 87970057805832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857723298000) (lf 8781415881189735350308) (lf 130857723298000) (lf 130857723298000)) (lf 878301993499017246)))) (node (node (node (node (lf 1335429) (lf 116561319460908) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 954863182198259740) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929465414) (lf 104464342835262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147447) (lf 9002947946860493013028) (lf 8121147447) (lf 8121147447))) (node (node (lf 7379382255801213173892) (lf 9371630615761105649680) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 1116979577060163614) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777815) (lf 936823494652952584) (lf 1777815) (lf 1777815)) (lf 3408153)) (node (node (lf 44533509398543) (lf 8265096187314162008080) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 1144009971319816236) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826975) (lf 936825693676208140) (lf 1826975) (lf 1826975)) (lf 3440975)) (node (node (lf 1261056275853246472) (lf 9150404799263056248856) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1614019) (lf 1117002666804314164) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 801730904363253796) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 1008913528579162128))) (node (node (node (lf 2483200005) (lf 107214597963828) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1008919572671741980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523155985) (lf 104459175182384) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130793) (lf 1098971775351783466) (lf 16712130793) (lf 16712130793))) (node (node (lf 1155085) (lf 7822131135164449013776) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 954855485616783400) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901705) (lf 6051198665889813790732) (lf 8120901705) (lf 8120901705)) (lf 3178789)) (node (node (lf 88520417976457) (lf 1008889885857382424) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282290327) (lf 927851479636181036) (lf 12282290327) (lf 12282290327)) (node (lf 1990885) (lf 936836692953399310) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 2080595979) (lf 9150593950447406153752) (lf 2080595979) (lf 2080595979)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 1071950180540858410) (lf 16040943787) (lf 16040943787)) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 139651063988276) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 8264898036627138740254) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206673) (lf 639585917098639368) (lf 15101206673) (lf 15101206673)) (node (lf 8523735103) (lf 936853181466918960) (lf 8523735103) (lf 8523735103))) (node (node (lf 43432789811215) (lf 954842291477250064) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 1116985074618105896) (lf 96218744414351) (lf 96218744414351)) (node (lf 680011) (lf 6125057699778824273932) (lf 680011) (lf 680011)) (lf 3244337)) (node (node (lf 15944596496389) (lf 7600815246673852039192) (lf 15944596496389) (lf 15944596496389)) (node (lf 12752076954) (lf 1144030862041055276) (lf 12752076954) (lf 12752076954)) (node (lf 6778560549) (lf 7674701296663068655630) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 819747494782369820) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 1144030862041055308) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 6272640672762163413028) (lf 16040911055) (lf 16040911055)) (lf 116559171977244))) (node (node (node (lf 40133852274697) (lf 1117005970372755534) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 86866519293982) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117540287063797563540) (lf 6272640657369000624136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293443)) (node (node (lf 113810124955787) (lf 1143993478645448720) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941055115281) (lf 7822347321140702724136) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321749) (lf 7010528436916257636364) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 3691192343) (lf 7822203197156533583896) (lf 3691192343) (lf 3691192343)) (node (lf 12819292319) (lf 1144009971320061998) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 765693303735009300) (lf 7449927719) (lf 7449927719)) (lf 3506559)) (node (node (lf 10805829777) (lf 139646432804892) (lf 10805829777) (lf 10805829777)) (node (lf 8560262142083443753096) (lf 855758701561626632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 882795691481890852) (lf 1990771) (lf 1990771)) (lf 954870333990141982)))) (node (node (node (node (lf 1597575) (lf 136352529055788) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 109956263641116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644899552838074382) (lf 1004396186398179364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 855775192826642470) (lf 16712130791) (lf 16712130791))) (node (node (lf 7379454317793767399556) (lf 783705503086903312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 9150512888952648220702) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023623) (lf 8781505937789120135176) (lf 2023623) (lf 2023623)) (lf 3522841)) (node (node (lf 44533509398537) (lf 9371954874934276915216) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325524299797) (lf 113254932578348) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709622460577) (lf 1098955282677465100) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 88520954912905) (lf 9371846792941266337816) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 136347495530548) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 936838893184614436) (lf 128108608430249) (lf 128108608430249)) (lf 878288798956634136))) (node (node (node (lf 11074084997) (lf 13086851124) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 1117009263874179100) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395977) (lf 5239505895649074839560) (lf 53331750395977) (lf 53331750395977)) (node (lf 1121531563521933528) (lf 1044928579018129450) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 42334217707533) (lf 7379454313390888255504) (lf 42334217707533) (lf 42334217707533)) (node (lf 61027123601455) (lf 6715398561528040243240) (lf 61027123601455) (lf 61027123601455)) (node (lf 14564368585) (lf 7231790286609372577804) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 720655664502898824) (lf 711652307498156056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499289) (lf 1144024264971190316) (lf 1499289) (lf 1499289)) (node (lf 1892547) (lf 6272631653468280750094) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 1269907) (lf 86864371630108) (lf 1269907) (lf 1269907)) (node (lf 13893165191) (lf 8265096208204882935862) (lf 13893165191) (lf 13893165191)) (node (lf 1941739) (lf 114359947362352) (lf 1941739) (lf 1941739)) (lf 1144021517937393688))) (node (node (node (lf 9597689991) (lf 109964249628744) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 86864908615710) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 7010429355525432049672) (lf 1728707) (lf 1728707)) (node (lf 140204243140798) (lf 1098992666072973360) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 43433863667727) (lf 783705503489703952) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 8264961092519480180776) (lf 131403384971407) (lf 131403384971407)) (node (lf 614427) (lf 7010501415318493364236) (lf 614427) (lf 614427)) (lf 3277107)) (node (node (lf 46732801187861) (lf 783709901133545496) (lf 46732801187861) (lf 46732801187861)) (node (lf 173726931255340) (lf 819750793317351470) (lf 173726931255340) (lf 173726931255340)) (node (lf 15638241445) (lf 87970862727188) (lf 15638241445) (lf 15638241445)) (lf 3375481)) (node (node (lf 88521357582479) (lf 1008898681950502940) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147973) (lf 8265096221399022469198) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040714415) (lf 8560036937906308562980) (lf 16040714415) (lf 16040714415)) (lf 136352529055772))) (node (node (node (lf 84122371432583) (lf 1144030866671910996) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736874783047434250) (lf 1116979577059967006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 778329) (lf 7674593206973476683784) (lf 778329) (lf 778329)) (lf 3178761)) (node (node (lf 6420178585566483398790) (lf 7822239221555506102288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369121227842846736) (lf 9150539916047970631720) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6241820701) (lf 801717702841729036) (lf 6241820701) (lf 6241820701)) (lf 3162439)) (node (node (lf 10671546515) (lf 900803493190074392) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 9150593962542034059310) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1062930883168043028) (lf 15638257831) (lf 15638257831)) (lf 3342721)) (node (node (lf 123705863905425) (lf 1116988373152940060) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 950349690724188172) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 1071946878650023972) (lf 16577880243) (lf 16577880243)) (lf 92369915838504))))) (node (node (node (node (node (lf 90119) (lf 95668450738220) (lf 90119) (lf 90119)) (node (lf 319523) (lf 116553870114844) (lf 319523) (lf 319523)) (node (lf 100344827885064449117683724) (lf 855760900584882188) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662549) (lf 882795691481989156) (lf 16443662549) (lf 16443662549))) (node (node (lf 110510650499205) (lf 5829855753602429288464) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350187) (lf 9150404802561591132190) (lf 33538393350187) (lf 33538393350187)) (node (lf 581655) (lf 7674611221371986198536) (lf 581655) (lf 581655)) (lf 3375377)) (node (node (lf 7600842271574514024582) (lf 9371846788543219826704) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16308953267) (lf 819750793317302316) (lf 16308953267) (lf 16308953267)) (node (lf 794719) (lf 1044912086343614476) (lf 794719) (lf 794719)) (lf 3457353)) (node (node (lf 6715326495144419672198) (lf 1116976278525083672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325167) (lf 1008906378532012084) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 1071938082557100052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89619861700624))) (node (node (node (lf 1597587) (lf 900827139535339566) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 1144024264971190300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 1044957720103157796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783927) (lf 93462515286058) (lf 17114783927) (lf 17114783927))) (node (node (lf 9597722763) (lf 1008885487810871312) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 9372062969021915398174) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510288981) (lf 9002947931467330224136) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 10035389090457605734408) (lf 783709901133414424) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512784544503578646) (lf 100060658843692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 9002947933666353479692) (lf 843877) (lf 843877)) (lf 3359063)) (node (node (lf 119307817394313) (lf 7822347312344609701912) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111478853765) (lf 1144027563506122804) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638012073) (lf 936839992696242214) (lf 15638012073) (lf 15638012073)) (lf 89620398637080))) (node (node (node (lf 11074183301) (lf 123151745310772) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 756691601769955358) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027448521) (lf 630578717843881992) (lf 14027448521) (lf 14027448521)) (node (lf 1999068) (lf 107756703416368) (lf 1999068) (lf 1999068))) (node (node (lf 79174300680324) (lf 9371702673355143708688) (lf 79174300680324) (lf 79174300680324)) (node (lf 34637770743823) (lf 9150368779262130241576) (lf 34637770743823) (lf 34637770743823)) (node (lf 15101272217) (lf 765699906978791436) (lf 15101272217) (lf 15101272217)) (lf 3195179)) (node (node (lf 3422724115) (lf 8264852997332330070040) (lf 3422724115) (lf 3422724115)) (node (lf 2039977) (lf 139646433067052) (lf 2039977) (lf 2039977)) (node (lf 1990819) (lf 765690006005432334) (lf 1990819) (lf 1990819)) (lf 3309929)) (node (node (lf 10478164998020038606868) (lf 954849988058529820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 1117002666804346952) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538450182190) (lf 936853186835775550) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 10939170844))) (node (node (node (lf 13355835527) (lf 113262784528460) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 954849988058644510) (lf 11342766217) (lf 11342766217)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25770836064) (lf 1062957271447273532) (lf 25770836064) (lf 25770836064))) (node (node (lf 87420906365063) (lf 819734300642934800) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 8265042157312772997160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635)) (lf 3506487)) (node (node (lf 954846693886673028) (lf 927825091356885016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216607263) (lf 1008901980485484590) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547813) (lf 1062937482922655764) (lf 16443547813) (lf 16443547813)) (lf 3539321)) (node (node (lf 8191210140627843104918) (lf 100059182366748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 9372063005305799114848) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927441) (lf 7674611236765148987428) (lf 16040927441) (lf 16040927441)) (lf 89620801290270)))) (node (node (node (node (lf 1106053) (lf 5100822572) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 900819985864507420) (lf 1368227) (lf 1368227)) (node (lf 44535523106831) (lf 10738098224) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117027414004498644) (lf 1071946878650122276) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 110512261177481) (lf 684626313297985552) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 9150485867354883948574) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827033) (lf 1044909887320358920) (lf 1827033) (lf 1827033)) (lf 3178773)) (node (node (lf 44531361898509) (lf 1143993478645645328) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834773) (lf 954858784151683116) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843423) (lf 801717703512834060) (lf 1843423) (lf 1843423)) (lf 3457357)) (node (node (lf 1261056275853262868) (lf 7600878297068635340824) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1556640) (lf 927851479636181044) (lf 1556640) (lf 1556640)) (node (lf 13282196222757368004648) (lf 747687708834709540) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 878301992559493136))) (node (node (node (lf 2483101701) (lf 1116999921649516590) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 136347495530524) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 122606955495466) (lf 1712209) (lf 1712209)) (node (lf 8121131113) (lf 1044928579018031146) (lf 8121131113) (lf 8121131113))) (node (node (lf 11476787339) (lf 711647908914774032) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 900812289283031080) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510288969) (lf 7010402336126691033100) (lf 6510288969) (lf 6510288969)) (lf 3473695)) (node (node (lf 88520417992841) (lf 83567984214040) (lf 88520417992841) (lf 88520417992841)) (node (lf 12282388631) (lf 1116992771199516716) (lf 12282388631) (lf 12282388631)) (node (lf 942187) (lf 87970460073998) (lf 942187) (lf 942187)) (lf 3391835)) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 1117015860944044084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960491) (lf 855777398426681386) (lf 7449960491) (lf 7449960491)) (lf 107212584878104))) (node (node (node (lf 1105927) (lf 136347495456820) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7379454321087469649950) (lf 1384489) (lf 1384489)) (node (lf 15101206729) (lf 8559919828922833928200) (lf 15101206729) (lf 15101206729)) (node (lf 8523833407) (lf 130849266171952) (lf 8523833407) (lf 8523833407))) (node (node (lf 9664831620) (lf 900799095143497744) (lf 9664831620) (lf 9664831620)) (node (lf 61026049777679) (lf 927833887449972776) (lf 61026049777679) (lf 61026049777679)) (node (lf 778333) (lf 882793497290637324) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 7748434236364146507923) (lf 756688303771942936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 1144027563506122796) (lf 12013887643) (lf 12013887643)) (node (lf 7047258149) (lf 936826793187737614) (lf 7047258149) (lf 7047258149)) (lf 3162479)) (node (node (lf 1302559) (lf 92361929850908) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 954876376337989708) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 1062957274937262148) (lf 17114718443) (lf 17114718443)) (lf 13086851100))) (node (node (node (lf 13745036271623) (lf 139651063988300) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637749925) (lf 783713200071098398) (lf 15637749925) (lf 15637749925)) (node (lf 134704738771093) (lf 738665109706276872) (lf 134704738771093) (lf 134704738771093)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847))) (node (node (lf 113810124972175) (lf 954842291477315600) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664227982) (lf 1008898681950797864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663131) (lf 8560036924712169029644) (lf 1663131) (lf 1663131)) (lf 3244349)) (node (node (lf 116558434312324) (lf 1143997876691894296) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564831) (lf 954858784151928878) (lf 1564831) (lf 1564831)) (node (lf 7047274567) (lf 738671706776043540) (lf 7047274567) (lf 7047274567)) (lf 3359103)) (node (node (lf 88521357598865) (lf 116553870049308) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560226109437932765320) (lf 1004392885984198664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15973843152) (lf 9002776810074652622884) (lf 15973843152) (lf 15973843152)) (lf 900827138461597726)))) (node (node (node (node (lf 1597573) (lf 123156241842220) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1008906378532012060) (lf 55528894308389) (lf 55528894308389)) (node (lf 100948774286038799349235726) (lf 107762877620292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523800631) (lf 765703199339659302) (lf 8523800631) (lf 8523800631))) (node (node (lf 7379454313395251101828) (lf 711647907975233552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 1144001175227039774) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728711) (lf 1044909887320457224) (lf 1728711) (lf 1728711)) (lf 3424537)) (node (node (lf 26939175837705) (lf 9150539902853831098384) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 100059182432300) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843297) (lf 1044912086343712780) (lf 1843297) (lf 1843297)) (lf 3457359)) (node (node (lf 88520954929289) (lf 9371765728147973521432) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630403) (lf 1144024264971190324) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 90170691387428) (lf 16712016103) (lf 16712016103)) (lf 1116999919636250640))) (node (node (node (lf 4630814725) (lf 109962102112308) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1117005965339246620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412361) (lf 104459980488752) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114409) (lf 855777391849996330) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944059559947) (lf 9150296708473952649232) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637904994343) (lf 1008898681950535720) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973286937) (lf 6272559594774731063308) (lf 5973286937) (lf 5973286937)) (lf 3195173)) (node (node (lf 114908697043081) (lf 1116976278524887064) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388711) (lf 954873077803057196) (lf 16577388711) (lf 16577388711)) (node (lf 1876163) (lf 1044923084010487822) (lf 1876163) (lf 1876163)) (lf 3375457)) (node (node (lf 10671579283) (lf 9371954879332323426328) (lf 10671579283) (lf 10671579283)) (node (lf 13893181639) (lf 954863182198439990) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 10737909808) (lf 15772246187) (lf 15772246187)) (lf 1008913529116033048))) (node (node (node (lf 2617368583) (lf 927848737836482614) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 9150341752166807830558) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229322158224) (lf 639585917903945736) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 115457101795695841518534718) (lf 936856480001851440) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 43433863553039) (lf 1008885487811002384) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971431) (lf 1144006672784982056) (lf 131403384971431) (lf 131403384971431)) (node (lf 1007699) (lf 6272631652368769122316) (lf 1007699) (lf 1007699)) (lf 3162419)) (node (node (lf 29139004497941) (lf 7822176175558769311768) (lf 29139004497941) (lf 29139004497941)) (node (lf 11946770586) (lf 1117015860944044076) (lf 11946770586) (lf 11946770586)) (node (lf 15906709733) (lf 8781505941087655018510) (lf 15906709733) (lf 15906709733)) (lf 3342703)) (node (node (lf 10551960982613777367054) (lf 900812289282998300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877828) (lf 1117015860944044108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911023) (lf 747687701318516772) (lf 16040911023) (lf 16040911023)) (lf 116561319460892))) (node (node (node (lf 40134926016521) (lf 1144027568137027662) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994466657705893576714) (lf 927828389891833886) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9003002018649834406036) (lf 747672308155727880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326211)) (node (node (lf 96217938911367) (lf 7379517363785671557136) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369121227842879528) (lf 9150512894450206359592) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510321741) (lf 7231889365801174908940) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 3691241495) (lf 9150368770466037219352) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 8265096203806836424750) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 765693304540315668) (lf 16040927463) (lf 16040927463)) (lf 3539327)) (node (node (lf 123705863954577) (lf 95661001654300) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302231115) (lf 950373879711924232) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 936838887815643172) (lf 7852679219) (lf 7852679219)) (lf 1008913529518686238)))) (node (node (node (node (lf 1204363) (lf 139648916504620) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 927851479636181020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912858300559) (lf 116009482977316) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130743) (lf 936839987327270950) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 79168327090192) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 8265096195010743402526) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630359) (lf 7674728314962298044424) (lf 1630359) (lf 1630359)) (lf 3375389)) (node (node (lf 10035244958226898321416) (lf 9372062961325334003728) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987297813) (lf 116553870114860) (lf 64324987297813) (lf 64324987297813)) (node (lf 1013431976714764496) (lf 7231979437793722482700) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829)) (node (node (lf 10805780629) (lf 954846689524023320) (lf 10805780629) (lf 10805780629)) (node (lf 55530505183301) (lf 139646433067060) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241481) (lf 1098968479770247204) (lf 15638241481) (lf 15638241481)) (lf 878294296514854936))) (node (node (node (lf 13221568645) (lf 113260637044788) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 1144030862041055260) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388905489) (lf 5460866824533992112136) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523833459) (lf 1062942977796046890) (lf 8523833459) (lf 8523833459))) (node (node (lf 42334217674757) (lf 756683907336044560) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026184060943) (lf 7379481348182792060968) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711885013) (lf 8707529812508821061644) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 936828446616682632) (lf 6715326495137909162008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2039991) (lf 113254932774956) (lf 2039991) (lf 2039991)) (node (lf 1892515) (lf 738668407435853838) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 1269899) (lf 86864908501020) (lf 1269899) (lf 1269899)) (node (lf 8486430125394151096454) (lf 9150539923744552026166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 127554087092272) (lf 1941733) (lf 1941733)) (lf 107212987154460))) (node (node (node (lf 10134560903) (lf 927851487487967304) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 819741997224263710) (lf 57727649128485) (lf 57727649128485)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (node (lf 140203706269886) (lf 1099008059235991600) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 81605370723237347941498886) (lf 7822203192758487072784) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 9371765736944066543656) (lf 105015105872015) (lf 105015105872015)) (node (lf 1007643) (lf 7674584201973245181964) (lf 1007643) (lf 1007643)) (lf 3309875)) (node (node (lf 83418980840616371454885892) (lf 83566373732376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 900815587817979950) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 801728704534691860) (lf 16443613413) (lf 16443613413)) (lf 3408249)) (node (node (lf 105014166282383) (lf 1116985074618007580) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455614601) (lf 9372062995410194464846) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773255855) (lf 765702099828031524) (lf 140203773255855) (lf 140203773255855)) (lf 139651063988252))) (node (node (node (lf 110511187370119) (lf 1117015865977405536) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 1144001175226843166) (lf 11745452171) (lf 11745452171)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (lf 3293449)) (node (node (lf 7600770206283894702214) (lf 9150404794865009737744) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9371900844932887904296) (lf 1466419) (lf 1466419)) (node (lf 6241755165) (lf 76969840869388) (lf 6241755165) (lf 6241755165)) (lf 3342663)) (node (node (lf 12282159251) (lf 83567984410648) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 900819985864507444) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 801722101559345172) (lf 16040911047) (lf 16040911047)) (lf 878285499884830736)) (node (node (lf 15100813465) (lf 100059182432284) (lf 15100813465) (lf 15100813465)) (node (lf 59928820162573) (lf 1004392886252634124) (lf 59928820162573) (lf 59928820162573)) (node (lf 1108019665060905138) (lf 1098968476816900132) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 107213658357800))))))
set_option maxRecDepth 524288 in
private def p25333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e42a54001991a001c638800104a231f4127832d0426097c650857d049601a4035801b17ee2fe418585350bfa128c31d834b099616a2000cc8d0002052c1568007075a31c20a5c32d0426001c63881a304ee091412682690b023284652854f043a321c1a68c9519360a6415e814a843b084c0038c71040a0a1415a85af04f21b243ad86b9043a00d47388c5e84ef0cb4109801b0615068e196821317ee2fe429d8541061217f42fd824d194e003c00c806b00d201942518c5903460a0c64341a3800e31c42a9820505660a1405182770d921d6c35c821b063e317c0d18164875b325414c814b8e8a052a1d1c0070db231c2000cc8d18fa000474982b7069a326a000cc8d00021da435a8c950297001c6388205053216ec65383ad1946154410d821d18f600ac01b814b0746327a1d6c2130bf619bc0038c71040a2fdc5fc855f075e086410e8c7b0aaa153c7388c9f19420cc41ca804908e20f741d643af8abe001c638802b006e00d464f8c5f072a11c41d745bb840a154c18d821a800331f464680010ea116ae6518ca50b5616ea000c6bd000e31c410283230da208d429380011d461d1410e4ea3800e319c6384751991a084c0038c710ea20c2c2fd8ca718ce001c6388553040a325418d86ef04351d46646814b000e31c43a88c67853232523a8c00718e2317c01a820518f608643a2c6b70ed61b4c17b46ef8d721d6c377835c8db3081414282768da3001c638820506460cb463e8251046d19be197814d061519b625e84a2874711c40b642f980d6092a115c0491d15077e107800718e2325463d830d06363244653832d0bf639c2003c3a304ca001a050c6d5009f1d6c3a2400b837e06f401440078142001c75483a304de32841a3833b16463a943178ca6800f31f41d1826f194215c46338e93190e08241278c91000e1b1c33786bf046e3a741928c591936002c2d78ca505ca3ad2005cc9118ce3a4c75480a1160a31f41d1824f18ce321c1048e9304de32842b880070d8e19bc35f8237064a326c74e8c590472013c3a886c50cda1b441158ea9191a0b9465282f90b92042420681df01fd001e63e83a304de32842b88c671d26321c754824f0142082413c82770a5e001c00582390db20c0a2d6c2090d7a1b1411c800704f508ae2d68ea31922007c0088c671d2631f464382090746093c106826f194208ac2b88535046e0c8c18545ad813e00446338e93190e0824754820d0b593a8e04f801118ce3a4c64382091d52083475185ad8d7e19bc363827b0b5a3a9c6514ea3813e3ae475b8c671d2631f464382091d520e8c1278c8d046e3a741928c5919360b9465285af1d4609ea75ccc7d074615c41378ca09d6f319c7498eb48cd719ac0064eb59d5202845824eb385aa019414185390499319e1d1826f0be20e8c1378ca104ca31f42b882071d52093c0508c8d18ce316402b82b904721af433686eb06ba3252633c5b5041a02bc16e828283bf077c6334eb1840e0ab411b8239064a015c64d82d918b13abe0218ead841a08aa755cead05f90e8e1068225074632342b18ca30546088c626469d8ed21b5a33dc67b0d3908a6106856304511d2e1ca83ae8bdb01ac25144018b760bdc2f6874a874702841d18c9f0682158c6518223189a100458d4223841a010c1114e9f80ca09222f6c76b0da50d06106822485c71da435e40a1991a08341a080a1044a088c2b1804319460a8c62640a1868208340508563044902861a086c1194e328c646820d074608941118c9f0a6215740078043008e32846268c5f08023a7c18b80a10bda324419682e28d8308342b3822486830d0464886c1008e317c1878c948d830d04648820d0456159c6538311192919c633886c09d5332341068ea90456158c65182a119290d061068eab18be011c11585351ce2052c1a04ead8d7a1da4368434186820592755cc95063a329c19d8ea49d53010c6268c8d053e3252753c56304553a9610685670bf608ac009830a9d471b1433686d105ed3a860078011049214e4141480f872a012c2b483aa90171da436246d98d7e1dac36c46f980320a0a341c20d04450e8e106804b0ad2089a061c551006a0882050cea10b122c6c156880b101e00ac021804b008e313474f8c9f18be15340508c8705ba17c2050c0a1018619b4362827681871a0c37c80c302ba0e8a750cc7d101a2c2c74982b90576316465280af0b6a0a0a74fcc4d18b204fc08688d09d3b082402b82c304713a6e3438e998ee21aa274bc5610c8504160eb848b0d5a1d8c3944103820600640824c858bf6183a63dcc71192a0c6462f4c7591e6261c03a8b948583014c2b8823885630ac463a8c81056e3212158c2c118f60ac463b42c185820abc6454e958baa152a383c7590e0d3a4e63e8c8d055e321a748c25904a231ca747c50f098a14821f2c5111cf90f761f283dd09453a3673a81ed07eb06e401443ef87ea12441f74e8b872a11c42b283ae9d131ce42cac76d0e3d164e2ca85270b253a1e27e8469038a3a163908e838ec61a8a740c4f9038a146473fc6a10eda1ce238cc3f7080919e633c87189cfb0edc2154e7b86920d1452b4e79832639de35487710d2539d60be81b703d90b8e171824c9ce706ec0f3409181220fc2267c851109a152a23ec45908fa133c23540ad82ee074a054c0a9015a13c2738c14b0615) (q (ReplayFast.packedGroup 6 0x64a295c1b10a1a08ac55c84b109f2198c55d85130a56146437487368df305dc0d8850d04562ae410081fb156e253425886631576144c36d818f0d261ba61b887710cbe1aa42ed80ad06c22aa236dc157155518261158ab90a2a07d40fc88b9156e141c25884f90cc62aec1be865f0b82176c2ec8aa9156610ec06b85190e6e1dc4389860908310bde4e78aad0db6291c0bb86e905ee2adc26384bb129a2ad4377c15909fa0c94376c6010b050bde249848f04562ae433182f715751bae0ac818e8dd31ba455b81df8a1e077a374c22b1572198c55d86e586e20e3a36dc9cf04562ae455686db0dca2adc26384bb129a2ad40ba84fd02b20c943018aaa8dcb124c1158ab90cc616b455d46dd88aa148a36dc6db1576126e1be85150936197236dc5150db6077c55b46db8456198c55c43898a2a0e24739428186fe0d4c1aa830705011b66226842a8daf16f432142258aba0892368c5150da11b4e25784430a31126e24d84a10da30dbc73944778a0a11da13bc45b04ed1ace37b86b2845708ac4e746cf8d5a0c9c365c7630dc91ae60c786b18e761a863b18696845708ac3508583156d1a861a4894d0d420cfc556817505f22aec285822b0ffa1ffc27c84b3031e1a5c3b1873b018619142de85bf15621ac435c863d0d931874363c6190a951b1624586930ee21c9a35ec3110ee21b8c19346b9887a168c55745298a521aa235ac04102ca007c06645ff88be17fa358c4a5098a132455b8aaf0a0e10f428c46a186922aac0ab894c8d370b24727466f88b611da30dc45b08e518261fb8ab08bef085c34a414b836205cc0a581d2813b39dc0c7409b8136003c04e45838a06191a115c22b1576186c28987fd0ffe181430485828ba72aa42ef8ab284f3116413c45c78c3616ee289865c8b5b144c2d5c37d0cb9160e32d852f8b9e174c2a545298ee21cda1d7c1b901c20792192c4ad08b20c921aec6f70dd108ae11589ce85f716cc141422b86ba0ebc3058ab505f608aa1ffc7710edd08ae2948a470c162ad4253835d036213f422c850b0c0211ac38f87210eda1d8c39c86a30a3207142978ab107fe0ff46b3822b1b9d0d762948a470c162ad427e84590a1618041ae8ab7094e14bc555815d156211ac38f876d0e721464217843d155e154e2d185f286bb06c427e845904020d740ff88b9129a12b40b9846b0e3e1c843b687630d561a5435181d10326154608581c48a5f2aac0ae86090c0a13f422c850b0c021ff43ff84a708d61c7c3b687390a3210bc2de82211562165c2198ab31d2a17c2294c60b156a116428586010a5207e40f881f5156e253445c89cf09ea129c0ac846b0e3e1db439c85190a57110455845298ffa18141b781bb0a2a39cc1a9817d03060c2a140c2810a95149e1c081831ce50ebe55b827b8a1e09ea1d6c71f07471db4381435d82b20d244a6432588d6063c180c71f0eda1a5217dc15d15550be630d851305ef0dc432e42bd8e3e1db4355427b898a077a13cc46b0e421d8c35181c684431814304854a84331cfc35842178eda1a820efc5030a41052e0e380cf8d521dc434f40c38966146201ac07b0d7a1da433e40338b0a160c2514009834617ec013854a800b083c2c282f8800332340038c7118ce0002001c0410199000610c8c8d000e31c40008ca104be033c35b876b0da60ab417b4001843209ec64a80011922001c638803518be000c002835d0dd61da43628008800b0814294852f0009000e6468217043209ec08482ad000e31c410286dd0eaa1b2c0048529044200ac00180330746313410e8c86801308640048c7d042e042464682ad000e31c41028279190e0b5462c810d189a010410e4035843209ec0ef8c9b055a0004648800718e2081401a81470186088465185270a5214ac18186dd0eaa1d4c2f1814b194909ee10c86ef192908d639f869a843b02ac0624009991a001c6388251000232440ef8c9b064a0ab410280cf0d6a1da435e86d7046a002418042178432325410b86d30ed61bb41ae421b8a4e14a42e3421980023244003821918e1085e64682ad05f5077e0038c71042e321c2d681de842f086c0038c7105a632341288c7c83bf086c0038c71040a077c3ad86c9191a094463e82e105be0eb20efc2170db61ae410d800718e20814646825118fa0b8416f8ca518b209ec36786f50e9a16ac0008c91000e31c410281df194e0c542fb80058442001418141df800e31c410283af03be088210bc6db04360004648800718e208142958217043a317c0a38302843b001c6388553194e15541158c9e84370004648800718e2081410e8c7d05a60b8416f8c8d190e329462c828504f61b243ad86b90435087664a8551190e0004648800718e20c341468551190e001c63880cf043a1ad462c876905ca0af465245ad850a32322a8c0011922001c63882db191a32942ba8eb10d7a1da435a8c67000232440038c710437033c10cc30d1929033e0038c71040a086410d802b006e00d42a98c9f18be3a2c65340cb8196004406744718b0216d437c824c87bb17f425142bd8b5e0af21d6cca518b209ee2d782c9014609ea10ec057058608141ee82390a4e14b410d821d07590f7610286bd0d7e1da43b586b50d8e086c29483ad81460b0c13d42bd858a15d42d642778a0211da10ec80b0d69068e10985fb0615052e32a85c680d7) (ReplayFast.packedGroup 6 0x17c276cc52b08293b5e38787229dab08b413a4ed381a2087a768c4bb03bd358e1ce8d629d9f15941d54d8d873a3632766c5030a45149626285249d97137420b4ec9875a0f62763c5b90c892ac627f815915613b16261851e9d87156c1d54ebb8b4e0fba180c30103193ace28084bb0a3d3a86335868e9d2b012c2b48eac9d233ac432d4e8d87ee1052743c4f91d7d3a0602483aa9b9f387475f4ab1873a1df623487250cf61b6a3b6c1750db51dae27e8ebf0e761da635086da8ec717042dc85ea8ec31d3c2f847598b460edc1f54757807600fc23a417f82fe00a23aac5091d751d3e2d88e948e9313246e7427989fa09e20a5c50d02951cfe28a8e8c8e6b116474347338a0e3a0237bc6171561002610980088db3144436c46d38a0e1b4a32bc2111d6511c610884708743095c74842c184b60b02181c2111d41075628681d484fb082c1814239840e08e211dc207047508de10382368413082413e439187220e82236c45908d9105e284841688d71164235446788b2119a0ecc50d03b1074628681d083af14340eb441d8a16195a20dc50908391066284841a882b142420a421f8a121062102c205043d1b8637b86e08d031cfc34046b78ed61ada052c75901491c3e3ac870e8d171d6434546fd8ec61bf2385c7630ec11bfe3b686fe8deb1db438546778dea19da398c6f50ef91cbe37a87568e5b1bd43a446fb8dea1bea342c7350d0919fe39a867e8d231d5434843b58ed20ed2335c7690cd51cae3b4874e89c31ccc27047298e62138237fc72f09c1122e396848a8dfb1ca424546818e56122a1dac6fd076919de37f83b4814b1a04052400d8cee0032339c67300193b060bb81d38a1a074a75fc4b30a33141c28c4e9f8bf60534197830a874b14141d24c91888e32423a9c2010ea539ce1078e9e87530e541d4414f88c2053a113c20d044d092e107824a849b083c12645238a1e148a290c50f0a41147e287851e8493083c1244247841e091a122c20f048911ee22d847a88eb116c23a447988b611e21fdc39907f50eae1ca83aa884f144421345258a1e14921dfc397077d0a0e10882828853144421444258a221092215c511085510b6288842c8cb7144c32d465f8a26197a185c213061539c61098e7083d714540f541e58a2a0792330c5151ce5079e28a81e683d314540f443818a2619820c1c381030539d628a8e7482f305e40d641ed8a2a07b275ec4f506493aee0e884dd082d05ae00d816a9d7305d4061c4b30a0e064c35880c29d6f13242d1863c9d6b04ec04d43a588b618341d24eb18c1a181c2974c7b82b631ea754c5bd0ba53a9e2bc85a89d4714441db84a29d273124675825b1a2d0ebe28a83ae9d1705d4192471f8e3e1db434a818a87470ecc38c83d907461c2a741c71f09121db434a81908ea31d4431840e181c2039c014438982f60e220f9c1f30a4d39f6286817303a50896106822487bf0f7c04d47058ec61c1270ec6b10315373e2d184530be617c42df85bd0bae359e2a582210c3218f2651c5bf1945329e21e8b468d4f1bdc35341f78a0607da652c079119d328e2de854a992317746484ca18a0616aa36ec43116850e2e1c589ce83ef143c0fb86dc993f16243184c9b8e261c02648c51501f639f2234c45908d1323605d81c8990f02ec1fb840898fb05cc0ab84fd18f7180c1924c7189fa319e0ac832498bf01dc0934c598b62174a554c4ff15511bae375818f16a2054423bc4bf08ed09e60ae827897f30c5c18881c68dbf1ab4365832a8ceb1b7c00687350ce92fde0b9818e870f0e1c4e74abb88a617c255cc073032502b6286836501592ade286836101592ad6265808d028a050c05380cd008a01041f68ab3893e06b23b8c60314b91a3637b868c8e271dc438942fb80e601dc4b1419584220bea0c5c1950902062a558c3630cb9273e28989ce88ef116c23b4aaf887613e428383f715561a1c34587710eb21c4c39e841708fe1462556c4590956057430184fd08d52aae05d84350245291e2c584b500ee0ecc21c83da8c3b18742cb863c88e7128c31e85a3077d0e961d28472939f176c32f44778c1611da4a6c5b50b6617ba45ccc8b1c3a094c6f946db895a1baa32ec22f06550bde22383e48457197417b89cf03f2291c0d881ff129a05cc1158ab90972080445c85030b561b6c557807515621a5e0c684ff01761a5c74181c4830714540c181bb03d92aa605d81c490171834303854a8fff057427e860304f11ff627e81590ee705cc19242f785ee1dbe1b5838e8cbb197455b475b89d20d4a293c5150a4d1c8628787208ea7143c36e47518b2a1d7a3a6c08300fa00a232ec2f704562ae43318abb06ef144c31383770cb91d1622c839d08cd1c9e01c80c88dc71dc43714721898e148238bc181014e00a2381c3b30c131dc4393848a8ba71884312854a8b57143c22784c30a3d14ae3b9851b8eb21c5a17bcaad139e0bdc2e9848f0926182445c85ab148e05dc2958ab70a36131c25d894d156a1be627e8159064a1aa630086468b5708ac55c81f9156e198c2d58aba8c1307d437c8a468ba7182452386f9117214ac55b81ff129a08ac55c84b90a562adc287817703621434281851f0e062aec36d818f0d261dc435480ad03a20d7c1b080d50ba6197a381c22b157212e40bb850d06ca02b4354844f0ee22abc34986e980ea))) (q (ReplayFast.packedGroup 6 0x3cbc4b5878712c20ddc4b786631edd1e1e3c3896f0f1218043f18f27127607d4445895f09fa057423585950e72146422089648fc7180427e86ab0b2a11ac0ae895e8f131e1c4b784fd0c8a16e42df85bd12ca1e2439b87391d32085c37a8f27127607d444580cb088202ec2058409073a13741fb8963038a259c23284471a4d1e263d187a10a32198c21e896d12c61b1e2648eb70c3a1b1a3c3cf4312da25943a485d912ce10cc4af8f511d122ab23a4c3710cbd14a62948f508dd73cbc20787870dd61d2419f8b5702b21e240fa88d7067608ac039818b0d2a16545568b208f131d2419f8b5714d205cc0ac84fd0f111d26797874882df01cc0c5416982de004c0b447498e9207d419f864b02b20cec11588d100e638747b247498e9205cc19f87e28e930cfc3a481f510191d2619f87488fc7198c535474982b213f436d86630d2a1a8453582170b2a1cec0d884690a323dd40e246eb82b213f43a48b2d02ea1bac3c48b568dd71bac53481f511ae185c0ba815909fa0e341a386db064a2c8411586930d2a180437182170c8a16fc5a180cb0682191c05d8ab10eb6073459c82ff0636168c1948cd904b23382375c1750dd51d263a487e303ea233a468c66311b1233e40681750cc62cba406c64b0db6198c35088d90e763d923f1c7490406042479886db0cc61a4c5978a6b0eb33a64793474982b213f41a3822b0e9207d43ac81751e6201cc0c586a10e7614642208b268eb3056427e86db0d2a1a842ca873b08d214641cd842f0fc61b4c21d844116662cfc26487588fc713f436d86a10e76146434986e3119a234437b8ab1086623244678c9111a51d261a3822b02b213f422c820302123cc436d86930d2a1a8410b85950e7611a428c874914be2c9c0d883fd03891d263718e990a16185c79386f70c121f8c3f28a5b07861d245304787881e3cbc7b8878706ee2d6c40681f511b6056419d822b164a01cc778480d96b229b40b98f728f0f056427e8787165a2d5c0ba8789864a180c59047879eee07d40ac84fd071a1e1c3c4848702ea2cc41c5865f160e17042ec8b271652110406b8f511e2210623c4c15909fa1b6c19286a10c021cec3228519088220323c3c38d0f0e1e2479888db064a16ec3008f799d5219127bbc20302123cc47b94f7587fa2d127b9c15909fa0e3436d83250d2a1a8430082170b2a1cec32284690a3220341fe81c5036229b43f187e51ee520365a3880d10223dce75485ba9ee33dcc19f8f709ee73d0c5ac4f71881e3cbc0ac84fd071a171c59881750db61a5435082170b2a1cec5a384690a3211041fe88db038a07d40d88a6c902b13242d183ea9027204c5aa8e791e4d204e2818813102a31661b88c590c8d3dbe19f896c8aa31aa4180c173036212b40ac84fd060211ac38e87251d321a9c2a881d09edb180476342bd83a60af42354657815e195a7a5c5570c891bae0d88f4b0d5a1a843754f4b815a0be45ac4f3381f610b277ac5b505ae0a0a207c40f040207e444d89bd124a27bc0b984ad0a0632844f480750c8e18044f289eb02b613ec18047c1889617742f846b189ce147a207c9f1081e0ddc4fa86b10cc627ca358c33f081f279c4928f2f13de27c4207817509ea3d743e187c106e216ec75486450c023bd44f2440f93ce103c799817513ca27ac0ad8441031e1ac47a8440f82ea141c22c82f913ea185c7a5836509ce27940ad818f0d261a8474c86090e76075c1d88f5101a2103c217842713d93da67b4896e9ed7169c2f94c858abe32127b4c66312d93d9e3318b529ecb3d442208f63968e198c5a24f619626198c58a4f5f81560a0a7aec9f30cc627d27adc6e30d253d661cc84f09eaf03740e84f5588ce3d4e1e286309e8b0d9c7a24f5189ea14627a7c5d908493d3635486309e9712b432389e50c0216827a4c39d1cc93d1e1b08f4581a6075a7a1c38d0b8d16860b9815b031e0c9434984d31d3202b22cec59d0b42152a7a0c67700193166324855f0b76316432f4f3f8abe183a79ec66316493cee2af85b10a953ce603980c29e130354784821e9e6f03540904f3581aa0742799c89b03ea26f2798c17502e623340fa8a5e9e5f3cbc4b484b316a13cbe25684a712d53cb60398eb88df71bec35d4f2b8c2a18c2794c39d02ba1cd2793c1b101593c960d881d29e470efc2514ee581aa3b9276bc4671dae102a790c4fb0e323b5c233469f8d3e3a643898f0b9e16074278fc5a7089e0fca78ec5bf07553c6e1db84249e3306c40e34ea98b7e3aa2746c493094206b23aac3b31d1903ce0f680f301ee00a22e1c3b30ea910062e285c308013c5e29485189e2b0c1c2ff4f13873a348e05d8d228ad315a43a54f118a361cf2786cf0d08d53c3e2348f0d8b2a1ce428c4f0b890e105a784c4dd03a13c1e2818efa9e0b085c0e24f0380ea062a779c0bb1de51ae635c85189e0301141d54eff8d423ba277ec4a103cd0c06180846a9df7130c29046a588121c3c352475581aa1d5277cc0950036059277bc51b0d5d3bd60ad83249de713fc10b86f5038a13742024ef18e3e2ab21d3c08b074e0fb2777c1bb03d93bb600f8164875b0eb42334eeb8b6a0a0a774c6ad0e2a1d52773c17503253b961d98416830b023c2d3814502860fbc02280a7019905fe0c2817e9dc7131428f4ee18922147a76fc7371dbb3a640e84edb8baa) (q (ReplayFast.packedGroup 6 0x3cbc517470d947a282c0ad870c8cd30cec1a28347078e148c37686690f723c1c256815909fa11ac392867b1d162ed478188fe8f731154766466986760d141a38f7d078e148c3348f87122d19a65d581570a2e093c2818efb179a01d47c68c5b04ce09b46ad8d590ae2153c334858f009e1dea3acc0ed03d11c060ac84ad03620272291c9950dda24dc4c389b102ba13f43dc87bb0a06077c62c8495094a26e4368846b12921d6438e43c7878e0d1429187010ebe2512380c345078e1c04450815d0a463df428181df0c923bec32384950abe1b444a089430752358a291c8a1078e1c047be83450676148c37288a28a473c1c0e785030a461d4c406838f0c920db42f285bf02060ea44688891134e25d406a85c51a7523460ae8aad0e3a3a644688d631e4e262a468cf271319228e4688f070a1a265c4d9899d02ee11642558aad0e3a18241d98763135922861e38701068a0cec499892b08b212ac30186151e0e24b449784fb073a119c38e875f124214340bb8609076624c43b1c50310191d7e368849503bd1c3e0ba817313811c3677d84f306491c0e30a8613143514861bc80ed03d51056274837d1dfa16b21e3c70106760f1c2908aad0e4a19ec3b68aad0e4a19ec391870f0e0e1c743898603097213f4783850303be148c3a9880d092a10bc38188f711f223ec1ce83b307ee0f5c20184150b121d8a381c1570602062c03a86d11501148638083c702ae3df419d8703176e140c3a9852111f91c0e30a8701078e055c78384b91efa140c2918753101a10bc381870d122214241d9817502ae1be460586c48e1b05d430a84b91f0601d46068c0b0d261a547c68609078a0ecc7798bce8e07055c4818bc50a4302ec79043c786760f1c50a85031e0e288451584b90a4614843a9880d085e12544528a3300ea0ecc1fb8703082e1c543508ee68e07034406b80d513f2271c1bc81ea878f3c1c380833b0c06056c1e38a0f193e28721e3c70102b6180c25c833b0a06148c3a9880d085e1c0c386807503221a542ca8f2f078e1854508470d8972228445186150a121d7a381c48702ea2844450839d1e5e01d47644701868a0cec7c2845909563c1c3818a0313fe24a4500839d0c2a05d42818f071402148c3a9880d085e227c50280750a120ecc304870107b11c0e7c28f7d067613f438681591aba140c3a987031aca045c790c0cb19653596255818b18b61a5413985951f163592381cf070ea623a425584590ea61c0c475871d164d1c0e7838753101a239c47488ed0c2a05d428487028e1b3e141a285031e0e25f44bf839d09fa12ac2918753101a10bc446898101760ecc382c7191e421c34382862f07ad3e366b2827318b53e2e317846a8ea312ac3a8846a98cf13f40ba8c669f0b3e1438a86ad06762e141a2898302ea3c1c5c88503071e148c3a9880d06de10bc4778ba10b8629e27c4c1b11cf93e1e28187529f0b0d144c1833b170a1a842818f849f0712e47c14f8589721d4c77d88ef17223e0e03a8ee69f030fec2784f7f84321b9a76bc4fb073a3b5a6b0cd61061a35627bec34502d102760bb809d1d813dde2d3845307dd3dd67ba8f7b1eee389c1528cf09ef70a1414d829919e53dde146828f19fd3dd67b78df119b20a4c6ef4f6f9ede335c14f8de09ee70a1414e82991c7d3dc614682911c993dbe144828719b538d67288d0d052638d20b5c00f02d53d9e0238f658ace3ab23b9c4f50ee53d4e5de8603170d3cc62588f308ebf11641e3871d0e4a1654304867b0ebe06441e686309e97252c331894688fb2a143318a8888db05cc04e8e7c878f116423e846d078e0644349867b0c121d9c7a943c7878e0f4c304875d0c613d0e0bb817512913cc625584b9135d3cbe27d846a9de315ec2bc84a29dc313d4235499b894e12b4254899a9d7b26c42598be09c3b1bd420445598ab23d2a693c5631d59327e27d8e8a96db05d475e4b4982ea063a59bcbad06ca2e12593c39d08d12a1e1b2836716d9234e3098615178123463098615132d233e0088282902705cc543480d8896148a3c4c38d06a51dc64c3876d17111bae1db844707e5103e20786eb12d21dc410081f911aa299c0d881730a06328459b84b700ea1e24595837716aa2c7c0ab818d0d263a6473e81d106ce034406a8b0f1692112c2ee8ee108551e2610088d519422cdc03a84b703f2299c0b988128ee325a47978b510ee2299c3c481f511aa2cac0ba84f9163e1be4350873b0a3211045a0477196a23cbc4b4877116561e261bb8b55067e3d9a3b8c77116a61e243f1c66316a91e260b981b1163e1be43498e99070e2adc587477182e63d0c5aa8f270d5a1a8458f86f982ae063a375c40f09fa1bac10081f90df2222c49d81b10ee225bc3c48961067e25b44af815d155a1c9435381c5017625923c4cca112c612a4281850d08b205dc79386170d561ab42ca86fd0766259c2258ee312da2ab44af477183f224ec100888b06ee3d0c4b0896d0ee2180c4af47718c2a12ac0bb850d08b21dc435586ad0b2a1c2c37e846707620e6c3c489630986113c64f83ea8f130e744b2477182ee074c7a3835f139e257237cc6eb03f2080420784fd02b212b46508789067e1be453588af14c201d43b8871f08d51be628186f88f13328428184ad03f21be452f8a6102ea2ac453146f982e61be2375c40f0dd6) (ReplayFast.packedGroup 6 0xc9a370c321039e0d141a38f430d7213e41e381b10966063c34a82171146071a35cc345068e0c840c8833b178626d45f0870106be0d941b08be7139e2df2190c6b9068a0d1c19083c703220cec3708aa51542204c27c84b30db61a5435085950e7611a4743839b085e2a545588727151e22dc3a3c08f1d751b8635c8345068e0c841e381911efa1d1c0ba87e303ea221c27c84b30df21a5435082170b2a1cec74388931af20734370891708d20ff44864893868a228c3f1488782ea2f8448d84fd0db61a5410b8bd7017607341ad8b568fc70dbc1c7474786760d1c0c88321068a0f1c1b78bc3177e0e3c0fa88ff0e4e2ee235cc345068e0c844a4836f068a0d1c0c889b513620f1c35c889313461c9e25384fd088202ec28c87330e72137437a859508123db4235471d939e25da35cc1f5071d0c86190837106420dbc0c886b91546198c54f46b986760d140c883210e3a0e3455687250cf61ae43b68a848d732ab4392867b0eda1ae238ec37106de3d2a35ec59100f619fe33f87468d73057430188a10cc605c43688a8888fb110435c432186760d147be8191064211f435e838e8ddf02ac39346e189f21b840c5811d022e146473f81cc8dc313e434a86a1042e1cec0e6811b1d0d1af6207835b0d7a055c6bc86ef03ea1b82377c15706b63cc454f8a8309f205d40c78a910d2a030410b81cc8dc3055c207835b04061b8448a82f307162dda370c6e1019624240608cba8dc313e405c81cd0d46085c35087390dc2062a35ec40f06b625140fa88910172273c4ba80cb05e633fa23ec6bd155a165439c87250cf6057427e860306420d140c88f311efa0d1c19d876d0316228403684890ea2162423e46e1823a3a1a23ec38f0cd216ec23e8493093a188432f86410c1e17642f98565085e0fc428c845703ea2a1235ecaad0b2a1ce438e871302ba13f43018321068a06447988f7d068e0e3c33485bb09d21284308865f0ea217042ec858908fa19042f9842f0a32251c4d089a903da0fdc769447d91463622190c33b068a064435e86ef071e2ab439286e102ba180c190847c8ddf2ef43318bc08d7b0d140c886bd071d1bb63f18b508d7b3cc435e815702ea1be434a86a1042e165439d8aad0dda2a8c5f181f51d0e24642208bd48ddb198c54f81f5122a2f4c27f80bb1146073235ec6bd135e198c4d946bd9e962ab439286e10c060574190c1bb06a60bfc451832083233df41a38345067606441c681f904021af437786ed11a6140c45988f7128a221c0ae8ca11282191c324855f1286032c1d480bb073a32f247bc4b902ea1be434a82170b2a2ab445a86470c92157c30785fb06a62a4420781af09fe0d6c64648b3927e2a0c4598157155a1c9433d818b194201d454048d391a206c435e820111ee23e425c817302ae063c34986950cf63a642ca87671cfa07445568bc111fa234c2818a8701aa2eec32386010c6216243e048f9932212ac30188a304f123de35e88f70362080447c83651e4e1aac2ca8aad1122267c065840f01760d6c68848f99366225427e8aad02ba1c9435381c50176269247bc1770362080425c86f902ae027434a8365042e16545568919081e0d6c05c81c28ddb1bbc19d8345068e3df40c8838d0d7a08040fc88f70dda24844e3870f0c06056c19284fb13891bb63768a151256180c0ad870f064a13ec50846ed8a1a18540bb86ed11f2221449989390a06116425583650c8e19242af860f0bf60d4c0d780ad0d5a1c2c37e86310b5624b41d4892f124a032c1e280bd1a3d23e625c81770a06191c47c815b0b420c9427d8a3091f3140c25c88a5147e19242af860f0bf60d4c0d780ad0d5a1a8477380750b562882377c33b068a0d1c7be8191071a1af410081f90dde27fc49489bf0e1e227c503845911f2262e25c8615131628341b2899d1e8e075c4fb80d50bba28124cec4b90d5a1a840c98075194228024c5c50d0bb2176c50289f71e8e1ab435086fd03260ec41d9806d1402130c78f48f98ee2197c5064771897218541b28ca1140201d477386931d321b8c73e8327035e0bfc1a946ef86760d141a38f7d03220e3435e820103f21bbc4c1897b127a223422c84ab0c2a23e43b848fb82ee3d1c0e8897101aa197c2ef898091f305dc47c8f47139e25c247cc50d0d5a1abc37e868b076223e44c080d5076625f42618f1f12fe01b405d8435024123e62ec865e8ee305dc286861509fa12ac22c898906ca3c9c35586ad0b2a1c2c36586fd064e0bfc255875b0b5625f432386011ea91bbe19d8345068e3df40c8838d0d7a08040fc870d0dde2e1453c88ef0ee21ab43508f8319422e4247bc191071a0d1c468c5030cd11dc60d88f271e8e07445d68b6501aa197c2ef8ba08e1b05d40b98a708d7b08040fc86bd130e2eac505877114fa23cc27e81590d2a06c410b81c501762e7235ec20103f20f1c28186690e1a28f450c8937148a272c38784ad0c2e0d940c785a11b061af4349470d8e1a204c323860111422efc5f28aa106ca360c451c35b081d228627e8324902705d4409470d936226544a4889309fa06c44dc8f270d56085c0e280bb134519a62dd86210a47191c79f8648878f0f1c51e815b126d0f1e0ab815d1361064619d8345068e0f1c291866914321bb40c887b9115106460ba8a3d1416056c256870d144a01d40c886950b2a)))) (q (q (ReplayFast.packedGroup 6 0x441568345130a0cec5c38175068e2ebc30a84b90322118c127849b008601145cd8b21059e050c06883910e8e2e4c1fa8431174603bc2aa8a7b1832319460b8361079604122aac1750c2a12e41e883c31dce2fb45f586c487eb367414e82851ba206546d8439198c236f46c98dbb07a215541c886fb04090b3e022804300820214008800f025a0b3c25e83f4859f2c841568b93059e09d412685810e0a14e414187cb0e2a31841e98dba8f97314c1e98d328e2b0acc15f8db48e0b34dc6df82bf1ba50b3e13485e90bce0b3c3828d2d053a34e2382c2bf057236a2167cd2f1b420b3c6e1449b8022003c156813d028a126c2268106893705145cd8453093507a61bc80ed0a4207a4450870489372e4c0ba8615097210bc2268ba30a120ecc1fb88d3027a034420b87150dfa135c3e5849b17611f2e1b187ca91a7010402283f5092a1b42450c49509d21f66020804508e91f2e2e283b307ee3b6420e47878f0e1f261fb8b9a8f0f10bc20b83b308a62e4a070c17d01c11df67548e908edb17142268ba281c303840f543f58a0a11d20f5c17d03d607a40c083f48e0b05f429080ed030207a409e81b9010a00a2071c0e301d200a2370c0431a4d079e1a381e7172a10f45ce41e7868e169c0f38ba508662e720f3c4470bb217c20e3c2050b221cb435d4191868a071c0f38191130a0d1c4c3878708fb198c4c4441583ea1f8a1c5c39d076613d438243258b4e17c20f3c1c70322079c50481c70322079c1c5832514f50e2e19d81c70322079c5c38ba90e020d943c38bb0864b06440e381e71752056427e833b170e05d41a38baf0c2a11641a28f31082a1b8423e838b1762142c304877d11e21db419286950c021bd43e48b9319222e8c32285b9173610d464347c98322071c0f38ba906762e1c0ba8345068e2ebc7988ab117351df61d883790e8e07d40768b9303d20ecc2778ba30bba10b2370c6930db511f60c881e7038e2d9c19d8b8702ea0d1c5d786150dc61e1c5d88363064e0bfc23444159752056427e8175082911a61b781bb06a510561cd877c878f06ec0f441e7838e0d1c19d81e717122eac0ba8a0b173a12cc27a81590db61a542ca846907362ac423e8b950e8e23ca0f3c1c703ce198c3c38bac83cf071c19d81e70c020f1c4ff84150dc229c441988351ef216b2370c15909ea12cc0d88bf70d2a1a8410b85950e7607142348f5107fa2e0220ac66317150f1e3c381c70cc605d430a84f508b212cc2838a0d02b21db434986950d4218242ca873b08d23d441cd83c3172e1d1c47a847d173d03ae1de80eb084d079e0f381590cc6071c3c38a0c864305d435086cb03260cac0368ed483cf13d425981c7067611ac33185950e72079c1c683251ea212240ba842f0ea22e2c41a88330b121b842dd41e7838e0d1c19d87730cc62db45388b8b06fa105433441c78642079c1e3860309ea22840ad8e8b03ce0c841e388a10c06056c27a832503ce0c8419d81c7068a064479883c70fb22284301815b09ea11ac2ca87390cc612243a885890f921f2c50d85bb0dc210bc7a848a183ce0c840e383450cc61e1c49c47d9878e0d140f38321038e0cec3ec8371110f198c49c47d989ea180c0ad832506de1c3a3d9c5410c1d1d1e0478f768e3b1c746b08313061e365a38ecd5f1b8a0c646ca43c783ce0c840e387870cc628fa0f3c1c7068e28f419081c7068e0d141e3871c82fb06dc0be81e68e3b0d1c1a28937067628640ba84f5094e063c34a86a10e3a165439d88a908d21464517839b085e0e743a38a248e3b28bc23ec4f5094e11f2190c1c703220d1c1908a408ddb0dbc0f446b982fa1b42190c1c703220d1449a81c703220d1c19d83211476180c0ad8a17139205d41b781bb064a0d4c27986b90c8d0c860c8833b068a071c1908a3a8d7332143244321942e056c0b98603064a3cc427985a114861f6c3ec8c58838f06441a2833b064206c435c8f310dda071c38e81770f66055c0c7809d0d2a0d942ca8aad17c51ece0bb89b7135e13f40ae8886838f0dc437686b9064206441a38345067619a42798f3103621c740e389af0c0609e41ad896a838f05dc0d88157031e1a5410b8595038e2ab41ad8b508e3b264c5de8f5302e6055c45046ed868a1ae419d86ed0cc61c744cb878786e21eca38ec6b90cc61bb419081b1068a05dc38e835f03a61aac2ca8aad06e226ca38ec3450d721bb433183210e3a064479881b10f6626cc13c835b0f0e0e3a3d9c65f0b9e273c2dd8621068e0cec33484e90eb60d54185801f05051c7630086030f661ed44d983711ef216ea376c32109f20d140c886b91e6206c40b98157031e1a4c34a86a11d32085c2ca873b03a6071c5568e8706b610bc1af81910dda0d1c19d85bb0cbe19a431084e90eb60d54109830b0b6a009c2e985590dc33aa42f946b9864206c41a3834506760f1c35c84f90dc226545df81730966063c34a86a1042e165439d81c508d23a1c1fe8bb88dc30d141a383210d720f1c0d886e10e3a12cc04e88b386be0e3a38ec6e1068a0d1c19081cf1e861ae427c83c71362129c44386e513711b861a283470642073c7a186b909f20f1c0d8838d0dc226c425388871372268c4498ab70e39224e25384f90d563a6410b85950e6e071423483fd0a31221e0d8861706ca3c9c35586ad042e1654365846b17f2) (q (ReplayFast.packedGroup 6 0x5f4424884500b6318c133808b010236e46d28029055e02bc6d7405b8782015402e8c15182600ac4788345130a0cec5c38175068e2ebc30a84b9049e01c402d832b1b4a1b9c13282690d0236646e4856f0a9e071a02dc02b00ba0154116806d141223c45cd80bb199a029c0638db90086047415d82751b8e179c6e5400d8782305460988f1055a05d4423884308c629ec0698f471a621ab408186a10d961bf4206818f03260cac193805b028e01c411983b50cee1a3c006815f013e02dc07e8ccd001e031a02ec02b068a080c01588f101f20cec1a28347032200ac02a805d175e26145c388f11412019c5c984bd012a0edc22383a6812b004400788f1055a2e8c08080d71a99019e0ba861500ea3e0c34986990dc61a2c1958067191600ec01c80e71af5019e15c8b9b017610fc090405d941223c44c28b8702ea2ebc30a8095085e01742238b9300ea3e0c34986990dc61a2c1958b9b0176049c15c812080bb10bc50488f1055a18544c28ba301ae03d4082810100ca019c02e814f172612f42d383f11736031c1cd84ff017633b438c8d0105761c2438981e0829f14240ba861509720ecc03a8f8317ea1b12082ca0911e2029c08280bb1735041668080f985e62c8207ac8f101ae28244c281751092211473a8d4d1aa2059469581c1195e03d40f68181005202ac6a482b5055e0784195835d0e3503d60dc80c6812b23c44248845012a03d45d180d702aa355207ace7501ea07b439f84ef077a109a07ac49f0302109c1fc8028812b23c41568985170e05d45d786150972212442281dd03b6054c07a80f9020a00a40f1814f02a2063c34986e306560c945c9809500ea322c15d8c9c83c72e1c0ba8baf0c2a12e422d82ff064e1b9c11a81931f0601b45c9865f061212f41db8ea30c5215e41f94153941223c45d18153003e029c0b281551cc6362c0e08d2082a72e8c50488f10202006c02e816502a6055473181c1018e34820f0c7c9043d055621a8b9a82a7362c6bd811d18b9041628a845b0846029628284f080ab00ac156833b170e0d841b18a7b176206ec1a983550cbe16b4250862103da0c2c057801b0bb20402015c33b170e2124422802b014a01541b08a7b03ea038202ac0a500aa00ac1a2898506762e1c0ba8347175e185425c884710922114127810501c236e46098c1514f6054c1958da50dce0994134826704321a046cc8dc918c6075c02c802f0a9e08142b783cd01ba19dc35d415385760ae46e58d3103ae10843578ba30a361e1a082c17503ea04e40998a0914f606c404e8ec101ce1ab4365832b05720fd2052c055068a261419d8347175e06441b780a517621414424884501df19243be8646814b29ec286835f170e05d430a84b9014a137c26b8ec10d5a1414323870b0d421bf430081930c62114c1e68b92814b192c052877504323c9c50440a5976218543b6841c80ab015405280d986de29ea052c05506be03bc06c8347175e0cec5c38615068a261425c80a5028609b413983210d5a3e2450440a586be2e1c0ba86150972211c42180d103ae1ab435786b30d421b2c3bb818f03260cac193802d00da08c415d82af028e051405a83711762107426f84db0c7e029433a827c80ab03bc015833b170e212442280e114f60d8406c8345130a0cec5c38175068e2ebc30a84b900aa063c3498e990dc6075c15c832a80ab0d144c2833b170e0d1c5d784b90c2a03640778191141230546098dc7021205d44248845049e06c40a981551d821ab435086cb0dfa064c1958327076201541e5806d05760abc5c9807b1b9636bc25e83f30cfa16d42ce869d0bea09f2077c0d9055a0d144c2833b170e05d41a38baf0c2a12e40c8838d03ea282453d850d06c206c404e8ec10d5a1a84365819306560abc15c80ef038204140958c091a92355437e80ab032a0f2c7b58b9281df01b461d80ef1cc504160368c071a4203be37e83b107962e4c2d380db897a0fca06cc345130a0d1c5d784b906762e1c06c80db03ea282453d8361036202741c680e79a02070472240db828a036c6de40d980560cec5c38849108a03641af836114f607d435c86d10e2e07aa06cc02b068a261419d8b87068e2ebc30a84b90322093c06c838d1822303c6de80db0286318405380ef172612f407383b10b4e0fca073c0d102ea212442286fd09161ab433d835d03ae063c1938a7b02a20bfc07381e303c2053c01440ef87820f441ea8dbb1d8636fa06dcc0f182205d430a84b900da09cc0478ee71b7e2e4c34983c90c1103660848175108e210c61a8e551b7230dc0fa81350256282453d8c8b1a9a06c406d80d9013a3b040aa81530d5a19ac37e867d079601ea015c345130a0cec5c38175068e2ebc30a84b9108e210c01580ef071a07d45048a7b0a1a0d840d8809d1d82054c35686a10d96064c19582310466041461a8e450dfa0704680812b008a04e46a68e531caa037406c83d11e8104161a2898506762e1c0ba8347175e185407781f514f60d8450481b11d821ab4365832b097202741c682ad05760abc15c8105072204cc1faccaf038235421c8c0ef071a282419d8b8703ea29ec1b08345130a0d1c5d784b9036202740ba86151d821ab4365832b055e0ab415d82b9020a0e4400882ad059d0e4667a81c11c6d0b3e4a68282820b00440958d571dd63522077c0850056) (ReplayFast.packedGroup 6 0xd8442a885316d6191c30086070c1a19241c786310b7a16242a585d7047a17c417781330405038607781910a0a191c02e800d020a13dc06c817700de185425885070322118c30681471d7e030c39b873b1d321b8c350809500ce053c1af8361139e16ec32f8823104a03820a7c02d1cfa075c26c81b1036a06cc02886fd02be0e4c750414783221834303860100ba003408285130a0a03640bb845b085e10cc21e814f0d5a054c73e81d7035e03442788399028e20fc41b85d907c9054e1af8361139e054c32f414f80de036430a805d001a12c438586310b12053c2f883610bb6054e2ec8b62829f0174006806f01b2185425883210be208342ec88410a5d051e758877d0bdd04160c88505068a1e9c3d48c5881df0644282883b107a03ba07cc5bb0cbe03862e785d281b30cec419883500de017400681910cc62e2c053c50518b10256103820b065101c670e873880df02541c6806f00ba00341a38345130e01c41af8e7d1d321cdc06c842f173a10f40c28b94812b0d1c1a289870676073c4098071012a39f43568e990d961cdc1a3833b17120d144c3805d001a06445058e87085e029c0f38bb30c2e0c9c282864905fe16f41a88353037e0a0a053c347109a21440c885050c8e181c30686490b7a152c2cd85d70be102561a3833b17120d941b08bb3139e2da2038c3470362282a037c05d001a0d1c1a2898709660cec0e788131096213c5c4819108c623cc04e809501c2029c26981b503661464061873b00e201bc3508673031e1a440af40e19d321cdc06ccebf09ee2e72053cf47015a3b040e88b6917660d7c06a80a6813b11045ce4095839e01741a282030362003427c8347130e12cc19d8b890a321cdc74c88b31d8101760c88347068a0cec28084bb00ba0e340fc82011d6610bc04a89871712282c53e881311e606c406c8445013a2e745d2839b01aa11d40e88151013d03664798a7d130e2e5463a84b703261a4c74c87131e8e02b42e18b691766029e06c8ba4813b06c42178445173a2e9405d84ff07ee101406a8edd0e1102560c8805d1d6608040fc850109760d1404a815108ea0e6c04e88b1137e24f425c842f0b56112c5398a7501c229da04ec1910a0212ec04a815108ea0e5402e820103f20e341a2833b013a06c405b89ff1252227c38780a70ee2283205bc21304220d4204ec33b068a064402e82010a0212ec04a815108ea0e6c07c8eb3085e0e3405b86ab0dea027444f844b11d623b427f83f7080a0304465409d8d5a1a8435586f502ee185421785ab020a12d404e86e90896260204ec6af0a361ab4286809c820b10bc500844b171a2e3c05d84ff0e3102de05680b681f33acc217850112f627fc47384b90b56112c5bf8b811706038603a80bb09fe0e8a04ac19100ba08040fc838d068a0cec04a40a78a02316204ec0d507661bf426a8416812b3acc280809d012a029c0708989111a24a40d8897f013e23ea07acf050d5503860bb84b9031e1a4c74c80b709b206c4506889f1316197a05bc177156e074405b80d511ea273c46e40d98bbe197a05bc44b174e273c5b140a78c2a22c44df893d0b56112c0ba84b914e629d453b818f017613fc28480a6812b3acc2858613012a22c44df893d1942112c0ba84b914e629d453b818f017613fc053c3b30d261a54304821709b2071204ac095111a24a40d88f2712fe027e35580bb09fe3c1204ec42f12f629c447384b90e1a16ac225818f16fe2e0c35083b301aa3ba204ac36502ee12e404e81b10ee2227a033c4b9031d0176768819080ab186c033866e8057032c666400d80aa0424015800d16ce0d1442488450322116c282838f0c9216f402e85d7047a0ba4177827f0116080c28a80fb1f01022e0dd82028103073c10140678092059202dc4e906a901560c88845109200345b3802b11e2015453d833b170e016c3498e990a0a28247938c59176101560fa805480b723c40068b67109221140c8805b0ba2175c02ec5051016191a02dc191001a2d9c282805d0922124c323860d00b6166c11e858680bb06441a2898506762e1c0ba8347175e12e40c781510a0a11d40c8800d16ce0d144c2833b170e05d41a38baf0972063c0a8819300da19bc2b2805b0b3608f413a85f108a6203a02dc84510920644303854b0b7a192202ac1e901c100ae006836d16cd00361a2898506762e1c0ba8347175e185425c8191005623c4006805d172612f403385a700b61a4c0c9806d00aa1bac5d1405581ae0d7c0aa8b9b07ee0204373832b0576078438d86b300a9020606b82190cf23d1c10f8a7b0b8a0df45d84067832201745c984bd00560d144c2833b170e05d41a38baf0c2a12e4033875d0d0e1a4c0c7819302a201b45cd80810b1218c430085050cdd020647886eb1746035c5558a0880cf003401588f1068a261419d8b8702ea016a02ec00d005623c41a2898506762e1c0ba8347175e12e403a8ee70d26016e74c80559e8e0362006c02b11e20d144c2833b170e05d41a38baf0c2a12e402a805d182630540068b9300ea3b9c631869304ce09cc3048db91b4a37241d982bb05720f245d18dcb1a6210846e3400d80ba015401588f1068a261419d8b87068e2ebc30a84b9109221140c8800d00b607ac698808b18c604446dc405b80ba06441a2898506762e1c1a38baf097218540158055001a))) (q (q (ReplayFast.packedGroup 6 0x190a3f6ce471ca211946bc47d589222aca2adc3f307da156c3a543d78faa1f5c01443ad875a0f5a3f5c7eb0fda00a241bc385078d19861c28660906b13ec593483389fe323237cc1750df1208e25c8ab8902b12e479545e7841e179a0cec03b033908ce27a823290270a147b8480b9e623af23ffcf7b1edd1f9e0bb8f468f9713e478c41478156051a290c1f50a4111c616b84708f93129c27a8f0e8da305ec368471589761c52105c4c704151f1e2818ee2874b12f41d246d183e21b42336c45b0cd91ea60dd81e48f4f0fdc24d478d8976140430d478781821e4a3bec7bb0cc61ef238cc4530eb90e860e587190742377412e8c7e8eef17a409b81cb074d1dd61468c448123132c1ca83970b4e024215ec4fd05791dc6217837d0edb1db4219843d10bd1db6433843710b901c627b843307ee01c426d475d872a0e5c04684cb07d91d66226873f87320e5c7a7472d802e007404c845301251c660e58c8f1bf2094c710437d872a0e5c40a423186fa00920e9c23103a50af60ae81b105791c5e1ca842087f30db41c740e581ca0fe421347158a0211d2382c0b90176298a16ec0af0b6a0b7233ec7050cfa30bc14c8c1c8cfb0a1c33e4705986630841468c2c8df702ac362c36d03291aee007801901911a7602286918ac21d2a2e8c5d70ba2152a160c0ab0329081e10382c08bbf018404945d38ba6177a347c539050519f61428c248cf3010c11446778afa091a2cec59d045619d63358c01180a0a645ff466b8cd6308414f8c248ce7097c14d822a8cd70a6c1528c3283c712d40f146698aba09c4325c03d044d175613585d48ba7174c5fd825d184d174e12f85d28c7f160412546218cc6286a306c663146117d645488ab0cc6229a2f3c53d048600a22efcc2117e6098461c45db8afa092a2eac57d00c2092a2e9c26317dd173e2c0824680cb019412245c78b8e30a45f982531841171e2e3825104ae2fba2e3cbf104ba306a2e1c061049116ee03082448b5b15f4124459d8b3a16b460d825f185516b612c8251184d16766108c3904aa30a22bcc66313b915be2b78a5906c22b7a2b7c36706c629322b2cac50aab2b243318ac68a5f014c29442df85be041a294c5750471144e0d884f90389136e2538f5089af1cb436144bf815e0b5414142dd85ba0a0a23ec37908f9126e1d98437082d11f60fa8758884703ec0c14421897e1414305861a877717541dd8424880b10d479b43f588d63a1455443e789523b5a1f2c5570abe18f21e5ccff1be20aa472643ab807e156c1f383aa828f010c0664025804a02dc0a385430046197c2ed828300b5009605b81470b760e542a184930b8e009433443c98a0a1d2a1dac015004203321c5c5610aca19120f1c43d0715072e0e5825f04b2098c63441cb8396098412a8c76828f03e432f85bb0c42051c1da81e31ef1072e0e58c6c877b0a9412a8ce8864b37fc1528d0c83c706441c785bb093a124c32f85c706ee157c2b288d103c60d2c0d28324876b156429743a7874e38f470582851c950e9e1d38287053237a21d3cdf9051a38ba1c8c5b51ebd0d761ae8e0b1a2e0a6c725435d86ba341c14c8ce086bb0a9414f8df8864b0fc42ec84570be50c86324850503210c2612a82591be109f60118017019906760ce80928467129c7864231894e14a2093c0bb024d009623a85bb071e067c012420b83fe077a0f4c1590e4d079e06080b911d5078e1c781fb03c306441a541cd801a0d2a02acf1703a100962498505004a14143068e970c35009602a80230049015628285d30c1a015432141cb84b6375a0b6c01f02d906062e3834a80bb02a43ec80cc804b124c0c080250ba6007402e40558926015430d85610049071e25587fe804b009401385d28387180c3a841b98ac60d020c2c04102d9060600a80170ba5053e27f80c1039503be0e184d3039902762bc862880df0fac13983ec80bb0594014839508e900360c8805d001a0d1c1a2809d130e01bc49e87a90f4e03bc0aa80f908f903be1be847c813b01bc02e800d03220d1c04e8a7d0fd21f9c33180a714fd027602e800d03220d1c1a280ef013a009c00b839510a2198c42a837d0b761414249810582ca11d2077c41500ba00341a3884d0cc6214c1be865f0bb220fc3e384f90322141419d814f02ea1e3421d80c300da19242f180ee813b0cec1a3819100ba00340a7817509660d14082841511e6027450584f91d0e030c39c873b18ea1bd4350818f02a22e7405d84bd173a141423a839b081616e4324417d843e057e2688518820b0dbc0c885050c9201740068663020a28345928b9f0182017400684f70b7a16e40c881550a0a0cec1a3814f02ea0e3c32381f50c0e23d42a584410b36030c75f806d00ea1ce45cb86f5097a1bac20483f7174d055628281538b7e18343214105820a16fc0a94105820a054e32f85cf0ba616b2082c1050321053e5c488351066198c5c5837d028f16ec07c8ea9020b183432240ef841e083413a40e1808e11ea06cc047009611d2047c0dd03ad01be070808f00ba003403780958cc62e7a047c05d001a01bc1a2847d00ba003427b819100de12c404a85190cc61104219843d11ea2e9c5cb84bd0b4e023c375409580ba00340c8850501b205dc03786150962073c2838463068a1cdc39d8e990dc61c2c350809500ce064c0a7835f06ca) (ReplayFast.packedGroup 6 0x198c0128a6c8427084c1088358900f201c6c94809852e377a403cdab051e3322390c20f04220baa292cb110e4225740ff85248e432c4434bc1890a4a103c2808721100e14944f181f914b606c40b98201119212dc03a86971615201e4f1815716091c862d58b088a4b2c2c390895d1da23c1c5878b09095a13ec1ce880d1626201c29288c9089601d44048b0c901b1c84406895c8e43140c39048d58eaa12bc27b8bf0902723547b988131c4d23566f88e0d05163782460c4ad03620574236408d80fa02340cd8f22871307bc1c448b584d2176a0ccc1a90332128a2e4c2bb0b911bb60fc86ec9123224448c88a586e20092448c853122e198c48a8ca10416140c32485230b7e14ec0c888d5120623bc42989171182026c45981b90b52162c10a8c7290a723bc42983491121214e19f88fd02ea0be448c861717f224542598909114a1be434986a11d321b8c39d8f271d0e22d421e885306de06ec481835319220bfc46f8363064d2fe645288ef17f20d6c46a4bf9914a23bc13d81ff1122055c0b481f9116a0be448c833f11fa0d941c68d8297eb0de41c74bf3871a00925f8cf110a31194617285f08a1b0ecc25b81730a1a1a4c33d8e990e2639f43aa84d90ca2122a3abc75708e9102e280875708151c7e0ad871e96db0db414148b391662db403c8073120522ce459899897df2e5c5d8843d173d2fb624a833517d70014125806909452f160d886de956b198c5b340978032004404b4317978a2b5218acdb704a2368a188c311156a0c5418d830d1b010c461888beb1c220c5c7004beb861e0c7470143119ada35bc1888d70862b2ad46bf83151b112ad618f831906263982366c0190022024a342c1ab07d2026a06fc0df0d0a1b32102c54f04091ba60fd8ab488a3114476241e5896e1ba20dbc4f708823afa098c131036e07925ebc1ff0e411c7e38f883494e31c4c74c81b114e12f3e011801701912f3627a84f709f228aa02ac1b1096213e402a4bc595ae198c5694bc39e7a2c825bbc00d15a51c96556815d0e4a1a9c07743cb87962dda23fcb11162611fc52d4bbb8b660d525dcc01904912ede02b82b904710f2e5db83cb05320a6c68c43cb976e342415283ca976f0a9c154829d19fd2dde5db8b7719b20aac1e54b7785422dda5dbcdfb19c60a7c7064bb59b3e35642328d9a974b00cc7914ba38c2e0caa0a5c157029505260a481648a57110478b87e68913185432e441b83ae0754243848909ba137c20d852b08392e86009800f061614ec1254b1582ba0d6c65d4a818a0a182c323480d89722c2c3dc88c90a06077c65084bb16122034587839d161a13ec03a8809874602ec4f1480788aa14922dbc5b7050511fe23f8b0489570564236447f895611fc4ae44ab93c606c4258815708da198c5d0447f88fe296c4f184ab161e1414404880718b22a0223fc47f04622c52255c20b1622198c58a837709562c1a5d0c35f004a2c52255c177174212ac1058b110cc62c54012835f057a2c125d0c60316092a0658a847f8cc6082c58844198e263a64540417d8d5e05f428d847f08312e6e2538ee088cf129c2334b918c463c5242fc4b110bd20d6254883488e7187423943f589fa0fd21dec29907792ac62568ab08b4312b42d0471b89523ca21d1c4310745087e06a871b043d2e3e21d859e971b056c1194b8387662dfe30b80ad09b218225bec1a306a52dde1518cda96db230403a8ae4964f32c408b8d4e88c3118422f830a95bf01e475c4a85803a008c1cb80fd084d167e3898e9901aa075c0ea84871d9511260b981d686ff0dfc542828081cb112407245998b3e166210ec043043916662cc854a958f11747ac4ab38a6e15143074a8988be183a233c4f508cd2a1612082ee9503035478484870831057e3578e990a361cdc0af841694ef10ec27b85190e6e3a643898a7187ee0354785417d8d5e3a6428d873702f926de09c85f28ee7056c3b94847876e26da337c173108d002e005866e829f0d6c0a74a3586c206c47604a178dfa1cea397c39d10d51b0e39786c28cdf1184278447588ea3b3c3374a07808e1a0a502c2a10811273e3038f148a5f095c29749b9941a056c51f49b781e2177436c43d9876610c41ec465d82ee0d8432e46df82ee0d8455b822f0dbd1c6e38d86b303a117de2fb8bf6935305cc73c81d0934315f42d4499d89fe03040e441259d3604924c9c0c112c10e0e1ce83830ea9262e24e865a8eab10c43aa472388a617ca34fc0d507ee1a7c0e443838e460e0a4bbc68d0e490e0e25584fb08cd0e063138383070115862b083a8929b112c7594947874208aa488c4c311ed23fe2ee842891f716dc1fd48f9887e0fdc7724277897609da3ecc4bb0fb2102a47bc4450a3d1b3e18786ce8e47146c39148d380862152468c53d0a8a18a441f48b392ae01dc4484569809615a2394c6fd0e51229e1c583a89143011c69344d1848a091c0348032881712ec13b8ecf0e29101e20384d10815219e0b98f34891f123c278485f895612d45e548558ace089a429c44108662442427c0d305e6048a072c3b701c91ece29987b2909b16241f7484b87ee03540e88ef7082d211e27d8c7a908b29b45a780d511b5210e6fd88131c6120fe1cb845d094505e641f8433143d0586260816102f120fe218843d146920ee68684651971190e0dc83410ace)) (q (ReplayFast.packedGroup 6 0x2cf425c81570b1601e40c581cb1da22d545568e830385062e0ab8b5903161a8439d8ca71d0d0556033833d010201ec11586630c260554590896b167229a40ab858b06ea070c5a881f788b614141fd41c389fa070a0aac50302aa072c768816901be08ac3a9809b12ce316a06fc15701bd072e20781f9073d0556115893b12be07dc477888b013612ec4b280cb05f605a44b480bb02ba30fa033c33d06ee020403d822b00ce24947b4896b0a0632843a98965019619244b1888b013602ec2c582fb087e31342f48c4e80cf0ddc040807b045612e40b9815500ce3d744fa89f113d2184c281858b0c8e18043a9863111361d9411a81e480cf055419e808100f608ac1d286630c260f6c281806702d2103c0b987530136072c0ab8c7d1166316a0e5cb19163e2ac458d4067897208ac768820100ce2c644658079129a118458e40678c2605cc25c81cf067a055c48a806706ce19ec34b8767067a3b44100809b0976116c281850f0456191c32186010c62072c4a68335066e08fa1edc17309722c8459c815718fa162c0338b510cf614143b38f4c874b05cc04084b906ee01ec1158b25167a055c63e858b00f2019c5aa86990cf6141438387670c8e1804318848507b610bc7598ca716b105560b981cf06ee02040b881b102aa2c940ab8c7d00ce2d5434986a10a0a0e9474c873b0c8e19240e886070a42114447b88448a43207c4108b591d0e16f42cc842f168e152c2198edb169d05560d88173010212e41bb866319422c8440b881902ae31f4033846d16a205545a1869506ce141410b85250c8e192455486070b7a235c2cc85d1157505c67ae8ca113e1020619e896d00f6291c5ab8b230456020446c807313e6055c0c586a10e7606dc5a2408181022c4c19e896d00f6291c5ab84b306ee2c8c5ad8f5d02ae105453583670db9020619e896d00f6291c5ab84b306ee2c8c0408f5d02ae296c5fb818f14d605c42904a5b89f212cc350873b0a322d14219843d169a211c59d408186ee01ec523837316ae0cf44b68b2304562364039808114d6108c7ae8b4d09f2055c21d8dce810302041c74a47867a291c5a68763129a103a523c5030ea625b4591822b11b201cc5238a6b02e627cc0d881571e6a39dc0c54a47845625b446c8073164623bc0fc89f3098612ec0ab809b02d2316a4b3c2fb194923360fc852680f70cec1a2807a82a713fc34f407b868e01ea06fc159163d01ee0a980df03c207340128ed103f208041cf807b16b62cbc4b689f311b20d947a181571e4a06c4355821715522d1203dced103f20e7c759842f040201ec4b089e71662233425c891502ae2fdc32a869308322534594407b9da207e41cf820102ee01ec4b7892511160d9479286af194225344b2851b12c623e44b3407b89723b440fc839f02ee0804650894d148e0d9448a889b13d227b403d89ea948f2cf44fa88db169e01d423049d5836227c20a9c0df001a0d1c1a2833b0322009422d850507f6054c5ab8b59165a29a41b289d482a7009428289e31ed212cc32380b702a6192430385bd073e3d7448a86f906c20d94350847f10421cec2e8854b1d0e166c21785f093c72cbc3318b3087f714540dd86470c922eec1aa84f106a602cc74f828307f603ec77740df868e00341a2819101be0dc44f18b5712da12cc4b6835f06de24544f949e386be0dbc4ea8663096225bc48a89f493ab25ac4f884b91229205e40b8663103d24560ab839f0dbb06c4236467f82b6055c4f7450d8a1a10dc36e450d967210cc59942c989ee1462104c15102b611dc5aa40df83220e34768407b8a1a0792028c05107a601ec33f85928147028c164841101be082226bc5710b22135c74e43338666173a2aec55d1d5d017e02f819b01251ac648a86b0847315c411c449d893a18f230fc3fd0232240230cc63d0c3e186418549d18c5e2462447c88f017a0304442488f911e02e4497491993a202e405e8a2e922f032c48c891693a3243406088a8935326a46638285198526a614d82891b21246648c829f051236b248ccccb050e331a48bc0cb1b5633241498db6922b245415182971b5524566d982891b811ac66648cd10516331a11fc23f1749111626184450d623c6a070c04b01c124260248f1c8fb3080474746a382e62ac21fac159095a0fd20c6c0bb0a0212ec41986a30d4206340a8840b0fb23122481c0bb14e21a1c20248f78a0212ec47b48fd8c0e39c41a941c589fa05640e248ef83f2077a3d4c17b03de1ea246fc2f518bd0ebe1a88355037a068a098c17b03de0ebc098874c9193139425148378a06147a34fc1b1017610d434f40ed81da20da3b4c7690d4522be26483f28e0b27844e8836706c626ec29389d4859b0b3432a8ac8847308e426b858e88c306c406a89a8880310f426d43a388c213c21cfc93b137a0e7c1ac8a68873f24ec4de8ed114ba2fcc464820102ae29b452f88af067e29ac759842f097232844a68a6114ca298c382807507ee13fc1d1818b073e1a4c34a86990e261bd4383868b0eaa10245238401024d23264de893b081e05d42828a5d06b2055c53482011d662a04457842f14d6192403385b90d2a1bd44a68a6514c61c141fb84ff08110d6652e835909660db41b5837114b6297c53681750df2198c3498a6b0dc60d1c37b822a86b306241ac8a6b101b2a04207838e86b3) (ReplayFast.packedGroup 6 0x198c3cc46f783220262374cf75128d130e33187f6889f390471982991bd90fb671d8e2d0532379a037c395002e0e5c00e84c300de113c1f646df897a04161ca8017004e141408246a58e5e21e234cc3f7086213fc4ce80c10d4919ee33d879e87db024c1f64697898e07f40ef467f8e2a3d9c3c6406f872a0e5c261844f00dd19ee03a80731001198619f88588cbb1cdc164464d867e1faa321c33f0f1d18c61a3824a8c5b3c5c7924625872a189227ac4f50fb613f42a044f589f213d41eb43db81aa0f6a312c4210fe91856227837c859310cc16445ed88a60df22e6c395084221f22a0c395084221e21ebc395002e009c011801d08420f5a1ecc07507b105961ca8017004e059438a452d8a2a06ec56341898a5a21d445288770bda14b443a88a510ee06242e687b0831314b443a88a510ee06242a085f7872a005c2a280270a6e191c0b287150c1d17b628185408b9b082c2a0c66310e514b6296833f10ad14b629683490f6114b638b88710a8221cc3e984c50646210447787f305f214b446045418a820be443b45418e2e21042e687b10a2e1dc42a087371d321f4c79386d10fe5173643884a70a2e056c0ba818f0d421cec3b885408b9710bc3ae876c813f06c404f8f248a8321c426d88728a5b21dc1b288568a57138c2728ef08a4b16cc25f45218b9614b42e645138bee03ba269c75b0c9112ae06080b9121d122e09c80ca882f09b442a43d987660e741fb83d91936105a244c5a50bd512163318b68890731bc12b8dd888ff0d4c1418541061511b60fa80ec88c302ec58d41ef82f607bc3304451886a240a215c70908110fee26c86fc843f13fc0d8850b07ee10d44258f35043e120c355864d0dfd079606a8439076605cc77f81e487b702ec65440d981b23d921d6c60106010e962f68ba4873f12a41ce843107660eb21bac15900ea20d44bb8126861f06c405d86171e4e05dc1b286ab0d5a085c365851310660c3c193435986e6170a18dc5f31e7617c217dc1750ded08fe01d8ef8846b13dc295422d803a009c0c3883e8413074439b80df8902146203dce1b1a960b0c713406585c2173a02ac06505f20152032c05500ca01ec1a4827b081e108430584771212191203dcca100c9019e0d884ad0955019602a8349067e0194033807b14be2c5c4b08b3102e612cc06f8bf70d263a641168b0706ce3c944f340df82a2056c23b8b2a80f7019c02a807b0456037c1a4896f1276185c49281b10dbe08b44ae40df80ca019c02a834900f6037c5368b25096608245fb86951502085c2ca8b55081e02045cd89f502d21f2c18d8d5881bf01940338055047e0bec0a8847701be08d217dc3650c2e05d4259850717ee11b434986a10cf6134c26c84df03623a641ff873b0916075c20e8ebf0762034420985c1085e10ac4f6423f86b226f211ac67f13c908b6540840f07f1086600780190199076625986f882e305d455c41558a0a191a032cb5900ca29a4033c05506920dbc406406580aa0cfc5968365069225ac5408b510e0227c202ac05507f20194116807b04562d5c0338b2d0a4a08d4534817709120d84373821902aa0e7c4ea81d882ab01941168b5900f608ac0338b2d16ae149411a8a6909121b9c10c81550b162ce47938170846b01543f14065845a0154033807b045622941ba82fb046a2d6c30b823f11b20e94589822f06c60f6c535836f00ca36921edc65d1efe1f9a1d2c05507f108fe02a83f9046a2294116806706ea01ec1158b13082a0e944f9423580ce08b4452837502aa015403d822b0962198c31683f91ec208fc46d841513ea2f1411a423f9ec613dc295818b14da1b4411f41c388a61ba20aac22d02aa22940e1439f81a2034c06e88d7169617644c586d88397091c2e786250cb5070e7ae89f080cb091c03282450a7a003c0f54155838605540e542fb902e206a0e5c07b045a019c1158b5116a62cac331861516aa08c41c38a67178a11fa0aac1cb038608b41cf88a50da2019c116837500f6015411583f908fe0e9417d8154874b2d6c535861717890e7e3d087a3014e08fa194c4471e35070e0e5822d00ce229411f837503860ca43688a6a86eb278c59643298362070c5ab8b5b16463c9c0ae88931ec5070e30a81c317850bee30a8bc4847f3da44b5422d80f6019c105834a83ef14ec2d441c382ba070a02acbf30396019c02a822d03ee25840ff8b2c845b0154033807b069607fc4f841f780aa072c0fb896f03fe2d620fbc07b071a0154033822b069607fc0d281f1010229a41b281fb11ae032c0fb80bb168507de6258cdd04ba340202ac1cb00ce01ec1158f6913c606941c681fb03e23d7404080550cc623645358f2706ca05dc35686cb174608b40658b45117202ec12b8c4a80ab13e428b8b5b164a236c5368615096206c436f817708fe2d1c22080bb14ee015428c8733169e034439b87390bba0bbc3718217045a0ca418781c88397019c03d81890695062e2208f2c82ab299c7688234810306e4360864480cf0cf41bb808100ce05540c5823506ea072c0fb840e846b29b43318a6883970ddc0e5852714d9072e19e818b0cc6149c534418b8a06072c77d415580ce0cf41bb808100f608ac0aa8f5d13ea27c44f2892513d2184c0e5858b1da227bc33f89eb0c0613ec3a8415580ce0cf41bb808100f608ac0aa896f164a))))) (q (q (q (ReplayFast.packedGroup 6 0x87e10f886b114a1c0210fc27d03620e5400b85370182087c38c874708a61b7c7988227060210cc1648cdf0e72085c4ce82991a090c0600b802702ce09f443c87b702b209ee65d8cb9053232d210fc21f086610c4430421f818209f40d88395114a087c282885f04f60c0443c86a50e6a333c0ac81fb0f6d0c0606081e30cc621f213dc71710c1087e06084ff07ee19242dc84090e221bd43538739133a0d6c10f886109620b2210fc4b5059221220f4c1e900dd07ce06a83f709fe087c538869f0d0e1c245028aaa83d3140c315820b0bed057e05c8786820f198c41840ed80de057c0f981070f6e03b400b802702ca059c3ed887902b209ec42c817503760dbc1a982ff04622204309852d09e621ac25c81891692319c34986950c021b8c37a832706c620b423e8795086a07a213dc16510f221ac3ed862b002e151401185370a4e07d4424860f0f2a031c30180bb1981041e08380ec83e71b44076415f82be03b20f7c43b08661e4a0f4c18907ee02ec763840882cb1414296415f80de198c36882310fbe1ef420a852d10de1e6428281e910f903b603780ed098622943fd40ed80de18ac1ca80ed0b062acc38a819f02c903b60f781af0f7e077c3dc87f10976131c3c180ed0fea0fd43ce40ed872a18043c687f50c061fa2037c06f02be03b40f987f10f7e09ec105850303de191c31282010f3a06bc30083f50f0507ce0f980ed00de0be43ef827b0416140c32385cd04021ef430083010f310e2633d8784843f10d4218879083e703b4281806f01da06243ec8bd702ca07cc5fc87b502e61f5c10f886883e701bc07684c50a3e10bc5eb87d9031207cc3cd8781095a03543e7861507b21f320f9c0ed00de07cc3ec8bd70efe056425684fd07121aac793864287131654354846a83e713f4076806f17ae131428f842f031203540f983f714e202ec34f86870e12048c20482a100a907ce2a887ae83df143c1cc845d0a0613c2076c0ed00de07bc17c888083df03b40af806f0a820d243fb87db0f6e019c3fb83650cc1041e281852c820b055c65940ed820e1054083806f0312005c0138023003a17b407687f10fde12bc164873b0d4219341a4879d0fd207643df40ed831201bc08385ed0eda07cc2f681ef095e0e2416487370e761c4c35087a701a2037408280ed06921e92082c10501db0db4177853d003a03b2082c7c5020a20921c4c4af071107be42e84f703dd07ce2f6876d031217040f987f111aa1fba0f9c5ed03e62174257876d0713145c1a484f50f9e1ebc41e85190e761a8408241f38b8217b43b6818909ee23540f7c3490f5a20e475f873b0d4204143e64127895e1d54389865c820f01bc0af801d004603fc083851703120e541cb81ef08ae13242d183f100da07cc06a86250fe210ec3df84db0e821a3409387e505ea0d1c3f041f3887607cc3f8862509ee129c3df8519017609363a0868d024107ce1ca84210876093426d81f30e821f3c346812101722042126c3d708a221a20fec67500a907ce228843b09b61d043468405017a1f0a0f7c43b06fa07bc06a8d350a2e0d2410141ef872a005c01187f10c4a1fbc1ce80c71a461efa0afc15f00dd075626483f0820f041c0afc1bb06de15140138353067e0c2a083c793031210cc1ca81071d321cdc26d842110a5041e17c87990f060cfc3c78f270f0103b619f863081af03742e2836702fa106a037c06f01ae03b40f787f90e66041c0c480d701da21b41c3887f110612bc1d9850905921cdc39d8e99067a216c0bb861707f602b2083c0d70d2e01ba076c0d710da01bc0c4815f10fe143c263871910c610c407687f902f607cc1c488d081db01bc0fe8189105e03b4011801d039e041c22a8d3482bf1f7406b86d10ff206c40c4806f10da035c41786d10ff2172c07683f703f60cf4417853d003a216c1268ab71dee0f6a076c0d101ba1ea43fc40d7831221b41fb806f0a7a00743dd80d710fe10cc3ee8e870e6e3a64389815f01da20bc0ea87f90a4e216c12683db01a20dbc1e343db872a126c43184530e8e369c117880483ab05cc0d88f5681db21b421987dd1d0e1cec35080ed0ff22144082c4b30209057e3dd886d031201bc06b887f08661f74743873b0d4212cc2a185450a7a14dc0fa87f9099e04160ab8bf681af1f7443680d70862041206bc75108aa035c082cca110c5035e3dd8395002e009c43d816702b23632037c0d7003a008c03780ff01df07e43af406f83121e5c06b810502be1eec3ee80ef0ff205cc0d881d10d5e146c3cb806f10da23e4431410581a203543fc80ef83761bb206bc1d50ff206ec07780d103121e5c06b882f070a07b424a887f02be1eec08287dd10da07a443d40ef83aa1fe43cb815f0f7621fc0c4843b0a5a1f744368505103a3a1c05d8aaf10f61ce40ac8071042e0a84077438189aa18220eac79702be1eec43f8189087603540b987dd03623b7c743415f83121b441ed87f90f2e21fc21d80d50fba06c410485c102be21fc10485c10e92220c10f886c82bf1204243817702be216c0ea83810caa220a104c4f9036210ec06a817d083208221edc1890da21fe400e802301fe07fc3ee8797002e008c43680c707b51d461008ed08e671c64431472f802e008c06387950fb6062400e820301fe0f6c3fb47178cc62192383c6630fbd1c06331886e8dff) (q (ReplayFast.packedGroup 6 0x18c20a5c48706ee052a0c4c1891755052e5e68281060a0e0c0d8861f06b609e426683670296198c4d844cd86b62de45b7862312e90e0e1fa83830b6d0fd63318a3c87071dcc2ec430582d2071c28f838306b605743318d6f0676085452b4281850229fc5538a97139a2a8c1ad80c10e490a061408a0d148a28c449c866f147d053e3b785cd029e0fd2140c1b10c3e0d6c13c8624829f1dbc19d8373010e05a410084870b9a07d41bb85bf029e0844182853b0a8a2e441408601035e13342e5861f06b609e4312866315fa26c410a81571add18961ad8be517aa26cc311c0c10971187e30f8bad0ffa262230fc66317561ff44c345cb8b6e17643b985ca8bb3221c49b44cd838e17641ad827907b32a8c1c1c66315410ce609c813b08a618920e3c9cb0cc627320bfc35b02ba2c546b786731af1053e2df8f750cfa04d4095813904fa1a741da82ed05ce178c2ee85d1066e0cd41f7845f02fd021e3b78201038e0cfc243816906760dcc2e681f506ee02dc20783f50b7e0c1429d845f0a8a2e443118307050218041a881af09d606fc04385e3029e187c321835b04f22f8c4d781570dba19546c3414f93922a7c53d8aa5029e2a4a043c0870be204cc229844d07b205fe26683a4810f16e42e085e50bba0b5c19c8495093e05fc1c1808707e50e0e3308a9b153e0e0c5524661890e187c321835b04f22f4c5ee86991795190e5d487fd13090c162df8373016e0cfc291875b00b60c14196827f0c861976099864d8bba01bc2e841338be204cc17746438b7a178c177812f025603c4074806f00521664312c8a700990fd619f864507ea0f2c18389b70ab2183a0e3c76f03ea08041bb833f081e071c4e48a93018218920e3c61f0362190c4c289b5135e0d6c0e346438c862f4c5d48be101820d6c25c464380ce18c40608bd906ce2dc2318c1b102e618b63b481c48c4b0cfc3b781f50402272454f8a7b154a228c392461f9482282449a8a2d0cde28ea1c1ca9307062a32297c9a50a5e26b230dc44d0ec118563be87b68c2738d43098d1d0512390a309c29f050e33ea2fbc5f704b2095c62745f79886098c677425b988e33a412d8d0687eb0dac2694297827619a42f9428b852e0a2c2fb828907e917de1458e3f053e33e2145c2a105460a2c6794541803e15022f6c2b91c31176628f8a7e8b6f16dc50645cd86760202052c45b0149172e27a8a3e8b8b1134213414f82ba2ab4742814e8b6f198c5054591898203622b7c03901990a765b289f702b225c2147c29d051d15465c38b8b0cc62e2206cc5051d2a036223dc50508f50aa60ae81571365036606c861a8523080455a428f851e0a441548808852333641488cf08a83004c066452f933a39fc164451f8cc629f228dc6551a15144e331898682db00440b6450985ea336227dc597044113d651e86631475136e1ce843d0f91135633189ca8973055c25c851289a304740888b26899f05cc25981ce897712ec263c1bb06a9130e3318afc89772b1452a83671605114652a836115b905f62b784511579033e0678f2681bb03740be44b58172237a256c24d09b507460ae872681bf1a1c3458e990e7a037c0e8428f853a37ec718828f1a1112a61418301037e13c224dc4d1128d123e57b89df15d21a6457842778f1a3a0413b40358c0a17fa016c053040e0f540168034890f202c79884a7095a26d2240c0111dd909ae1cb806f04d603f42ec842c88fb0d2449444739eea0152235cc8904b6392a079c38501e511465648365149110ee0d2809a88370aec2ba8236882f15c45db403f807e1a42205c54f04aa15c42c84405857614ba1fec48d091d0fee1e883fd117e169c48043f5850e346214bc3f5052e33c414a8cfe852f0aac14b8e2687eb342471882931c990a7614e829b05460a246f5429d853a338c1428cf8853b0a2c14e8cd681fb007401180fc87e312a43a243db87a2187a035c62300d50b5641d8d02820f26a440340c7818e0b5441783db105a08c408340c785aa20bc1ed882d00de031c2268399072e008c00e80fd085a176408342d587b620b4063842f072a1084415806f088e209c414839d0f920d241fa40c787e2031c1ed882d072a20a416a882f08420df44158827073a37343e481fb07eb1e940ac87c485ab0f6c41682d5020d0fc616a883107b620b4414843d104e0df4331882e818f1e2c16a883107b620b41ca801700461f14331882f08420df441480c71056209c2208f1287b70f6c281806f08961d4c0fc81ee87b71d8c03743d989422fb21cfc4fb073d062e27b818a87af12ec205433385c20cca1e3c2730d0907be1cc81ee86ff00f420b4359816623ea180c0b30b6d0b5639f806e84d71d64037421f85aa39cc29c84be841301bc23941f38e420dfa0bcc51702f107be542806e83d7188c4e740cf819e20ca0f4c57d04d60d642ea41cf89f218b20c4cbad0cc62ea206dc3cb00a90116022869d01b63c720afc15f031237dc12c8e12831309541288e5a82bf389470f825f1bb5048e1088011004602bc0f540ed82b6274a048c9d3045e27fa037c09103d220640378091114a198c410409183d203b40e7806f0312087c180815f114a07bc43587950e5e035421a8a7103e61a1c048812305ea200a0f7c1b1096213e40f785190e6e1bfc1048a77171e1954437421f843e0c0645287070fb5) (ReplayFast.packedGroup 6 0xcc65128a8114410cbe51b8a29143e2a0427b8a330a323a241f8431f8466021401682c702720154166c2cd07950c365c6839f1401023e4e589fd011e28da182c6450ace08442a5859b0d810b9e2b3853b010e07f2166c64505973a941c684d2858f1914108802d0bde17cc05b85b505ba156411d813f0cd20f2c20787c3057b021c2a5423b8ab216d4108827d0a9613ec11d4233871e064c11985ef05ba0b6c1c88140846719141c78453046602ac5b685330a7216d432485eb0a0a07f2119c64500aa0f2c040826f06fe17ac16e813c83270e3c2de86fb16da02bc059814108a6064c0c88505046508ee04381e0838f0e345408347038d04ee33a84a2810b04ec2df85bd010a114c2f285e9089a01bc1ac8149082a22942598211005a06440c9838f0272071e20780e7058d064e5b686fb071a006400880af013204f20a4c211005a141454080870a9608cc1418b6d07f204cc11e834a810b04ec2de85bf005a071c54080870292021402a4149842202bc16e82830be203c41a5806f0b36152a042c08704222a042de85bf005a021413e82c10df60ada042c5050c8e116c09f823b069607341bf80850326052447e423b96da0db400884a91a4e19d20e3c415027616f4108802d04760af40e382c7871e064420785bd0b7e05a40f081b9032629e438687e914ea31c43648ab10c023adc53942bd8476105409d85bd0b7e0844016827d05821bec0558147019a0fe400780390256064415b853b0496078417786c90c0a178c75b83a1149a294c5278a5102ea10f43b5423b827616f42df8211005a08ec05a827d05821bec0558147019a0fe400780390256064431882b70a76092c0f082ef0d9218142e085e30bba3adc1d08aed15ca049c57a42b78a961934177857d0be108ee09d88a5096600b411d838f0322039c20742799a22340414c8cdc81cf06c40b981690372064c07386db0c5a1a4c0608e99173e3c9c5c040e7966e039a0c9c35b02ae35bc6bc829b1975039e0b98f890dba1ab40ab80e70d421b2c5d68b8515a2064c12b8ba2847704ec2de81c796da02bc1c68140827700b40e3814b0c8a04ec322842f099e0d7c269838f1d4a04e411bc3cb081d071e0a581c684670044058848107fa11d20e3c645038e14cc29c85b50bde17ac22981fd832218dc2d441c7842222940fe8415038d07f63008159046610bc016813a83d702ac5b641c795462a443fa8663154213ec2f985eb0e4611342e08a8b024e2a620a7c5a11415035e0a7892712721e6c4908663126e13ec2f9842f089a035c498414f805a053c4b989970f5624fc0e385f309f6198c4ca41c7885e113406b898e829f053c4d98975128a1ed433189b109f617cc217844d01ae269a0a7c601094e053c4bc894b06c205dc15e8988829f18040a78943127a057411984db0cc610bc4a085531291053e30b84a708b2141c300866302ee3c9c0d88365057a1aac35681d30b2a1bf421784670be60f0c4c385a312f904ee2f9863703c1019e57d8a5513ba019c4ac40b78bde15dc2f940a3827226dc2bb85ee810f14143038646805b021c19f85050b9a1dbc100832306ee0e3419d814f0b7e16f405b864703d6071c1aa8351035e13ac2778331065e0cb4016812b08e500b609d85b908b608dc2a581fd0146178c2bf866d094611bc01683a102be04d47ba850d16962cfc21e8b34805b04241158f75074e04d413c82a9005a0adc11d402d9a7e377c6f98df718da35ac163802c856f0a1c6f18d691bce31ac15b802c855337546eb82871bb109e613c8291852238641428e1a85230a641468e1684f308ec14c828d1aea38b46408e291a8a0b2c016423b85ce123c11d8d511c8a38dc159856484770b9c25d866315920adc03d413b827204ec2f486e881470b9c08480551eea04d411d824100ae0a1c6f1844f18d609e46ea40579a7e377c6fe8df71bae015c2d780a284830a641468e331902385c7148253059908ee1738241050201ec11d4281850a38dc2278e19190609e612b82cc848337646f08c6f1a82382470785af00a6028a0fec237089a1d3c21441c7810e14140f5876f071a02dc0a785bd0b7e16e419d833f08b617340fa8377038e0a0c0fe84bf065a09041a98ca309de08de1cb85c500dd07f605b864d055a116c191810905de04cc097812b01e201bc1ac854b0b3215ac0fe84f1035e0d3c02a8237047609e414d8dd918de383c12b8eab083509e66888ceb1a36312412b8655091e2b5c52c89e10972256a11dce451be2393c70d8c890caa094c0298369050214a211bc23704f20a946fe8df318da375c32a805306d208ec140c6710de109e66808d0b19b2311c6748cfd0caa094c1868ad6846f0a6414f8c4119aa095c755823683fb19d42e3822a838f09fc05581fd0951053e043814b8a0a1922043c76f081e0cfc3b78201010e17340fa837702d2053c0a58281038e16dc154816906ee07d41c6833b052209e41b3851e84f325c45b0827914dd0a461008317060a0bc41488b68860b35ec0ac85128553198c5d541c78c020c441c6833b065a071c1ad830502ae057418f8975128a0d9c70241c7838e0fd430189df13fa24dc178836702b635ea140c60102d20a04188838d06760cb41548a450c0628fa154c35b05520c166b78d791b0635cc10a82b70aa90a0653f8a0d175a2e7c4c482798182))) (q (q (ReplayFast.packedGroup 6 0x3046b7821512a502fe4a28943127a030458a40ab89f210bc22685e906ba18f425285190e6e3a64055894502fe24f2055c1b11e4e14bc1ad8988809b00cc2de800b00222db43ad800b0a0a16f40088b6d03220a0c00b8193081e19042df85b909ce00fc01a8211005a05a40f081b917420ce43648eb7114e013409782ef11fe178c1ae80ab12fe05fc4cf40ab818209ec05589a702ba2602055c43300e2057c4ab4033832607d400586410b7a16fc28284e709ca138c01a8211005a09f424582c10df602ac0958147019a04d447f875b056e003c00981910bfa061c1a58ba11d6e0824177863b0b820e844a88955024e254a005c64900160b0405580330199002e32481930b7a00b400582830162007c32381a30f11002e3248193006a08441b680330016103c3d18a81015900ce1b68649032607d42de85bf0c8e0844016800f0026005c0c381a306a613b427580ad0c6e18e4302822100661972005c6491a4e0db432488a50326191c01a8517042219d40058615015b16fc016834b03c2021c651864d0b3608f4099400b86da09fc0fa85bf042200b431986370c7218141168ca30c9a186c09983590486002c2f34059932225ec58a8993131900fe01a892f00b216f42da803f0bd6114c2268589125a24c432286490c0214141cf893280b302b40c980ad0b7e16e401680351256229449c8617125e1e6c492821103ea24840bb83650cc624dc5408933094e02fc02c860509f610cc30d8930815b00d4497879b124a00fc229844d125a24c404781270c8a0f2c2e085eb05ce0c12047c48b015602161fc8282807f17bc16e82c70282050c055856e806b141c108802d0966021411981f50e1e0c7c2df85bd114a00fc300808f015a1f3c4e28a310c1a0d9430b8a2f15021b245158eb708b20c34514844d006902b60168085046607d418f803f011e18042de88a50b7e16e438784b309ee030c20780dd029228fc0a785190e721cec37a86a102f228e40568a271372136a0bcc3f7080611940c7414f887a10cc51380ad147105262dc84b306ca185c3318149147a016421e8433144a02b451b41498cc613dc2de85bf0966084405f87d70d923adc198843d15be0d1c4ed40bf8c2e0d942de85bf0b72141c108845900b210bc21e80bf015a1f3436480358c8e139c1dd8ca3006a0bfc07283b10d021b9c19340e5829e109205fc06f0d8e05e202cc45909ee141c28c81d30e6e1ce426e84df036606d474c83ff0c121bd420481d7083a0ec41c98403017e034402c85c10ae6104c1ce86d90fa23d0206ec4f70c02229410887bf139a198c4e586c91d6e270c21e8adf068e26ea061c03f0c020552047c8a50966284450d89c10186198c0478a1915022852061c9e7142218042dc87390e761bd435086470a0a28540618a13089a02b45078561087a0e747328407053e395a061c4f7096610cc1fb840308ca2fda01fc8a5010a12cc016803f1422188450c8a81142a023c39c85951736056c4ff408f88020b2450780ad142500fe18f88a50b7200b4119808503ea1c3c259803f0e06183427b8663011e114c0568a3908660b241fb80c30e721cec03686f50e16100c40a839b109902b622980e5108e0b3a047c663011e10f4513408f8966141c27b86630a32030c51387370e721cec37a870b102a0f4c1e68381080500fe18f88a50b7200b4119808503ea1c3c25985070292162401f808f139628945178a4509ee10f430b85190e6e1ce474c86f5015a136426e8609078a100a047c085046607d4016870f063e05242c4803f114a16e42598a81179a023c217844d065e146418683f70e721bd420184b30a321cec3508a810186063c1e989b90706270a047c2331502103c04281f5005a1c3c18f81490b1200fc45284b30be2023c0c881b906c203740a7849109390d8672e8e6b053238520a7c2dd0bba0c0421340dd82f20c34514408f8be20b742de85bf0422181432682830722006400886f7027d00fe2de88a50b7e0844229808f15020df426486c91d6e08841dc88af007e0faa047c4530be217041e185bf139629143ee8365029e186c3268a37011e27f421980dc829f021c0a78a3c82930c7c452823303ea02140a4836106fe272c3ee89f30b7a16fc10885b70ee628f404384bd0b3203642f8835d0c9a0b021bfc5bd0b7e084454085a306fa132420785f10d9218f416e8347071a18140dc82b707220d721b0c149063e16f445285b9046607d40428211005a0d841bf83c3945e27145188a8114561684501437f863e22940168233010a07d4387837f087a270c513838386621684500437f89ee16f42df84b3065e146439b87391d3216541bf8a81070628845c68a00870712cc27b85190e72165456f83f10322276a1bfc511114a08444e58a25148a1f741f88365147a075c22d8505010e0344254836d056d0d8638784b30a0e1034037830d09ee05e416483f700aa1cdc39c8e990dea10241b0837f09f6272c5128b8314890dfe72d829f1cd10d8672e829f1cd50c362838a2f143a28c4540843706190526452802d046602140fa870f0966141c2178453089a0cbc0a48a2f143a28c4540830d8766185c5e68a2b0a32116450b414989660214119831f085e114c226832f06b201bc2f285e90b7a22942df802d03ea1c3c28382c90e6e0c3419883b302923a644e38b7f147d) (ReplayFast.packedGroup 6 0x2b40548135026e04a41c785f11a7a01941548259057202da054c0ad001600cc0288055074e00dc0848c6b015202fc15c8d3d0256364205fc263018502a6019800b005a014401c8055074e02b401b8c6b04c600d42df80a90552001406e85f1008a01942e783ef004a11b405f8de281bb16e405a802d085e1154229844d0bca04e41c7835f01cd02b6005803300a200b401c8055074e00d42df80370152042414380ad18de098c06e82a901d204e46cb40e9800a17c403285cf008a00942368e0507de02fe57580bf15b1037613182af01873aac10340ad874e042409a813702520e3c2f880ad1a820ccc1548309016f3aac20b40a987823c0405482871c0e0f3c1e98e09026e31ba054cde5079e0f4c1f6813718d500de005803300a2015401a85bf074e02a414c8285006e0f047808e39079e0f4c1f68137190500de016803300a200e402a80a9050a0a6400583a7006a00dc22985f1016e0a440028065071e04d402283ee816f097c2a7810908161d0c17184171a8e04a4641802f018500de019800b005a014401c8055074e02a412f82850532153c01a85bf02123c0471c8037016e17c406e82910186102c641874302520b8c20b8d4681bb2b6403285cf004a11b471b8aeb017f0d9452740b7827236b2054c033001600b4028803900aa0e9c2a780350b7e16e405a8109016e02fc054802f01ba10bc22a8453089a179409c8f01071e0d7c07483d30186039a074ce47051a38aa073cae715c625445708ad907ee13dc0ba84090e121b8c1958ba30c22196c57540dd801600b401980510072015405f80a9005e0e9c05b854f006a16fc08485f1019a030c14880d78b02086412540cd87820f541e98f011cad030e02985710d7902fe016800b074e02dc01a85bf026a04dc094838f0be20ccc1488dab0a9e0a346a5809909ae0f041e78f011c8d02de12a8261052202a409a81370b760e3c17085f0815332241468c8080730154028827d00660ed40168191010e1414005800d0c92328c35a845b0cfa02a4066801300720c2c13a85810be2122c38e40ad9a8237c41598de081570a3414c83191ae9014600584730016007c02885671d5a00f400b8081041a00cc2de80ab028a064413285e5010e03642a584910926161a055c051005a3a94005838d06a1028e72082bf1a8d014674a86451142028a018c03100a1028e040847b0321028605082fc806700cc137808080b3312468d840519d500ce005803308e5015e1f682871bed00ce019855900b216f42f1806300ae06442cd8087076a152a04cce3b050a392202bc00b00aa01642f1802d00ae019c0fa812b026a2fcc1c682ed0cee02641408e1b1c8a3224129817c813337c46ec8c6f0156381202bc03300b2178c02a800b005a0424051809903ea04ac09a8bf3071a0bb433b82a900ae0a1c6f18c6b0157095c0be409980b2178c02a80a300160262051c00b005a0a3414c8dab025604d45f9838d05da19dc12040999b260a1c6c840679b2e36b41428db680c70e5c1cc842500dd016600580588067002c2f480330aba016602a8035902600d402c8287054237aa02ccdfb052a377a01ac8131ee60a9c42140338bd2002c00fc28b00a9002e016800b046619143248505081e00cc00f82cb079500ce119800b0c921414207802d136e0b3200fc00b04661914016848b014608ec2f7400b8b7a22942df800b005a00cc1608283082a0064008801f0162064c100838d06a6068c32385050322103c0b38245044e016401a835d0bd216f40198283002216fc00f802d0162064c1c683530346191c2828191044e103c160800b114a105410081670032091402c8035015e04fc04c837f03c10166562845100cd00d602c83bd006a32d414f8d6a80b30c246758e1b0536376201ac3bd006a336412c8cd4806b070414f89fb148627241b38df2806700cc1a380270b7a16fc10886c9005a064c1c68059006a02b42f180630922127c24b8499000a0bbc07480f1041101661088a810326103c0fa8201068e06e4452800b005a114c09c85e906ba02ac02c899b096e2f2a055c1690156261202cc347150202dc0e38a09144601e402c406383260e340fa8033068e009c2de85bf04221b2401680350c8e138c272875b015a178c31d859709462fac0a6818700c60bba056c00b068e08445408193040207d401385bd0b7e1b2475b80b7037200b431e85f1094a11c416e80ad026a0e8205bcafb14aa27744ac8aef0d462b9a056c193071a0844540840f03ea08040b4834703722294005802d06ba04fc03680ad14f628240738984815b2a04207834700b202ae4d7817f1269016654081c7147628b438f8a22806b18dc302864d0be100ce013821106da02b41fc4027872e0e64037844d01c9002e0058505004e191401a8453006617ac026c55903fa00fe29d85970c1d00ce0058505004e00d42268645005a16d401f85d7006500fe2da806f042208840f040358c8a00b42f785f3016e0b7411d813f02820a5c11b4033914a105401386450016141401a821101ad009e00585050326103c0fa85bd114a19042df803f006a08440168033009a0f24756816900b20e340c881e10eb602ac24986350d92009c30c40ab817e3adc05580c3130626244bf897d06ca10f41ce8e6e81870d6c06189b3133e26641b2843d1cc5030e1ad8b1502ba)) (q (ReplayFast.packedGroup 6 0x141436b803309110336213806e818710fc1ba40bf89d2191a05bc0b919fd02b62f480da815719341cc8f3300dd02a6060890a813f168c2648eb707e617c4302857f0635023e231808e8133074454a408f82ba0a72046cd4b0d36389a03eca4b11762b345678057886a01f201ac39904d5002e0058349006a229451f800b041613d201ac00b0692015c01a800b0da222941ec403580160d2401a802900ae000c44888a50a2e06240468663061e2efa046c441036213fc5f284b10a321ce410b803f00a9020e42780d301bd015e00586d10052082c00188a5153e22445f181b1175200d45de8177019e3c9c1b286170d9e027a01ac33d001700d40778083126600d401489c702e632840058a21112210fc4528a3f13de02f402b89f91e8a3a6c42740578106271c0058891005200d46508a21087e24cc03a81e500ae28ca041c0350052000c44880bb194201540c880cb1166026c6238c4905ea0d6c568407d817613fc1fb8a7108550196343812080af112c41b87c1078e0002020c6af0d16048201ac029006a28ec49984b300ae002c44881b70e761a8419f8191142a05c44ed4035805201040058891017606444ab8983019601541ad8034808300a4452800b112202ec03e8441036e1cec3a086a10d1a010403281910106055c0ec816f15b5020e5c2818b15a10196448818306760344090807315fe0cfc26140418052002c448807d036e1cec35087371d32110425988a504060fe4041806500822a1c26740838016224401480bb114a0cfc0b481890196041203ec00b112200a405d80cb02d22ea40ab8cbb00e30d6c02a406595462f0451a8b7a80bb139c3234057890e00a451d84f5147e0ddc1188387001628544e389f9046a2242028c1711eb60bea024c42d00dd010654186f914f100fe05c835b039100de3a0868d096900a60148003168228ac44880cb01720644576803585ea33fa014cb4114560d6c5cc4027817232ca004c337066a0e92001c00b03f60e3c01a80030bd200240a286fb005200dc1a483450b7e16a40dc80550cfa009c32384e906ad00a600581fb006a000c2f48009028a0d241a280370b7e16a429d833d0a820c2a013c5bf0c8200a401f40098006002c1a48345006e00d42df85a90a76020c0d0819b035614ac23a8522800701540208003006a002c1a281fb037216f41c7835f06920cf401b820b06ba3dd41088027114a02140578141027a10bc0d08131008a18bc004834d062100260048550808b0114024829905363472024c3251ca101167088dff053e339a020c003006a002c1a281fb03720cf41c78037016a1bec02a83a7008214142a08219030a011420a83f9048a0124028862f00ae38446ff82871bdd015e0558e51050a390a028c349068a2ba473d8af115fa277c0d8871a80930854154830904b235ac18e8dfe808b00d410c800b068a07ec0dc838f0df60cf402a83a7069200dc10588a507f2091418b8777008a2fbc0248b9d172a10f45d740498b16198c5c940418006191a004ca7d02ee282c5ca8baf14fa12bc0e74003806a002c1a281fb037216f42df8349067a0e3c01b8641000614ec29e853f0c1e186c00480410ba608ac33e86fb0ce901060b084c108b614fc29e8029028a04f42f2804102c6038c2548f750935010626084750faa3a340d6800f0022161c0bd82de801313040204003806a1904005834503f606e42de85bf069200dc02b80030bca012428880090c1e13040148145008306843ab40298982116c02e40098006002c0fd8037006a16fc2de83450372190402b85e500921774288838f06660cf4004820b0a8e117c2a284a906ae13bc0df81bd01d61d3401481450742010402a80450e3a2b4c565843d159901161f68045051a0262024c33d069201940fd838f0bc2194416d814300aa01f40d0819b035619f41df87571512128a001c0350c82002c1a281fb037216f42df833d071e17c4226806f0006084437d808506b2152c00c80b108be092c2ce84f0800717c4226806f085e002c19e834900ae019401a85bd0b7e0024300834503f606e42dc803704160fe41ab824709da13ac0df8051074208ac7ba80b5076a000c2a5808700922b9c57783e715f5012638e804880af002c0fd86e480932b2c5688acd159e078c56a404580ae382201ac00b06920cf40fd838f0c8a01142f985eb089a012432484e309ca14143d9803500e2014409e82e506e21782038c65900cb17e431440358c8a002c1a486490a0a1ecc02285f3068a234c02a808f006901460d5808c80931914298853b0296183a022c64500160d241a280370ab216a40a5803e807314d40fb40378386002a019c5bf08421b240248eb71e39002e028800b008600b66938f650c89002e01b8065005a00cc0288039001601142f880a901ae0e82022c1391b25002e005803700ca377c016803300a200e402a80350b7e16e41d380b5015231b4022842f08aa114c22685e5027204b4780838f1a7e37d41af854d07a6135c073404580ca00dc0198051007200b402a80a918da002c6ef8df1006a16fc2dc83a7016a17c406680571b260804095827d076a34fc05680450bba1744043869d07de2b845738ae300e22b92022cac515822afc21983ef15860edc02240ad855a0b0c2e782a8815304d46c94065806e00cc005802d00a200e402a83a70212) (ReplayFast.packedGroup 6 0x164c2c783d30ada326203dc265000f229400340678ac6192a024c12b00cd00f631b863b1192191a017c08b09e1001e0c58007007a062c017805502ce066c33a8f750bc6053400385bf009205840c8850500bd0126001818b0b7e179416e8059042201542d880490d9201fc1a481950136175c1108eb6809304440ab80b90091001e044818b005e179437080070ac608342d8800303720d1c0c88ead010e003c008864d0506043403d80170e9e0402044c02f0316178c13a813300aa17942d885bf0006059c7ba835d028e08443c28111117e2a043648891013e229c45e817d1e9100f62b1803c80db016c051403d807a04f202cc39707320332024c059195900be0c580b7005e08440d3865f00460e6402482d90329017e2d984a880b333fc08a8d14805f017c01780d9031606e4017c05f005e17c40c58055016e16cc0018191068a059c22d85050cea12a41b683f900da0bba017c05f029a17c40c580550b7e02dc2d98211000600bc0b386750336016403f808516da065417783490e5a3ad41ef82030d921324075407f86921b3202cc18b02ce000c2f885bf0b6608440d5807f02f602bc029838f032a0d24045820309e202ac07d86410d923adc22b402f8006017c2f8818b00aa02dc2d981670cea066c01780590a0a12a41b683f905de0694036c0530116029202cc05f0be2000c0b3802f00da01540a68111085e002c0ab80b919fe346c0a0856506da0bbc13c80d10caa12b4581402f80aa017c1ae819b0cea0534088818b016e05ec078838f015e0654156802f0a0a0c5c02984f101160d3c0ab819f017209ec66d83131a1d014e20f8358805f002c0ab80b919fe33ac66d8c4900b2014c2a7802f0d7e05c435b8725040901fe06580f080bf000c0c5805f00fe16940dc407f831602dc02f85e9043a19a40a380550102093c0a480a90be9017e09b827300aa062c2f48063026e02dc00186ef0cea066c0d68349031601542d9855700061bbc0cd8675075608440b183e107d21664044807f010e017c25185f9026a002c0ab81110172039c0ce8cca82c7000c2d48ea7012e15ec0b18084835b000c2f480630b660844366809b010a2db40ca83e107d2166410182ef011607741ee83528337308c618829b180504de0cd8137000601540c585e90b4a032c0a381ab829222640d0c0c1117d066e0c58557016e16cc10885e900c6066c2cd818782be152a0a3c187034239240a38c948343046408d8c888337062c09b85e90006044402a816702ae02e40c3ccff028e31220bdc5b30df62db405780f0816f062c0d980b7068e06e2099c1870266386a09ec26d044d04ce0c3813d18f102de0c581b3041a02dc0d580ff846200d40d340b7800602da073ccbb1a26119468e40b781ce02dc0d980d9831606442de802d01b2005c24884930b0e04ca073c0b7049e032c0c581b304e2169c2f48007101e01540bd80e705fa1b5433885f500b202a625589190cc602a2073cc8919fe39241fd8e46816f02dc0c581b3035a032c2b18055044e05ec0078011007a066c088856502ae0ba41bc80b901fe33fc20680e68337061c74981b51c31039e68d8ceb19e631242d780e6800f001c6448cff0232392205bc18b0bd206cc06580550cd205ec05b819b021a068417440b78222055c00380b68343068402a41ad80f60bac2b2810d033719e42b18055044e0bd401e8e1b191233fc0c381190bd239220bdc19b02f60a240d6414999fe052467541b58512386a0d9c003028506b670c82bb1c81019e033805483570dec17441a79d52196a0d0c38d122d050e0658472807700ec0a1419b9c36389c1628e4e82d713ec323414d829a386c1848e4a826f05ac09b8e1a81470884323408d8146023209cc1391be232241308e4a832f0b4472241938b022ee477a418f8c4e072a086c8e311c2198c47240f1821a03c20c5c321031505260a08eab1892101468d407b829201ea0c5c0030102062606580da830f11ac12c8257192d05ae09b816b1be105fe1a086830a66233a0bec17d02fd061645f8ae100ea254a0bfc3d5192505f61e783d1192d05ee68d8ceb058a33ca0bcc245048e00643474175885a075422b4031806232220b8c309047105ae1298c8881e303c467f41678006032a0b1c1a7032e128a0b0c2110c9a057e043819082af277c0a7c57913c104b609689ba800f051c003414d829a094412c8e0a829b376412f8e22829305246a382af1a85052615985ec828f047408b8d1481af16d42c080d6828b00f42ef414382d6024a0a0cd1b057633aa088c8c5118e198c46140079892046c003410d822231240868c568223044408b8cac827b098c12b8e22825f15f431d812e8147028c15a82b31aa504d609e8134827f06941c7413d834a0c5209cc13918de098c705413984be097464b4137890609741288c78826b06946cb4049872e0122099c563041a0af2073c4050d86039a098c899124601d44eb412f8c6a2faa096c899124627640f289d6825302f451841279966333c2328cd282430a6c6cb410588460d62079c4c1001503c6644810b1a9502a605c80a8805313f401440eb83ba128a074c23f07ad039e2ba85c881c710d453840ab872e02aa06fce950cfd02ae29b8545015503761cb8399009100a627f802881af0b5c2f040cf83760e1410980f2806710841ca84770c16)))) (q (q (ReplayFast.packedGroup 6 0x1bc1cc8543072e0a0c00e81ef01fa03d4216401d8a86008c1418017018a0dbc05d854300460a0c00b85371d5a0d1c063834900de005c29e801d012609241588101088e17a407f4101803a14f412480170692024c031837d0bc603fe1d0838881eb179405dc055002e14dc756828e80ff0cf403f408d850e32dc2328cf681070a7c1498d7508ca38aa03fc1010a2e00141b5837700aa01fc28a84150376060c2348355015e0c1c19f833b019602041e585bf032a108c1ac80a5001605a43078157008a16dc10a831d0c06246465a407f867e040428b800506d60ddc02a80bb00060cec10180cb01020fe4041808d054a223c48c8d9902e6198c0a780f500fe28c2046ccc301fe3332041c5171252227c0468083062d04061b5851700e2000c101838e81ff085438240f59156225c1b3889c81e333246658299198503ae18084f081b306c407a8f88819f01c449489ff1e5a274a03bc07712f9033645688990ffa222205dc9cd09aa272205bc7df004e2202055c027113d02a650680711761028e4548071123502864558027123902660928448812b27fc1b289be811f05640b7408382e601fe27b84411e7100de580807113bd009e005807f004e020c1c3808f0362042425380710a2e015406580b9012a198c1fc809f0322080c0468317010200dc0d481a5088229dc17a83cb174e34142f486ea812b01fc02a80b90212032c005802701060e1c04780710a2e0db41fc809f0322080c5d98081067a09e41b28550811f01c404a4083804e01fc00580a1114a02640d884f90a2e015404f808f0106110404640998132198c5b581d116e90286013807f001601c44528095812a198c53f81d1152d02665b981d116d10256038809914f9023e05c8460804f0d2428b807100fe0424005820302d2023c0ae8026811f145c038807f0212080c1fc833f02d2002c01384a700e20564047893d12fe08d44bd403795ae00dc5cb407f8a2e027c001807f114a022203fc003001601fc04a8517013d025617c88f511d60d240d880710a2e2234101815902e60fe44498f2506ce237203fc00300e2145c04f88b080e31b44038403789f2110c01b86d280e308c428b800500e2025403f800300aa028454081cc8143032c00581690322056404080a1017209ea050c8eb018209ea04ac517012a027e0388004812b01fc0018517001a060c19f80d1062e0224039808d036e02ec220824c811b02545ce408991ea198c479407f84620dbc001851700fe001402a835b017226244bf80cb001a11044a7808105ea0f2c13c8d050bca146a03fc517000a000c038888c80f70d6c002406d88fe0d52035c269025d01a616b819280cf152405540618bee096a02ecd7d1cb2119472f4059847a09d2024c173096e06c427f850b07ee0ecc39484e10ca61acc7c4403d9d66002a013c0cb004e0152019c15108ee26e2018c3590149006620c86550b3d003e08a811b1879001e08c8caa800b000c065818b000e0014007821f037211ca007c007000a062c03d800f0a4a050a007c00500f6062c0038525009211ca002c007001e001400180190b8614c432585bb00c2032c2398303067a024a00cc00704ce003e00c818b001e0014001800700620b0433c86bb0b5a092412281390b020ddc0468564806300640c58055001e0014001800701e200c40518111021a0bc40468d4b1c9e027c0cb4031832606e47ba40198006032c078818b00aa003c0028003000e083c00c80ff021a02340ca830101620994016c191003719d405240198316001c10785810bca01640af8ca2801f000c065801b03160014003800f067e0912007c00f003200b40ca84728037000c06585a5000e006c2f88265068611c4239401b8b4a062c02a8007041e16fc00280030bca00cc2c2826508e6066c33a81950602017c00883c902e9001600180cb000a001c0018031007a01742f880dd00c2006c0c585bf00aa192c239867506ba0b4c1c781a5033a3ad404982f707c6004c1ac808b03e602941a9800b034601144e880e6807b059c018801b000a000c078818b070e00f4088405d80c20b5c31f8473067a0512018c0070006062c2de85bf047a083c0188bcf030d00c611e820f04ca0644239808705ae0374651401b8006032c0c580070006006c018806708e60b4c2de8061067e01fc04283490126022c5d08352807b06e409c403182ce03c4002803d0be210bc00d862b055a000c0c581b91502015409c889111760d741a488c3006222240ad87c8807b006c00180070b020b5c003818b067e092c007801904520324239401b800e099c0c58007041e000c002823d003600ce2f880dd0b7e16f4019805d1ace1244264856102e9006e003823d041e062c2f282d705c201642d8806c800b062c2f180dd0112155c003857d0006083c2de8ca300aa117c01e85a9000a07a433485d507d20f84176806b0dde0cd409d40058316022400380030196178c2ab857d01ba16f41078ca308be00f42d482f700aa001419e837300d606e4176838f065a19d41ac802f0c8217fa002c5570afa16f41078ca3007a16a404385e9000a176c0078019003601a4113855b08e6132c04280cf040500f6107833f0d9205ac00285db09c601a401e408984d2001a02ec22100b900c609c803101420222051c18f0cb5027e1b58178806300c46a540898a9a) (q (ReplayFast.packedGroup 6 0x280c5068a0106ce012201dc029001e00e401380d300f2015408480b9019600ec3b18103195100ee007810900f201540658029017232841bb8039004e01540078109001a10ec1c6803b00ee2b5a01cc079001e04241b9833b071e0cf40658ca10012020421d80db00ee16e401c807d13a501de02a800f05ea311c039807680f3003c0848079004e0cf4044c20307f101e603f837700520cfc19e800f130a2ec45d781731e8a1ab4350882316ed012603a8098805301fc53d800d067a003c525893d00e6015453a80bd05ea042406580c5188d003e001800f116203bc00788b111e201c444f400f914a01e4478820b0092073403c88f10416223447588f50092239c1b280551502227c00580290182003a03cc089150202aa024c8f5009201fc4784049913e3284474820b111a23ac02a80c101960dac19d88bb013601e46258367004e015406588eb01822fa465088e9041622343278655009231442ee88ec80db02bc0ca4027804e000c46e402780aa009c027c1090195009e4fb802716ce0274036809114de0dac02d804f01be02d45b2404f96c201b4537804f16c60274048836b00b606c40138b67017a04243ff810703fe24444b88b5f02e6030c25b807516ca03a40c68775188102d61058647075a25c204ec06d004e2d9c53789f7000e2d840278b62812301b45378b5d02ee009c5b38091075e160a048c02716ce27dc05c806d14de06c4084835f1e4a1aac10b820b12e207145b280df028501b60dd89f700e20dbc5b388cd03f21ae4036812306a9009e0488a81004e27da048c015090a2dac4fb8091004d026621f809881272a3c2188a9c801f056406c40078072112c18080e5092220da000c007000202740078c54800f024c00340a1814203c414f81208073177401c40a181e236dc1528d928073112c3e3844b1d6611142f885030a46064401c400f89a2003a04ec115021e311a049c1130125001e593811d000d025e2f8863b0411024e2688b2702163412046c1bb070a0d4a035c60b08420e2c13b404f81c6015c0a980d50d0e0a84555403b85e60d9c680403380aa11e404640098066002402a806b054a0a7c04088a5009e000c01d8ca1018e02dc636404f8066002402a88a5041600ee0ab80b9017500ce004806b01020d245408055054a0a7c00581691ad607040768922801300cc19f8009006602d403f808100aa01ac14f82a50796178c6fe8f7506d637cc1918c1f114a19ac32a80030076065415683690de61cc4333403b816202cc27880a50a06025a004c055010202d47ba83cb06ba01ac152829f183e19ac001803b0012017a01dc0b5079619044e880448013020402a80b500663dd41b5833d071e01ac152829f183e19ac0178ca10f8210ec1d08069001214742f8402f805e04141014033810202d402a806f06ba01ac152829f1eea0f2c45280930c5600cc292806902f234fc6fe82ad05a615b46f9838f0caa0d24332877b0ef2013c395821b0a42163420883c11bee3ad4636810b00f2000c44a403381020e841a4800300aa01ac152829f010202d41e58f750b66026c36684c9032a2db45408df3007635ac0e08055016a3dd41e585b3114a008444780330caa37f42df85d7002d024e02a808100de01ac152829f01260e841a581a51b25024e0018055010202d47ba817905a60e3c035829f054a01a46fe8df30caa0f2c2928d3f0126042c63681a50695024e02a88a5095622aa037c05500d60a94040829f016a3dd41e585b3114a00840648093000601bc2f180871bfa364c1c68df30caa025e02a84ab02520282049c05500d60a7c04082a5016a0f2c2f48df700063dd42d980931bea0f6c63680970136069404240938102015405a83cb00d60a9414f8c1f1eea16cc45280210cd6229c78e808715020044049809d010a15ec0cc834a8193015403582a501020a7c05a83cb0aae082c0018ca1013631b42f48eb31bee0ea41ed8df480d702040358df100aa032410a80550006079c44f80bd14050326001806b00aa001410585030b56026c64480b7826203040c2406b80aa0a6c05a8081033619ac002820b0006032405b833f018a31bc09c825700d63762064c055000a000c06480b903410326281820b00aa0a6c0408899022e31bc2d5809a818f000c10580c4816f0154002800304160a6c05b80c59942026a05bc503010231bc09c82570ab237642d589a0811b002c02ec0b700ba0a7c1508d251a52119465f40838c26020c3f680e7051235dc2328e3880bb017415582d48107020c04682d48177000c08840b78fda039c1518d851cce119473640a782fe008a00bc0171acd027e00b86c8812b005c07c4093802e328a048c017014d01be00b859880cf005c2a54043812a2832020ce750306068a010c211041a11ca00ac0550422083400a8021000603247ba403581aa0104433402383721a0c021801e803b02444fb4017806a0074282806f0006008c00b85dd0bca14b40f7401780060074282806f0a22005c1cc845d01ba0ca40b280fd09e20fe4045819f035211d2011c14b003b00741188022803b00d400e80b700ce1f7433187da80cf00d4013809f1091018e1b784c6806b01bc281876303f201bc22580630bba1d4c0f74023870e00d200ec003004601541a4806f0a8600742ee806700c6112c1018085122d007600b8023018a) (ReplayFast.packedGroup 5 0x5c463812d15f2296402b8af2802f0d741d081390b16087c00b89068047346c67282991a150006650850303f2080400380cb03fe143c759803d0be220dc0c882dd01ae1234004843b00c2017c00080cc803f08040658583001e036c65085e91d66013200ec19101010056239801f0ac6003c00a85010b5609da00ac47300aa002c2b48191140e020a007c6c101be0642006c055002a0074007800d03721a0c1a08223002214cc5b686b0801f003c08480cb004e00761c68015802a00a40078109003a0e3c0ff800d0696032c26280db1d2a1b045038032803b0e3c00e801500520e3c0ff800d030100762dc801500520154007810903fe07e4065801d000e00340dc8ca1001210ec13c804300aa003c08480b900ee01f200ec00d0075005600a81b3002a00340114015803a003400a80251d2a1b041118a070071009600e802b01b5007600a8349001a012400e8025062d012600681b90b660e340f58026803b00340dc8015003a01a42f1813f0741009e0508054803b003c02a800d0372005401481090e9200740bc865707f200140d280270196005e00b835c804f042445a85e90d76000200ec00f00aa0bd400681b9002a00a400e81a5074201bc0b38cd919d2094c623401d801a06e41fc82c1004e00541a4800d005200142a8822f003a331201cc05500ba03cc019401785ea005c66c8261188d005e1528d3f021631b200ac017002a003c0848088802f005400781090406005c015c04f001d005e02a800f004e0bcc00b81950022349c050401d8052015400780b9054a00746c7401780aa36dc66482ab1b81005600a8029001e005c03889ff17ea009c11880a90cc6282c54083470016274c253805108f9005e00a8bf5004e003c02a8a09017200a45c38015021208c4054836306de00aa00ac00d00aa003c00a802705e6042406581f10052029c01d80db032a06ec1b78011090202bc0f6849509420d2c1f28a810e96002c00483531d3e0b5200ac00f0212032c0f88029002a0de41a5803b007239d404080db0b66005c0d1808c802f036c2df809f021202fc0f68eb7092a026c30e8017015a000201dc02308e500e60078109019603dc07d81db03ba00a40f8834b0a2a195c16e835900721394279803b009218dc31a80ad012d012602a803b000a07c4014800f06ba17c421780cf14122b4c05c82f5077a336201dc225037217aa01cc02906f21454017c3a306a500a602a800f021200a428a807f119a282405c833d0676018c0dd81830a4e261456980d105ea01cc08f86890d42023c005845b0a0a00bc0754029867a00e4013807900520ddc650803b001e034c02a82f31252))) (q (q (ReplayFast.packedGroup 4 0x7fc10085b91942001c1ac8015003624dc45489cb145e28dc51280d5086a006403a80648037015400f88b7121a244c48281b100361a6200fc6010a1e015400f8a9d152a2a3c04983f709fe0f9c204800b0e220294353800d035e00fa00fc1b1003e268c5e38bd100ea10e401a401f8362180402a805713562f240b987fd096e01d4005818d00370d6c006401597be291448f8bdb00ae2a9a008c0110102003c00182030b220642008c8a5001e000c101816700aa0d141a4800d00f617d40ab8009042a1422007c01f0b66021405980b1002216fc756801b002a007c2d98085002216fc756816700161a440b6858300aa003c0024015801a007c2d98085016602c401080110b7e3ab40b380550c82005400d816d001219d413d84f1000a0c645fe401b82ce006c02a4021802216fc7568167005a015200fc003122e015200bc05b1a4e11cc02a80e10096011c041800a801f2ed41528126800300043dc80550196003c0008ed103223b3432280810bd20114317835c801f000400780158f72032c23981df0ec6140c1ac8649071e1b1405883fc8003143c10081ff03f2032c010838d002a001c2c18601001e036c2d9855f012a140c650801f0002179400b819108b6021c074805f00b2019a00bc0550196036c2dc838d001210ec13c80230caa) (ReplayFast.packedGroup 3 0x157c000836f001e07c40fa81f9002a0204756833b0026022c5be40158002001c00781f103ea07e40b380050022003c00081f906de07c40fa855f0a2a022c1a980410bf601b407d80310c1d004602a8a81068e00340058169162a09ec0ad8319124614244424009948a01c45f34007801e00041b785150b6608442df80090676064422d80870a0a019c02f859b0bae08f42f882ef03b6014c0174001801e015400882010002001c48c83470011001e007801102ce001c00a81ff00aa2294540800d02d20cfc0058b1504f60e340ad8279127224841b2892a802b3284035801c800f004400080110a06191c452800f0022)) (q (ReplayFast.packedGroup 2 0x60048007000a00040078167071a3ab419d80170026068c1a840098102001e0b3800108e5001600081670ac611ca000c00f00020dbc00a88a5000e07c40fa81f902ce015400c800b0322020413c8045000a004400486030019002600280a3001200dc17a865519b2008c2f18069077a0d7200cc155002b) (ReplayFast.packedGroup 0 0xc00280010311001600083210101))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25333 : (runProg 6 (evenMask 217) (s25333,get4 s25333 0) p25333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h78 h86 h88 h90 h92 h93 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u126 (R u96 (R u93 Z1549 93) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4280,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z823 96),(R (R Z5118 u78 78) u90 90),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1962,(R Z6056 u88 88),Z1962,Z1962⟩,⟨Z2946,(R Z7435 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z177,Z4708,Z177,Z177⟩,⟨(R u93 Z1083 93),Z5249,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u43 Z2214 43),(R Z6806 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3366⟩,⟨⟨Z349,(R Z4868 u102 102),Z349,Z349⟩,⟨(R Z1275 u29 29),Z5409,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 Z2356 109),(R Z6974 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3652⟩,⟨⟨(R u107 Z556 107),(R Z4984 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1610 93),(R (R Z5590 u90 90) u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2614 113),Z7246,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4368 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z5159 u78 78),Z908,Z908⟩,⟨Z2032,(R Z6304 u88 88),Z2032,Z2032⟩,⟨(R u107 Z3037 107),(R Z7507 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4756 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,Z5300,Z1110,Z1110⟩,⟨(R u107 Z2240 107),Z6869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3452⟩,⟨⟨(R Z375 u16 16),(R Z4904 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1330 u28 28),(R (R Z5438 u86 86) u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2484 u128 128),Z7010,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3710⟩,⟨⟨(R u92 Z605 92),(R Z5031 u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,(R Z5632 u90 90),Z1755,Z1755⟩,⟨Z2670,(R (R Z7308 u16 16) u88 88),Z2670,Z2670⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4444 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5184 u78 78),Z980,Z980⟩,⟨Z2064,Z6716,Z2064,Z2064⟩,⟨(R u126 Z3201 126),(R Z7602 u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z267,Z4793,Z267,Z267⟩,⟨Z1159,(R Z5332 u102 102),Z1159,Z1159⟩,⟨(R u107 Z2272 107),Z6915,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3501⟩,⟨⟨(R Z403 u88 88),Z4928,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u92 Z1447 92),(R (R Z5482 u86 86) u102 102),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2515 113),(R Z7073 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3764⟩,⟨⟨Z688,(R Z5061 u78 78),Z688,Z688⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨Z2787,(R (R Z7339 u16 16) u88 88),Z2787,Z2787⟩,(R (R Z4130 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z5213 u86 86),Z1005,Z1005⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6767 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7703 u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z328,Z4821,Z328,Z328⟩,⟨Z1192,(R Z5382 u102 102),Z1192,Z1192⟩,⟨(R u45 Z2312 45),Z6941,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3570⟩,⟨⟨Z489,(R Z4954 u86 86),Z489,Z489⟩,⟨Z1589,(R (R Z5513 u90 90) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2554 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3860⟩,⟨⟨Z764,(R Z5087 u78 78),Z764,Z764⟩,⟨Z1873,Z5854,Z1873,Z1873⟩,⟨Z2839,(R Z7414 u94 94),Z2839,Z2839⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4316 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5122 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,Z6137,Z1967,Z1967⟩,⟨(R u126 Z2983 126),(R Z7455 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z182,Z4735,Z182,Z182⟩,⟨Z1098,Z5257,Z1098,Z1098⟩,⟨(R u43 Z2224 43),(R (R Z6820 u88 88) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3394⟩,⟨⟨Z353,(R Z4877 u102 102),Z353,Z353⟩,⟨(R u93 Z1299 93),(R Z5422 u86 86),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6978 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3671⟩,⟨⟨Z565,(R Z4990 u90 90),Z565,Z565⟩,⟨(R u93 Z1614 93),(R Z5595 u90 90),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2628,(R Z7263 u94 94),Z2628,Z2628⟩,(R Z3992 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4392 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u90 90),(R (R Z5165 u78 78) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2046,(R Z6356 u88 88),Z2046,Z2046⟩,⟨Z3047,(R Z7570 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z225 65),(R Z4765 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R Z5313 u86 86),Z1114,Z1114⟩,⟨(R u43 Z2244 43),(R Z6885 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3460⟩,⟨⟨Z380,(R (R Z4908 u78 78) u90 90),Z380,Z380⟩,⟨(R Z1384 u28 28),(R Z5447 u86 86),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2491 49),Z7032,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3719⟩,⟨⟨(R u92 Z610 92),Z5037,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1778 u102 102),(R Z5638 u90 90),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2678,(R Z7317 u16 16),Z2678,Z2678⟩,(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4452 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨Z2082,(R Z6722 u94 94),Z2082,Z2082⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z7654 u88 88) u94 94),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4799 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1164,Z5339,Z1164,Z1164⟩,⟨(R u107 Z2276 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3521⟩,⟨⟨(R u65 Z437 65),Z4934,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u92 Z1458 92) 96),(R Z5488 u86 86),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨(R u113 Z2520 113),Z7099,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3800⟩,⟨⟨(R Z695 u16 16),(R Z5068 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1843,Z5799,Z1843,Z1843⟩,⟨(R Z2810 u56 56),(R Z7372 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4628 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1024 92),(R Z5217 u86 86),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2177,Z6779,Z2177,Z2177⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R Z7782 u94 94),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z332,(R Z4829 u90 90),Z332,Z332⟩,⟨(R Z1196 u88 88),Z5387,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2317 109),(R Z6947 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3579⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4960 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1594 u29 29) u32 32),(R Z5518 u90 90),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u113 Z2558 113),Z7189,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩,⟨⟨Z774,(R (R Z5093 u78 78) u86 86),Z774,Z774⟩,⟨Z1883,Z5953,Z1883,Z1883⟩,⟨(R u120 Z2878 120),Z7418,(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4204 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4340 u86 86) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5130 u78 78) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2006,(R (R Z6247 u16 16) u88 88),Z2006,Z2006⟩,⟨Z2999,(R Z7459 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z187,Z4745,Z187,Z187⟩,⟨Z1102,(R Z5286 u102 102),Z1102,Z1102⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3417⟩,⟨⟨Z359,Z4883,Z359,Z359⟩,⟨Z1314,(R Z5426 u86 86),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7001 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3679⟩,⟨⟨(R Z589 u28 28),Z4996,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5619 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2651 u56 56),(R Z7294 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,(R (R Z5171 u78 78) u102 102),Z953,Z953⟩,⟨Z2050,(R (R Z6458 u88 88) u94 94),Z2050,Z2050⟩,⟨(R Z3076 u28 28),(R Z7574 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4771 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1150,(R (R Z5319 u86 86) u102 102),Z1150,Z1150⟩,⟨(R u43 Z2248 43),Z6895,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3465⟩,⟨⟨Z386,(R Z4914 u78 78),Z386,Z386⟩,⟨(R u92 Z1390 92),(R Z5453 u86 86),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u113 Z2506 113),(R Z7060 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737⟩,⟨⟨(R u45 Z622 45),Z5044,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,(R Z5646 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z7326 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4460 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,(R Z5200 u102 102),Z990,Z990⟩,⟨Z2093,Z6728,Z2093,Z2093⟩,⟨(R u64 Z3216 64),(R (R Z7658 u88 88) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z300,(R (R Z4805 u86 86) u102 102),Z300,Z300⟩,⟨Z1168,(R Z5346 u90 90),Z1168,Z1168⟩,⟨(R u45 Z2299 45),(R Z6928 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3545⟩,⟨⟨Z459,Z4943,Z459,Z459⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z5494 u86 86),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u49 Z2529 49),(R Z7137 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3820⟩,⟨⟨(R Z746 u16 16),(R Z5074 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R Z5820 u102 102),Z1850,Z1850⟩,⟨(R u120 Z2817 120),(R Z7384 u16 16),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4161 u78 78)⟩⟩,⟨⟨⟨Z152,Z4652,Z152,Z152⟩,⟨Z1031,(R Z5235 u90 90),Z1031,Z1031⟩,⟨Z2201,Z6787,Z2201,Z2201⟩,Z3322⟩,⟨⟨Z336,(R Z4833 u90 90),Z336,Z336⟩,⟨Z1202,(R Z5394 u102 102),Z1202,Z1202⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6959 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3609⟩,⟨⟨Z512,(R Z4966 u90 90),Z512,Z512⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z5561 u102 102),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u49 Z2579 49),Z7200,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩,⟨⟨(R u96 Z809 96),(R (R Z5097 u78 78) u86 86),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1887,Z5976,Z1887,Z1887⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7425 u88 88) u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,(R Z4224 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4352 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z904,(R Z5135 u78 78),Z904,Z904⟩,⟨Z2020,(R Z6267 u16 16),Z2020,Z2020⟩,⟨(R u107 Z3028 107),(R Z7492 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z191,(R Z4752 u78 78),Z191,Z191⟩,⟨Z1106,Z5292,Z1106,Z1106⟩,⟨(R u107 Z2235 107),(R Z6853 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3436⟩,⟨⟨Z366,Z4893,Z366,Z366⟩,⟨Z1324,(R (R Z5434 u86 86) u90 90),Z1324,Z1324⟩,⟨(R Z2457 u16 16),(R Z7005 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3686⟩,⟨⟨(R u92 Z597 92),Z5023,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5626 u90 90) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2660 120),(R Z7299 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4436 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,(R Z5177 u78 78),Z959,Z959⟩,⟨Z2056,(R Z6476 u88 88),Z2056,Z2056⟩,⟨(R u92 Z3094 92),(R Z7598 u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z261,(R Z4784 u86 86),Z261,Z261⟩,⟨Z1154,(R Z5324 u86 86),Z1154,Z1154⟩,⟨(R u43 Z2252 43),(R Z6905 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3491⟩,⟨⟨Z394,(R Z4920 u78 78),Z394,Z394⟩,⟨Z1412,(R Z5476 u86 86),Z1412,Z1412⟩,⟨(R u113 Z2511 113),(R Z7064 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨(R u109 Z659 109),Z5055,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1818 107),(R Z5684 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,(R (R Z7335 u16 16) u88 88),Z2734,Z2734⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z996,Z5207,Z996,Z996⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6742,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3255,(R Z7669 u88 88),Z3255,Z3255⟩⟩,⟨⟨Z314,(R Z4810 u86 86),Z314,Z314⟩,⟨Z1188,Z5354,Z1188,Z1188⟩,⟨(R u45 Z2308 45),(R Z6934 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3555⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z5502 u86 86),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u113 Z2550 113),(R Z7173 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830⟩,⟨⟨Z750,(R Z5081 u78 78),Z750,Z750⟩,⟨Z1859,(R Z5831 u102 102),Z1859,Z1859⟩,⟨(R u120 Z2821 120),(R Z7402 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z161,Z4676,Z161,Z161⟩,⟨(R Z1064 u29 29),(R Z5241 u90 90),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2205,(R Z6797 u94 94),Z2205,Z2205⟩,Z3337⟩,⟨⟨Z344,(R Z4841 u102 102),Z344,Z344⟩,⟨(R Z1224 u56 56),Z5402,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 Z2333 45),Z6967,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩,⟨⟨(R u107 Z542 107),Z4978,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1606 96),Z5574,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2603 113),(R (R Z7229 u88 88) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3887⟩,⟨⟨(R u96 Z813 96),(R Z5109 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u109 Z1931 109),Z6008,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2921 113),(R Z7429 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4296,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z825 u78 78),(R (R (R Z5119 u78 78) u90 90) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1964,(R Z6066 u94 94),Z1964,Z1964⟩,⟨Z2962,Z7442,Z2962,Z2962⟩⟩,⟨⟨Z178,Z4728,Z178,Z178⟩,⟨(R Z1091 u86 86),Z5252,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u43 Z2216 43),(R Z6809 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3372⟩,⟨⟨Z350,Z4870,Z350,Z350⟩,⟨(R Z1279 u29 29),Z5411,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6975 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3653⟩,⟨⟨(R u107 Z557 107),(R Z4985 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1611 93),(R Z5591 u90 90),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2616 113),(R Z7257 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4370 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z5160 u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2038,(R Z6314 u94 94),Z2038,Z2038⟩,⟨(R u107 Z3041 107),(R Z7534 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4761 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1111,Z5302,Z1111,Z1111⟩,⟨(R u107 Z2241 107),Z6870,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3454⟩,⟨⟨(R Z377 u16 16),(R Z4905 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R (R Z5440 u86 86) u90 90),Z1360,Z1360⟩,⟨(R Z2485 u128 128),Z7016,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3712⟩,⟨⟨(R u92 Z607 92),(R Z5033 u102 102),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1756,(R Z5633 u90 90),Z1756,Z1756⟩,⟨(R u120 Z2671 120),(R (R Z7311 u16 16) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4449 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R Z5186 u78 78),Z981,Z981⟩,⟨Z2067,Z6717,Z2067,Z2067⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7603 u94 94),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z272,Z4794,Z272,Z272⟩,⟨Z1160,Z5333,Z1160,Z1160⟩,⟨(R u107 Z2273 107),(R Z6917 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3506⟩,⟨⟨(R Z404 u88 88),(R Z4929 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 Z1448 92),(R (R Z5483 u86 86) u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u113 Z2516 113),(R Z7086 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R Z692 u16 16),(R Z5064 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1838,Z5699,Z1838,Z1838⟩,⟨Z2801,(R (R Z7340 u16 16) u88 88),Z2801,Z2801⟩,(R (R Z4132 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4612,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R (R Z5214 u86 86) u102 102),Z1008,Z1008⟩,⟨Z2155,(R Z6771 u16 16),Z2155,Z2155⟩,⟨(R u64 Z3270 64),(R Z7770 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z329,Z4823,Z329,Z329⟩,⟨Z1193,Z5383,Z1193,Z1193⟩,⟨(R u109 Z2313 109),Z6942,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3572⟩,⟨⟨Z500,(R Z4957 u86 86),Z500,Z500⟩,⟨Z1590,(R Z5514 u90 90),Z1590,Z1590⟩,⟨(R u113 Z2555 113),(R Z7181 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩,⟨⟨Z767,(R (R Z5088 u78 78) u86 86),Z767,Z767⟩,⟨Z1876,Z5856,Z1876,Z1876⟩,⟨(R u120 Z2867 120),Z7415,(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4337 u86 86) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5124 u78 78) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1969,(R Z6169 u16 16),Z1969,Z1969⟩,⟨(R u126 Z2984 126),(R Z7456 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z183,(R Z4736 u86 86),Z183,Z183⟩,⟨Z1099,Z5279,Z1099,Z1099⟩,⟨(R u43 Z2225 43),(R Z6821 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3395⟩,⟨⟨Z354,(R Z4878 u102 102),Z354,Z354⟩,⟨(R Z1304 u90 90),(R (R Z5423 u86 86) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6979 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3672⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4993,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1618,(R Z5597 u90 90),Z1618,Z1618⟩,⟨Z2648,Z7266,Z2648,Z2648⟩,Z3996⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z5166 u78 78) u102 102),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2047,Z6384,Z2047,Z2047⟩,⟨Z3052,(R Z7571 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z226 65),(R Z4767 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1115,(R (R Z5314 u86 86) u90 90),Z1115,Z1115⟩,⟨(R u43 Z2245 43),(R Z6889 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3462⟩,⟨⟨Z381,(R Z4909 u78 78),Z381,Z381⟩,⟨(R Z1385 u28 28),(R Z5448 u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2492 49),Z7045,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3722⟩,⟨⟨(R u92 Z611 92),Z5039,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1780 u102 102),(R Z5640 u90 90),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2682 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4457 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R Z5195 u90 90),Z986,Z986⟩,⟨(R u120 Z2083 120),Z6723,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3211,(R (R Z7655 u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z4800 u86 86) u90 90),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1165,(R Z5343 u90 90),Z1165,Z1165⟩,⟨(R u107 Z2277 107),(R (R Z6923 u16 16) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3522⟩,⟨⟨(R u65 Z440 65),Z4936,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R Z5489 u86 86),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u113 Z2521 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3811⟩,⟨⟨Z696,(R Z5070 u78 78),Z696,Z696⟩,⟨Z1844,Z5802,Z1844,Z1844⟩,⟨(R Z2811 u56 56),(R Z7374 u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4632 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z5219 u86 86),Z1025,Z1025⟩,⟨Z2178,Z6780,Z2178,Z2178⟩,⟨Z3317,(R Z7785 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z333,(R (R Z4830 u90 90) u102 102),Z333,Z333⟩,⟨(R Z1197 u88 88),Z5389,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6950 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3598⟩,⟨⟨(R Z509 u90 90),(R Z4961 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z5520 u90 90),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨Z2575,(R Z7190 u88 88),Z2575,Z2575⟩,Z3868⟩,⟨⟨Z775,(R (R (R Z5094 u78 78) u86 86) u102 102),Z775,Z775⟩,⟨Z1884,(R Z5965 u16 16),Z1884,Z1884⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7419,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4346 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2015,(R Z6261 u16 16),Z2015,Z2015⟩,⟨(R u43 Z3005 43),Z7474,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z188,Z4748,Z188,Z188⟩,⟨Z1103,(R Z5287 u102 102),Z1103,Z1103⟩,⟨(R u107 Z2229 107),(R Z6849 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3432⟩,⟨⟨Z360,Z4886,Z360,Z360⟩,⟨Z1315,(R Z5428 u86 86),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7002 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3680⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4997,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5620 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2653 u56 56),(R (R Z7295 u16 16) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4422 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R Z5172 u78 78),Z954,Z954⟩,⟨Z2051,(R (R Z6460 u88 88) u94 94),Z2051,Z2051⟩,⟨(R u92 Z3082 92),(R Z7575 u88 88),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u65 Z239 65),Z4772,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z5320 u86 86),Z1151,Z1151⟩,⟨(R u43 Z2249 43),(R Z6901 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3467⟩,⟨⟨Z388,(R Z4915 u78 78),Z388,Z388⟩,⟨(R u92 Z1391 92),(R (R Z5473 u86 86) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2507 113),(R Z7061 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3741⟩,⟨⟨(R u45 Z631 45),Z5046,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1789 43),(R Z5651 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4466 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5202,Z992,Z992⟩,⟨(R u120 Z2094 120),(R Z6732 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u64 Z3218 64),(R Z7660 u88 88),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z308,(R Z4806 u86 86),Z308,Z308⟩,⟨Z1185,(R Z5347 u90 90),Z1185,Z1185⟩,⟨(R u45 Z2301 45),(R Z6930 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3546⟩,⟨⟨Z460,(R Z4944 u102 102),Z460,Z460⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R Z5496 u86 86),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨(R u49 Z2531 49),(R Z7142 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3822⟩,⟨⟨(R Z747 u16 16),(R (R Z5075 u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R Z5823 u102 102),Z1853,Z1853⟩,⟨(R u120 Z2818 120),(R Z7389 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z158,Z4656,Z158,Z158⟩,⟨(R u92 Z1035 92),(R Z5238 u90 90),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2202,Z6788,Z2202,Z2202⟩,Z3323⟩,⟨⟨Z340,(R Z4835 u90 90),Z340,Z340⟩,⟨Z1204,(R Z5396 u102 102),Z1204,Z1204⟩,⟨Z2329,(R Z6962 u94 94),Z2329,Z2329⟩,Z3612⟩,⟨⟨(R u43 Z519 43),Z4967,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 Z1603 96),(R Z5563 u102 102),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2587 49),(R Z7206 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3884⟩,⟨⟨Z810,(R (R Z5099 u78 78) u86 86),Z810,Z810⟩,⟨Z1888,(R Z5984 u88 88),Z1888,Z1888⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7426 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4358 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z5137 u78 78),Z905,Z905⟩,⟨Z2021,Z6296,Z2021,Z2021⟩,⟨(R u107 Z3031 107),(R (R Z7503 u88 88) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z192,(R (R Z4753 u78 78) u86 86),Z192,Z192⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨(R u107 Z2236 107),Z6857,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3437⟩,⟨⟨Z369,Z4895,Z369,Z369⟩,⟨Z1325,(R (R (R Z5435 u86 86) u90 90) u102 102),Z1325,Z1325⟩,⟨Z2474,(R Z7006 u94 94),Z2474,Z2474⟩,Z3688⟩,⟨⟨(R u92 Z599 92),Z5024,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1731,(R (R Z5627 u90 90) u102 102),Z1731,Z1731⟩,⟨(R u120 Z2661 120),(R Z7300 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4438 u90 90) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,(R Z5178 u78 78),Z962,Z962⟩,⟨Z2058,(R Z6569 u94 94),Z2058,Z2058⟩,⟨(R u92 Z3098 92),(R Z7599 u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z262,(R Z4786 u90 90),Z262,Z262⟩,⟨Z1155,(R Z5326 u86 86),Z1155,Z1155⟩,⟨(R u107 Z2269 107),(R Z6908 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3496⟩,⟨⟨Z397,(R Z4922 u86 86),Z397,Z397⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z5478 u86 86),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u113 Z2512 113),(R Z7065 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5057 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1827 107),Z5687,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7336 u16 16) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4504,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,(R Z5208 u86 86),Z999,Z999⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7673 u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z317,(R Z4812 u86 86),Z317,Z317⟩,⟨Z1189,Z5357,Z1189,Z1189⟩,⟨(R u45 Z2309 45),(R Z6937 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3557⟩,⟨⟨Z475,Z4951,Z475,Z475⟩,⟨Z1536,(R Z5507 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2551 113),(R Z7174 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩,⟨⟨Z752,(R Z5082 u78 78),Z752,Z752⟩,⟨Z1862,(R Z5836 u102 102),Z1862,Z1862⟩,⟨(R u120 Z2822 120),Z7405,(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z164,Z4684,Z164,Z164⟩,⟨Z1065,(R Z5242 u90 90),Z1065,Z1065⟩,⟨Z2206,Z6798,Z2206,Z2206⟩,Z3339⟩,⟨⟨Z346,Z4842,Z346,Z346⟩,⟨(R (R Z1225 u32 32) u56 56),Z5403,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u45 Z2334 45),Z6969,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3641⟩,⟨⟨(R u107 Z545 107),(R Z4979 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1607 96),Z5576,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2604 113),(R Z7230 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3889⟩,⟨⟨(R u96 Z820 96),(R Z5110 u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1939 u102 102),Z6012,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2928 113),(R Z7430 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4304,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5120 u78 78) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1965,(R Z6068 u94 94),Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R Z7453 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z179,(R Z4733 u78 78),Z179,Z179⟩,⟨Z1096,Z5253,Z1096,Z1096⟩,⟨(R u43 Z2222 43),Z6810,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3388⟩,⟨⟨Z351,Z4873,Z351,Z351⟩,⟨(R u93 Z1292 93),(R (R Z5418 u86 86) u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6976 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3654⟩,⟨⟨(R u107 Z558 107),(R Z4986 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1612 93),(R Z5592 u90 90),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2617 113),(R Z7261 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4372 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z5162 u78 78),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2043,(R Z6316 u94 94),Z2043,Z2043⟩,⟨(R u107 Z3042 107),Z7552,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z218,(R Z4762 u78 78),Z218,Z218⟩,⟨Z1112,Z5304,Z1112,Z1112⟩,⟨Z2242,Z6871,Z2242,Z2242⟩,Z3455⟩,⟨⟨(R Z378 u16 16),(R (R Z4906 u78 78) u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1371,(R (R Z5442 u86 86) u90 90),Z1371,Z1371⟩,⟨(R Z2486 u128 128),Z7018,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3715⟩,⟨⟨(R u92 Z608 92),(R Z5035 u102 102),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1771,(R Z5635 u90 90),Z1771,Z1771⟩,⟨(R u120 Z2672 120),(R Z7312 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4450 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5191 u78 78),Z983,Z983⟩,⟨Z2080,Z6718,Z2080,Z2080⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R Z7652 u88 88) u94 94),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4796,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1161,Z5335,Z1161,Z1161⟩,⟨(R u107 Z2274 107),(R Z6918 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3517⟩,⟨⟨(R Z405 u88 88),Z4931,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R (R Z5485 u86 86) u102 102),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u113 Z2518 113),(R Z7095 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3795⟩,⟨⟨(R Z693 u16 16),(R (R Z5065 u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1840,(R Z5790 u102 102),Z1840,Z1840⟩,⟨Z2807,(R (R Z7344 u16 16) u94 94),Z2807,Z2807⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1017 92),(R Z5215 u86 86),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2175,(R Z6772 u16 16),Z2175,Z2175⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R Z7776 u94 94),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z330,Z4825,Z330,Z330⟩,⟨Z1194,Z5384,Z1194,Z1194⟩,⟨(R u109 Z2314 109),Z6943,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4958 u86 86) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1591,(R Z5515 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2556 113),(R Z7183 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3863⟩,⟨⟨Z772,(R (R (R Z5089 u78 78) u86 86) u90 90),Z772,Z772⟩,⟨Z1877,Z5861,Z1877,Z1877⟩,⟨(R u120 Z2869 120),Z7416,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4338 u86 86) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5126 u78 78) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1996,(R Z6171 u16 16),Z1996,Z1996⟩,⟨(R u126 Z2989 126),(R Z7457 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z185,(R Z4738 u90 90),Z185,Z185⟩,⟨Z1100,Z5280,Z1100,Z1100⟩,⟨(R u107 Z2226 107),(R Z6823 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3399⟩,⟨⟨Z356,(R Z4880 u102 102),Z356,Z356⟩,⟨Z1312,(R Z5424 u86 86),Z1312,Z1312⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6980 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3674⟩,⟨⟨(R Z587 u16 16),(R Z4994 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R Z5617 u90 90) u102 102),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R Z2649 u56 56),Z7272,(R Z2649 u56 56),(R Z2649 u56 56)⟩,(R Z3998 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4404,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5167 u78 78) u102 102),Z936,Z936⟩,⟨Z2048,(R Z6404 u88 88),Z2048,Z2048⟩,⟨(R u64 Z3057 64),(R Z7572 u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4768,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z5315 u86 86),Z1148,Z1148⟩,⟨(R u43 Z2246 43),(R Z6892 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3463⟩,⟨⟨Z383,(R Z4912 u78 78),Z383,Z383⟩,⟨(R u92 Z1388 92),(R Z5449 u86 86),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2495 49),(R Z7053 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3724⟩,⟨⟨Z613,Z5041,Z613,Z613⟩,⟨Z1781,(R Z5642 u90 90),Z1781,Z1781⟩,⟨(R u49 Z2688 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4088⟩⟩,⟨⟨⟨Z87,(R Z4458 u90 90),Z87,Z87⟩,⟨Z988,Z5196,Z988,Z988⟩,⟨(R u120 Z2085 120),Z6725,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u64 Z3213 64),(R (R Z7656 u88 88) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4801 u86 86),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1166,(R (R Z5344 u90 90) u102 102),Z1166,Z1166⟩,⟨Z2294,(R Z6924 u16 16),Z2294,Z2294⟩,Z3524⟩,⟨⟨(R u65 Z446 65),(R Z4937 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1503 93),(R Z5491 u86 86),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2525 49),(R Z7110 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3817⟩,⟨⟨(R Z697 u16 16),(R Z5072 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1847,Z5804,Z1847,Z1847⟩,⟨(R Z2812 u56 56),(R Z7377 u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4640 u102 102),Z141,Z141⟩,⟨(R u92 Z1029 92),(R Z5221 u86 86),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2179,(R Z6781 u88 88),Z2179,Z2179⟩,⟨Z3318,(R Z7792 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z334,(R Z4831 u90 90),Z334,Z334⟩,⟨(R Z1198 u88 88),(R Z5391 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2324 109),Z6951,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3599⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4963 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1600 93) 96),Z5526,(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3875⟩,⟨⟨Z776,(R (R Z5095 u78 78) u86 86),Z776,Z776⟩,⟨Z1885,(R Z5967 u16 16),Z1885,Z1885⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7420,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4348 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R Z5132 u78 78),Z894,Z894⟩,⟨Z2017,(R Z6263 u16 16),Z2017,Z2017⟩,⟨(R u43 Z3009 43),Z7477,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z189,Z4750,Z189,Z189⟩,⟨Z1104,(R Z5289 u102 102),Z1104,Z1104⟩,⟨(R u107 Z2230 107),(R Z6850 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3433⟩,⟨⟨Z363,Z4889,Z363,Z363⟩,⟨Z1316,(R Z5430 u86 86),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7003 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3683⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4999,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5622 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u56 56),(R Z7296 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4424 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z957,(R Z5173 u78 78),Z957,Z957⟩,⟨Z2053,(R Z6461 u88 88),Z2053,Z2053⟩,⟨(R u92 Z3087 92),(R Z7576 u88 88),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z247,Z4778,Z247,Z247⟩,⟨Z1152,(R Z5321 u86 86),Z1152,Z1152⟩,⟨(R u43 Z2250 43),Z6902,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3488⟩,⟨⟨Z390,(R Z4916 u78 78),Z390,Z390⟩,⟨(R u92 Z1394 92),(R Z5474 u86 86),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2508 113),(R Z7062 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u45 Z633 45),Z5048,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1807,Z5677,Z1807,Z1807⟩,⟨(R u113 Z2720 113),(R Z7329 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4468 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨(R u120 Z2095 120),(R Z6736 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u64 Z3220 64),(R Z7661 u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z309,(R Z4807 u86 86),Z309,Z309⟩,⟨Z1186,(R Z5349 u90 90),Z1186,Z1186⟩,⟨(R u45 Z2306 45),Z6932,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3547⟩,⟨⟨Z470,Z4945,Z470,Z470⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R Z5498 u86 86),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R u49 Z2532 49),Z7146,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩,⟨⟨(R Z748 u16 16),(R Z5076 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R Z5827 u102 102),Z1856,Z1856⟩,⟨(R u120 Z2819 120),Z7398,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z159,Z4664,Z159,Z159⟩,⟨(R Z1038 u88 88),(R (R Z5239 u90 90) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,Z3325⟩,⟨⟨Z341,(R Z4837 u90 90),Z341,Z341⟩,⟨Z1213,Z5397,Z1213,Z1213⟩,⟨(R u45 Z2330 45),Z6963,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨(R u43 Z522 43),Z4973,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1604 96),(R Z5565 u102 102),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2588 49),(R Z7215 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3885⟩,⟨⟨(R u96 Z811 96),(R (R Z5101 u78 78) u86 86),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1889,Z5997,Z1889,Z1889⟩,⟨Z2893,(R Z7427 u88 88),Z2893,Z2893⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4360 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R (R Z5157 u78 78) u102 102),Z906,Z906⟩,⟨Z2022,Z6300,Z2022,Z2022⟩,⟨(R u107 Z3033 107),(R Z7504 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z193,(R Z4754 u78 78),Z193,Z193⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R u107 Z2238 107),Z6860,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3439⟩,⟨⟨Z372,Z4897,Z372,Z372⟩,⟨Z1326,(R (R Z5436 u86 86) u90 90),Z1326,Z1326⟩,⟨Z2479,(R Z7007 u94 94),Z2479,Z2479⟩,Z3707⟩,⟨⟨Z602,Z5028,Z602,Z602⟩,⟨Z1742,(R (R Z5629 u90 90) u102 102),Z1742,Z1742⟩,⟨Z2664,(R Z7301 u16 16),Z2664,Z2664⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4440 u90 90) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5180 u78 78),Z969,Z969⟩,⟨Z2060,Z6713,Z2060,Z2060⟩,⟨(R Z3099 u128 128),(R Z7600 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z263,Z4790,Z263,Z263⟩,⟨Z1157,Z5328,Z1157,Z1157⟩,⟨(R u107 Z2270 107),Z6910,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3498⟩,⟨⟨(R Z400 u88 88),(R Z4924 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R Z5480 u86 86),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u113 Z2513 113),Z7069,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5058 u78 78) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1828 107),Z5693,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7337 u16 16) u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4592 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R (R Z5209 u86 86) u90 90),Z1001,Z1001⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6756,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7676 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z320,(R Z4813 u90 90),Z320,Z320⟩,⟨Z1190,Z5358,Z1190,Z1190⟩,⟨(R u45 Z2310 45),Z6938,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3559⟩,⟨⟨Z478,(R Z4952 u86 86),Z478,Z478⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R Z5509 u90 90),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,⟨(R u113 Z2552 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3858⟩,⟨⟨Z755,(R Z5083 u78 78),Z755,Z755⟩,⟨Z1866,Z5838,Z1866,Z1866⟩,⟨(R u120 Z2823 120),Z7406,(R u120 Z2823 120),(R u120 Z2823 120)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z172,Z4692,Z172,Z172⟩,⟨(R Z1068 u29 29),(R Z5244 u90 90),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u43 Z2211 43),Z6800,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3351⟩,⟨⟨Z347,Z4843,Z347,Z347⟩,⟨(R (R Z1226 u32 32) u56 56),Z5405,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u45 Z2336 45),(R Z6971 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3642⟩,⟨⟨(R u107 Z551 107),(R Z4982 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1608 96),Z5578,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2605 113),(R Z7234 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3892⟩,⟨⟨Z821,(R Z5112 u78 78),Z821,Z821⟩,⟨Z1956,Z6042,Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R Z7431 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4254 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5121 u78 78) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1966,Z6069,Z1966,Z1966⟩,⟨(R u126 Z2978 126),(R Z7454 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z180,Z4734,Z180,Z180⟩,⟨Z1097,Z5255,Z1097,Z1097⟩,⟨(R u43 Z2223 43),Z6812,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3392⟩,⟨⟨Z352,Z4875,Z352,Z352⟩,⟨(R u93 Z1293 93),(R Z5419 u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6977 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3656⟩,⟨⟨Z559,(R Z4988 u90 90),Z559,Z559⟩,⟨(R u93 Z1613 93),(R Z5593 u90 90),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2626,(R Z7262 u94 94),Z2626,Z2626⟩,(R Z3990 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u86 86),(R Z5164 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2044,Z6332,Z2044,Z2044⟩,⟨(R u107 Z3044 107),(R (R Z7569 u88 88) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4763 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1113,Z5311,Z1113,Z1113⟩,⟨(R u43 Z2243 43),Z6872,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3458⟩,⟨⟨(R Z379 u16 16),(R Z4907 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1383 u28 28),(R (R Z5446 u86 86) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2490 49),Z7025,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3716⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨Z1772,(R Z5637 u90 90),Z1772,Z1772⟩,⟨(R u120 Z2673 120),(R Z7314 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4070 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4451 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,(R Z5193 u86 86),Z984,Z984⟩,⟨(R u120 Z2081 120),(R Z6719 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R Z7653 u88 88) u94 94),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4798,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1162,Z5337,Z1162,Z1162⟩,⟨(R u107 Z2275 107),(R Z6919 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3519⟩,⟨⟨(R u1 Z414 1),Z4932,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u92 Z1457 92) 96),(R (R Z5487 u86 86) u102 102),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u113 Z2519 113),(R Z7098 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799⟩,⟨⟨(R Z694 u16 16),(R Z5067 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1841,(R Z5793 u102 102),Z1841,Z1841⟩,⟨(R Z2809 u56 56),(R Z7371 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R (R Z4138 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4624 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),(R Z5216 u86 86),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R Z7778 u94 94),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z331,(R Z4826 u90 90),Z331,Z331⟩,⟨(R Z1195 u88 88),Z5385,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2315 109),Z6944,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3578⟩,⟨⟨(R Z507 u78 78),(R Z4959 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1592,(R Z5516 u90 90),Z1592,Z1592⟩,⟨(R u113 Z2557 113),(R Z7184 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3864⟩,⟨⟨Z773,(R (R Z5090 u78 78) u86 86),Z773,Z773⟩,⟨Z1879,Z5867,Z1879,Z1879⟩,⟨(R u120 Z2872 120),Z7417,(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4339 u86 86) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2003,(R (R Z6245 u16 16) u88 88),Z2003,Z2003⟩,⟨(R Z2996 u90 90),(R Z7458 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z186,(R Z4743 u102 102),Z186,Z186⟩,⟨Z1101,Z5282,Z1101,Z1101⟩,⟨(R u107 Z2227 107),(R Z6824 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3412⟩,⟨⟨Z357,(R Z4882 u102 102),Z357,Z357⟩,⟨Z1313,(R Z5425 u86 86),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6983 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3675⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4995,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R Z5618 u90 90),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128)⟩,⟨(R Z2650 u56 56),(R Z7293 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R (R Z5169 u78 78) u102 102),Z941,Z941⟩,⟨Z2049,(R Z6416 u94 94),Z2049,Z2049⟩,⟨(R u64 Z3063 64),(R Z7573 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4769 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R Z5318 u86 86),Z1149,Z1149⟩,⟨(R u43 Z2247 43),Z6893,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3464⟩,⟨⟨Z384,(R (R Z4913 u78 78) u102 102),Z384,Z384⟩,⟨(R u92 Z1389 92),(R Z5451 u86 86),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2499 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3735⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨(R Z1782 u102 102),(R Z5644 u90 90),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2694 49),(R Z7324 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4459 u90 90),Z88,Z88⟩,⟨Z989,Z5199,Z989,Z989⟩,⟨(R u120 Z2092 120),Z6726,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 Z3215 64),(R (R Z7657 u88 88) u94 94),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4804 u86 86),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1167,(R Z5345 u90 90),Z1167,Z1167⟩,⟨(R u45 Z2297 45),(R Z6925 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3525⟩,⟨⟨Z455,(R Z4939 u90 90),Z455,Z455⟩,⟨(R u93 Z1509 93),(R Z5493 u86 86),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2526 49),(R Z7112 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3818⟩,⟨⟨Z724,(R (R Z5073 u78 78) u86 86),Z724,Z724⟩,⟨Z1849,(R Z5817 u102 102),Z1849,Z1849⟩,⟨(R u120 Z2815 120),(R Z7379 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4648 u102 102),Z146,Z146⟩,⟨(R u92 Z1030 92),(R Z5222 u90 90),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2197,(R Z6784 u94 94),Z2197,Z2197⟩,⟨Z3320,Z7797,Z3320,Z3320⟩⟩,⟨⟨Z335,(R Z4832 u90 90),Z335,Z335⟩,⟨(R Z1199 u88 88),(R Z5392 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2326 109),Z6954,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3601⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4965 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z5560 u102 102),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u49 Z2578 49),(R Z7193 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩,⟨⟨Z808,(R (R Z5096 u78 78) u86 86),Z808,Z808⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7421,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4350 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z5133 u78 78),Z898,Z898⟩,⟨Z2018,(R Z6265 u16 16),Z2018,Z2018⟩,⟨(R u43 Z3018 43),(R Z7489 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z190,(R Z4751 u78 78),Z190,Z190⟩,⟨Z1105,(R Z5291 u102 102),Z1105,Z1105⟩,⟨(R u107 Z2232 107),(R Z6851 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3434⟩,⟨⟨Z365,Z4891,Z365,Z365⟩,⟨Z1317,(R (R Z5431 u86 86) u90 90),Z1317,Z1317⟩,⟨Z2435,(R Z7004 u94 94),Z2435,Z2435⟩,Z3684⟩,⟨⟨Z596,Z5001,Z596,Z596⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5624 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2659 120),(R (R Z7298 u16 16) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4434 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5175 u78 78),Z958,Z958⟩,⟨Z2054,(R Z6463 u88 88),Z2054,Z2054⟩,⟨(R u92 Z3093 92),(R Z7597 u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z249,Z4781,Z249,Z249⟩,⟨Z1153,(R Z5322 u86 86),Z1153,Z1153⟩,⟨(R u43 Z2251 43),Z6904,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3489⟩,⟨⟨Z392,(R Z4918 u78 78),Z392,Z392⟩,⟨(R u92 Z1395 92),(R Z5475 u86 86),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2509 113),(R Z7063 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩,⟨⟨(R u109 Z657 109),Z5050,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1815 107),(R Z5681 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,Z5205,Z995,Z995⟩,⟨(R Z2097 u102 102),(R Z6739 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3237,(R Z7667 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z310,(R Z4808 u86 86),Z310,Z310⟩,⟨Z1187,(R Z5351 u90 90),Z1187,Z1187⟩,⟨(R u45 Z2307 45),Z6933,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3553⟩,⟨⟨Z471,Z4946,Z471,Z471⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R Z5500 u86 86),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R u113 Z2549 113),Z7149,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3825⟩,⟨⟨(R Z749 u16 16),(R Z5079 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,(R Z5829 u102 102),Z1858,Z1858⟩,⟨(R u120 Z2820 120),(R Z7399 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z160,Z4672,Z160,Z160⟩,⟨(R Z1063 u29 29),(R Z5240 u90 90),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2204,(R Z6794 u88 88),Z2204,Z2204⟩,Z3327⟩,⟨⟨Z343,Z4840,Z343,Z343⟩,⟨(R (R Z1223 u32 32) u56 56),Z5400,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u45 Z2331 45),Z6964,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R u43 Z531 43),Z4976,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1605 96),Z5572,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2602 113),(R Z7218 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩,⟨⟨Z812,(R (R Z5102 u78 78) u90 90),Z812,Z812⟩,⟨(R u45 Z1892 45),Z6006,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R Z7428 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4366 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R Z5158 u78 78),Z907,Z907⟩,⟨Z2026,(R Z6302 u88 88),Z2026,Z2026⟩,⟨(R u107 Z3035 107),(R Z7506 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z194,(R (R Z4755 u78 78) u90 90),Z194,Z194⟩,⟨Z1109,Z5298,Z1109,Z1109⟩,⟨(R u107 Z2239 107),Z6863,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3451⟩,⟨⟨(R Z374 u16 16),Z4902,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1327,(R (R Z5437 u86 86) u90 90),Z1327,Z1327⟩,⟨(R Z2482 u128 128),Z7009,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3708⟩,⟨⟨(R u92 Z603 92),(R Z5030 u102 102),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1743,(R (R Z5631 u90 90) u102 102),Z1743,Z1743⟩,⟨(R u120 Z2666 120),(R Z7305 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4442 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5182 u78 78),Z979,Z979⟩,⟨Z2062,Z6714,Z2062,Z2062⟩,⟨(R u45 Z3117 45),(R Z7601 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z266,(R Z4791 u102 102),Z266,Z266⟩,⟨Z1158,Z5331,Z1158,Z1158⟩,⟨(R u107 Z2271 107),Z6913,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3500⟩,⟨⟨(R Z402 u88 88),Z4925,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (R Z5481 u86 86) u102 102),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u113 Z2514 113),(R Z7070 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3763⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5060 u78 78) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,Z5695,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7338 u16 16) u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R Z5210 u86 86),Z1002,Z1002⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7683 u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z323,Z4820,Z323,Z323⟩,⟨Z1191,Z5362,Z1191,Z1191⟩,⟨(R u45 Z2311 45),Z6940,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3560⟩,⟨⟨Z484,(R (R Z4953 u86 86) u90 90),Z484,Z484⟩,⟨Z1572,(R Z5512 u90 90),Z1572,Z1572⟩,⟨(R u113 Z2553 113),(R Z7177 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3859⟩,⟨⟨Z758,(R Z5085 u78 78),Z758,Z758⟩,⟨Z1870,Z5851,Z1870,Z1870⟩,⟨Z2833,(R Z7411 u88 88),Z2833,Z2833⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z176,Z4700,Z176,Z176⟩,⟨(R u93 Z1082 93),(R Z5246 u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3357⟩,⟨⟨Z348,Z4846,Z348,Z348⟩,⟨Z1254,Z5407,Z1254,Z1254⟩,⟨(R u45 Z2338 45),(R (R Z6973 u88 88) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3651⟩,⟨⟨(R u107 Z554 107),(R (R Z4983 u90 90) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1609 93),(R Z5589 u90 90),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2613 113),(R Z7239 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3976⟩,⟨⟨(R u96 Z822 96),(R (R Z5115 u78 78) u90 90),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1959,Z6044,Z1959,Z1959⟩,⟨(R Z2942 u125 125),(R Z7432 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R Z4256 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25333 ok25333)
