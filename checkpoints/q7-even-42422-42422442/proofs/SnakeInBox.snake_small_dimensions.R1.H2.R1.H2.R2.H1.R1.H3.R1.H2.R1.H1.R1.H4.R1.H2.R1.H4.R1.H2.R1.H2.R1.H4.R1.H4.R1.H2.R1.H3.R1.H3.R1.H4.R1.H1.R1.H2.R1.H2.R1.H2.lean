import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 6509764625) (lf 12080021532) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 1153024867290472508) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9445588743135569625130) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350157) (lf 11543642156) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052438445024641036) (lf 9002857859474782650376) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13503584177088541573222)) (node (node (lf 9961593097067841052678) (lf 3539327) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 133603213615283) (lf 950349690455752712) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002017000365523092) (lf 6493920524759159963662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023657)) (node (node (lf 117110136316053) (lf 711647908646338576) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 950362886474530852) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 9445480653445977653284) (lf 1810525) (lf 1810525)) (lf 2105473))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1008918473160097820) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 5239505895649074839560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 9445588746434104508464) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609028) (lf 3539291) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (node (lf 61028197523471) (lf 6124985642184786214924) (lf 61028197523471) (lf 61028197523471)) (lf 1657395039200673840)) (node (node (lf 13892837519) (lf 1597468) (lf 13892837519) (lf 13892837519)) (node (lf 33538661720085) (lf 950340894631034892) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023635) (lf 9445525677347623534606) (lf 2023635) (lf 2023635)) (lf 17114833147)) (node (node (lf 12282224791) (lf 9664593936) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 1004406082137194534) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 9002812838871671652388) (lf 16980353229) (lf 16980353229)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 116558836432926) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 6567779555349635563528) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 9445588753031174275132) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419495) (lf 9298167921729048674362) (lf 16040419495) (lf 16040419495)) (node (lf 13893181585) (lf 6936723446222775697420) (lf 13893181585) (lf 13893181585)) (lf 13724936101521842143284)) (node (node (lf 97316511015049) (lf 13087719478) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148056213) (lf 950340894765252622) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 6936723450620822208532) (lf 14564368585) (lf 14564368585)) (lf 14020088513050675216444)) (node (node (lf 12550627475) (lf 102264782405656) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 1098994318964588586) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 9445777891021384646692) (lf 843877) (lf 843877)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 14227767336) (lf 12550774955) (lf 12550774955)) (node (lf 15638012041) (lf 6936741458422261956616) (lf 15638012041) (lf 15638012041)) (lf 16980467917)) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672361) (lf 13825343566) (lf 62125695672361) (lf 62125695672361)) (node (lf 1990867) (lf 8560090967907697573900) (lf 1990867) (lf 1990867)) (lf 8523800691)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 950363984912433172) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608356753915930) (lf 9002857866071852417044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634616894)) (node (node (lf 105014032031887) (lf 100059182333980) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 1004406082942500914) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892515) (lf 8781695105466144456742) (lf 1892515) (lf 1892515)) (lf 3440925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 12482723868) (lf 417827) (lf 417827)) (node (lf 55530505183301) (lf 1044951124778221630) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876165) (lf 9445777894319919530026) (lf 1876165) (lf 1876165))) (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 8781695088973470040072) (lf 1679563) (lf 1679563)) (lf 17114718439)) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 87420906365063) (lf 87420906365063)) (node (lf 6863008549520194945170) (lf 950352988990685192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729111) (lf 6936714440123032567822) (lf 729111) (lf 729111)) (lf 17248887001)) (node (node (lf 954862087250813074) (lf 79172353720336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439015923739) (lf 1044951123033391140) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 8560054952304818077732) (lf 6510321693) (lf 6510321693)) (lf 70926889525345))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 1008922871206674460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302198343) (lf 7231754255613330292744) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 9445777897618454413360) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 11879669927) (lf 123157516910646) (lf 11879669927) (lf 11879669927)) (node (lf 12322920488879339913230) (lf 8559955859918876213260) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16443662515)) (node (node (lf 1140973581) (lf 10603487262) (lf 1140973581) (lf 1140973581)) (node (lf 11363464594523139899412) (lf 950352989259120652) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2023623) (lf 8781496933888400261134) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 10268893333) (lf 9371873810140984098832) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1044957720237375526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 8560136017098110894116) (lf 1040479) (lf 1040479)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123517960) (lf 8560027915313891016712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960491) (lf 9003056046445689634876) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 3342703) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819161231) (lf 123158724870216) (lf 12819161231) (lf 12819161231)) (node (lf 15101173905) (lf 6936741460621285212172) (lf 15101173905) (lf 15101173905)) (lf 139104664576213)) (node (node (lf 9731940489) (lf 13423370312) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 950357387439915022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843417) (lf 9445498659048394145812) (lf 1843417) (lf 1843417)) (lf 16980598973)) (node (node (lf 33537051025421) (lf 116558433779736) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734476825231388) (lf 950362887279837232) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 876647) (lf 9445498668943998795814) (lf 876647) (lf 876647)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 17046683688) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 6936768480020026228744) (lf 5167996939) (lf 5167996939)) (lf 16980418733)) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155862660481064) (lf 14227996756) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 64327672045589) (lf 8781496932788888633356) (lf 64327672045589) (lf 64327672045589)) (lf 2089207)) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388711) (lf 1098994317488193556) (lf 16577388711) (lf 16577388711)) (node (lf 2056413) (lf 9445588731040941719572) (lf 2056413) (lf 2056413)) (lf 141304358985967)) (node (node (lf 999903581552459918) (lf 116553870016540) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866551) (lf 1071972721737187378) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 9445831935316424818726) (lf 1990851) (lf 1990851)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 13825064988) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1153044113307729988) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 9002812845468741419056) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234469) (lf 113261777895476) (lf 11611234469) (lf 11611234469)) (node (lf 13758931085) (lf 9445831918823750402056) (lf 13758931085) (lf 13758931085)) (lf 70926084202601)) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 1004406080123928584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 8560036925811680657422) (lf 974871) (lf 974871)) (lf 1153056760913527000)) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 1099000915631702052) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369933) (lf 7231916400593078714404) (lf 8389369933) (lf 8389369933)) (lf 17249050849))) (node (node (node (lf 4630585349) (lf 3375413) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 10603528222) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 6493893499862860808200) (lf 13893181639) (lf 13893181639)) (node (lf 62129454243881) (lf 8560136024794692288562) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 12819243175) (lf 109963645616186) (lf 12819243175) (lf 12819243175)) (node (lf 16040714383) (lf 6567779557548658819084) (lf 16040714383) (lf 16040714383)) (lf 2007157)) (node (node (lf 3288473615) (lf 1008913529518686238) (lf 3288473615) (lf 3288473615)) (node (lf 12148170917) (lf 950357387305697292) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 6272631656766815633428) (lf 1777753) (lf 1777753)) (lf 16846250171)) (node (node (lf 972861642219094152) (lf 954846689523630104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 1004399485335765034) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 7231979450987862016036) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929608) (lf 12080021544) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13490512009) (lf 6567788562548890320904) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 9445831948510564352062) (lf 2056427) (lf 2056427))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697633505422) (lf 113263388508236) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 113263389507728) (lf 9445498654650347634700) (lf 113263389507728) (lf 113263389507728)) (lf 16443547861)) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 65425170161715) (lf 1044951121556996110) (lf 65425170161715) (lf 65425170161715)) (node (lf 1777817) (lf 9445525680646158417940) (lf 1777817) (lf 1777817)) (lf 16980549853)) (node (node (lf 33537050976269) (lf 139648178307096) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 1044951123838697520) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 9445525690541763067942) (lf 1892581) (lf 1892581)) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 6863008545114027376684) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 9445525674049088651272) (lf 15772262603) (lf 15772262603)) (lf 138554170441900)) (node (node (lf 918828891648401546) (lf 3506557) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 138553498501216) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 9002866868873060663308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 83418980732527781374738436) (lf 819734300642738192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499317) (lf 1004393987374891044) (lf 1499317) (lf 1499317)) (node (lf 1826971) (lf 6272640672762163413028) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 2080612369) (lf 139646432772124) (lf 2080612369) (lf 2080612369)) (node (lf 12819292319) (lf 1153044112099770418) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 9445525692740786323498) (lf 1876069) (lf 1876069)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 16912449564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 1099009165123027054) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 8560136023695180660784) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 6936615359831718608908) (lf 13758931085) (lf 13758931085)) (lf 1657395039200723048)) (node (node (lf 13892706443) (lf 107214866432028) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 1044957718224109576) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777863) (lf 6936768483318561112078) (lf 1777863) (lf 1777863)) (lf 8523833459)) (node (node (lf 10268893319) (lf 112159850332176) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 1153044111160246308) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 6936777502612443775012) (lf 15101305037) (lf 15101305037)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 102265185058846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 6493920521460625080328) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 9002866889763781591090) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 16040583345) (lf 123157785346106) (lf 16040583345) (lf 16040583345)) (node (lf 13893214409) (lf 8560027917512914272268) (lf 13893214409) (lf 13893214409)) (lf 68727329169461)) (node (node (lf 3288473609) (lf 13087637548) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573477) (lf 1004407179904008204) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 7010501419716539875348) (lf 6510288969) (lf 6510288969)) (lf 14020102025499227619420)) (node (node (lf 3959676955) (lf 10200875032) (lf 3959676955) (lf 3959676955)) (node (lf 33539064438813) (lf 950363986388828202) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838169) (lf 8560172045895129923620) (lf 8657838169) (lf 8657838169)) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 12482723880) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490495625) (lf 8781397851398063046664) (lf 13490495625) (lf 13490495625)) (lf 16040943819)) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731336846) (lf 138552156323916) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728595) (lf 8560081960708442816524) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 1335408) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 950352989795991572) (lf 12819292339) (lf 12819292339)) (node (lf 1007699) (lf 9445534687845413175316) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 2080595983) (lf 774706000279355420) (lf 2080595983) (lf 2080595983)) (node (lf 138551150149804) (lf 1153044111965552688) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876131) (lf 8781496947082539794470) (lf 1876131) (lf 1876131)) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 7010609499510527197192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999)) (node (node (lf 43432789811215) (lf 3408255) (lf 43432789811215) (lf 43432789811215)) (node (lf 63225878470707) (lf 139654889193596) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406084) (lf 9003056020057410568204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249001717)) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 1004399484933111844) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 7010510435711887654948) (lf 2056395) (lf 2056395)) (lf 9445881521099733975230)) (node (node (lf 6509813777) (lf 954857684640038940) (lf 6509813777) (lf 6509813777)) (node (lf 1144019321196298398) (lf 1044951124644003900) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 8560136020396645777450) (lf 7852564549) (lf 7852564549)) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 303139) (lf 837769590141796380) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1153037515701092412) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8560172049193664806954) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 138550008840236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495237412451287052) (lf 9445579717244617195528) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13503521126143666995278)) (node (node (lf 9961593097067773902854) (lf 878285499884830736) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 102816619585683) (lf 1004392885984198664) (lf 102816619585683) (lf 102816619585683)) (node (lf 729171) (lf 6936642382528994508814) (lf 729171) (lf 729171)) (lf 2105589)) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 1004406082002976804) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 6494019616045590200356) (lf 6510321749) (lf 6510321749)) (lf 70927023841393))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 112157702848540) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 6272523563778688778248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8560172052492199690288) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 112162400469046) (lf 11611185293) (lf 11611185293)) (node (lf 12322920488879339946054) (lf 6493920523659648335884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7852679219)) (node (node (lf 7600770206283894702214) (lf 123151745048604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299813) (lf 950349690724188172) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728663) (lf 6936777490517815869454) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 950363986120392742) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471756) (lf 9445534696641506197540) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 123155906297886) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098123534404) (lf 6936714436824497684488) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108541542600) (lf 8560172059089269456956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 12819193999) (lf 112163608428616) (lf 12819193999) (lf 12819193999)) (node (lf 15101190289) (lf 8560036924712169029644) (lf 15101190289) (lf 15101190289)) (lf 16980549875)) (node (node (lf 9731956873) (lf 12483584058) (lf 9731956873) (lf 9731956873)) (node (lf 16443154597) (lf 950349690858405902) (lf 16443154597) (lf 16443154597)) (node (lf 1777877) (lf 6494019607249497178132) (lf 1777877) (lf 1777877)) (lf 14020102025498824769596)) (node (node (lf 12550627467) (lf 109961363914776) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1153037514493132842) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 9445804912619148918820) (lf 876645) (lf 876645)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 15033172008) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 8560054936911655288840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980467885)) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695672337) (lf 138552290541646) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 7010609501709550452748) (lf 1728659) (lf 1728659)) (lf 7986896951)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 1004407180440879124) (lf 12819292311) (lf 12819292311)) (node (lf 1827037) (lf 9445579723841686962196) (lf 1827037) (lf 1827037)) (lf 115457138711704186097745982)) (node (node (lf 105014031999119) (lf 102258474024988) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 950363986925699122) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 9003056034351061729318) (lf 1990891) (lf 1990891)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 954865381221548060) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1098994320306765886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876133) (lf 9445804915917683802154) (lf 1876133) (lf 1876133))) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 8264979113515059462196) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 9003056017858387312648) (lf 13758980293) (lf 13758980293)) (lf 16040911055)) (node (node (lf 9731956871) (lf 878304191582781456) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 950356287525617672) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 8781388847497343172622) (lf 680007) (lf 680007)) (lf 2105577)) (node (node (lf 7822230218758660702340) (lf 1143993478645350416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 67623924949035) (lf 1044957720103157796) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 8781415881189735350308) (lf 6241820749) (lf 6241820749)) (lf 17249067261))) (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1144030862041055260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 8559919828922833928200) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 9445804919216218685488) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 12819243179) (lf 12214730806) (lf 12819243179) (lf 12819243179)) (node (lf 16040714443) (lf 9445399575458545303564) (lf 16040714443) (lf 16040714443)) (lf 16577880243)) (node (node (lf 26939175854093) (lf 10940039198) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950764785684) (lf 1004396184787566604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1630359) (lf 9002857862773317533710) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 10268893321) (lf 1008885488885170192) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150619963546) (lf 1098994318696153126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 8781496945983028166692) (lf 778271) (lf 778271)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3244349) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 9371873817837565493278) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512069) (lf 8781388844198808289288) (lf 13490512069) (lf 13490512069)) (node (lf 8255266859) (lf 9445777904215524180028) (lf 8255266859) (lf 8255266859))) (node (node (lf 42334217674763) (lf 3375473) (lf 42334217674763) (lf 42334217674763)) (node (lf 16040583335) (lf 13422690376) (lf 16040583335) (lf 16040583335)) (node (lf 15101141137) (lf 7010528436916257636364) (lf 15101141137) (lf 15101141137)) (lf 16980549861)) (node (node (lf 11879456909) (lf 13690830883) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 950362884998135822) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 6936768486617095995412) (lf 15101272217) (lf 15101272217)) (lf 17249050869)) (node (node (lf 1946329101) (lf 123155503644696) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 1004406082808283184) (lf 103916399665325) (lf 103916399665325)) (node (lf 942187) (lf 6936768496512700645414) (lf 942187) (lf 942187)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3244363) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 954873077803057192) (lf 15772115115) (lf 15772115115)) (node (lf 7181295691) (lf 8560081958509419560968) (lf 7181295691) (lf 7181295691)) (lf 15369609389)) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 138552693194836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135043605) (lf 9002857861673805905932) (lf 64327135043605) (lf 64327135043605)) (lf 2023655)) (node (node (lf 46732801155093) (lf 684626315713904656) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 1153037513016737812) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 9003056024455457079316) (lf 1810587) (lf 1810587)) (lf 141304358985919)) (node (node (lf 999903581552427150) (lf 123151745089564) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325087) (lf 1098994319501459506) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 6936768498711723900970) (lf 1990819) (lf 1990819)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 14227767324) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1099005866588143720) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 9445534703238575964208) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (node (lf 1810637) (lf 6051171644292049518604) (lf 1810637) (lf 1810637)) (lf 62129856913457)) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 950363984107126792) (lf 1482805) (lf 1482805)) (node (lf 103367511432038938879508502) (lf 6936741461720796839950) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)) (node (node (lf 3691241495) (lf 8264961079325340647440) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 1153011673150939172) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 8560081973902582349860) (lf 6241755165) (lf 6241755165)) (lf 141304291885280))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 94568603549726) (lf 12282290311) (lf 12282290311)) (node (lf 15503794375) (lf 6936615357632695353352) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 8781496953679609561138) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 11879637135) (lf 112162668904506) (lf 11879637135) (lf 11879637135)) (node (lf 131405532717199) (lf 6936714439023520940044) (lf 131405532717199) (lf 131405532717199)) (lf 68727329415253)) (node (node (lf 1140957193) (lf 98966985670696) (lf 1140957193) (lf 1140957193)) (node (lf 12148170901) (lf 950362884863918092) (lf 12148170901) (lf 12148170901)) (node (lf 6510288981) (lf 6493992585651732906004) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 1269787) (lf 1008889885857382424) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 950357389318963242) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826975) (lf 8560145024297365651492) (lf 1826975) (lf 1826975)) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331913224) (lf 900818886352863272) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595147913) (lf 6936723444023752441864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925323) (lf 9445804930211334963268) (lf 1925323) (lf 1925323))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369638) (lf 116561923440716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123159128408208) (lf 6936768482219049484300) (lf 123159128408208) (lf 123159128408208)) (lf 16443547829)) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 1098994317085540366) (lf 34638307581975) (lf 34638307581975)) (node (lf 761931) (lf 6936777493816350752788) (lf 761931) (lf 761931)) (lf 16980549821)) (node (node (lf 51129237020685) (lf 7822320290746845429784) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916332548268) (lf 1044957720908464176) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925349) (lf 8560090982201348735014) (lf 1925349) (lf 1925349)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 100067101294636) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980235) (lf 6936777487219280986120) (lf 13758980235) (lf 13758980235)) (lf 128658162942124)) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879678096) (lf 139653010145376) (lf 11879678096) (lf 11879678096)) (node (lf 121510599237781) (lf 8560172032700990390284) (lf 121510599237781) (lf 121510599237781)) (lf 17114783975)) (node (node (lf 83418980840614172431630340) (lf 837748699420655632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499289) (lf 950352990869733412) (lf 1499289) (lf 1499289)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715)) (lf 140204578824383)) (node (node (lf 6509813789) (lf 810742494416699420) (lf 6509813789) (lf 6509813789)) (node (lf 17114325175) (lf 950363987596787772) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 9445534699940041080874) (lf 7852597349) (lf 7852597349)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 17046683676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 1153052361456877678) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 8781496952580097933360) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3440987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 8559928838321111941132) (lf 14832738445) (lf 14832738445)) (lf 1657386792662138928)) (node (node (lf 10671480967) (lf 286748) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 1098994316682887176) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 7010555459613533536270) (lf 2023641) (lf 2023641)) (lf 8523833451)) (node (node (lf 12282175639) (lf 113259361976336) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 950352991003951142) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 7010564478907416199204) (lf 16980386013) (lf 16980386013)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 6936642379230459625480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 9445588747533616136242) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 16040468623) (lf 12483166266) (lf 16040468623) (lf 16040468623)) (node (lf 15101190349) (lf 8781388846397831544844) (lf 15101190349) (lf 15101190349)) (lf 13724936101522781798452)) (node (node (lf 10035244958226898321416) (lf 12080930868) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12685058213) (lf 950367282910494732) (lf 12685058213) (lf 12685058213)) (node (lf 6510288921) (lf 8560027921910960783380) (lf 6510288921) (lf 6510288921)) (lf 14020102025499227619388)) (node (node (lf 10671579283) (lf 94568200896536) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 950367284923760682) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695256) (lf 9445615761434799013924) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 10994736873683535806474) (lf 13422362664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 9002758780282980319240) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787)) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176328683662) (lf 139651667968076) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 696403) (lf 8781442889593360089100) (lf 696403) (lf 696403)) (lf 134705544077493)) (node (node (lf 10403111059) (lf 917571) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 950356288330924052) (lf 12282388647) (lf 12282388647)) (node (lf 1007691) (lf 7231970434992514236436) (lf 1007691) (lf 1007691)) (lf 70927023792239)) (node (node (lf 4228112399) (lf 10603446300) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 846774592051052594) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9002857875967457067046) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 113261241024556) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 7231970428395444469768) (lf 1679437) (lf 1679437)) (lf 69826572574827)) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 92484965266054652776169490) (lf 116009483362340) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117540287063797563540) (lf 9445777877827245113356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023669)) (node (node (lf 117110136283283) (lf 1008885487810871312) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399027) (lf 950357388916310052) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 7231871364596804927524) (lf 1663131) (lf 1663131)) (lf 9445881521099197104318)) (node (node (lf 1946361873) (lf 1008900880973791260) (lf 1946361873) (lf 1946361873)) (node (lf 565315) (lf 1071972722408276028) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8781496949281563050026) (lf 7852564517) (lf 7852564517)) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 319523) (lf 12214255644) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1153024867290570812) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9445615764733333897258) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068316686594672508964) (lf 139649520484396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495245658989871116) (lf 8560145008904202862600) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 13503584176538450182222)) (node (node (lf 87420906365067) (lf 89619861569552) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213631667) (lf 950350789967396872) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 6125057700878335901710) (lf 729159) (lf 729159)) (lf 2007273)) (node (node (lf 810731505810817156) (lf 9664004112) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 67624193450035) (lf 950363985986175012) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510321741) (lf 6936741473815424745508) (lf 6510321741) (lf 6510321741)) (lf 70927023841377))) (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 1135019264605519900) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 6493884492663606050824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 9445615768031868780592) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 113261912113206) (lf 12684992653) (lf 12684992653)) (node (lf 12322848423038629232654) (lf 6936642381429482881036) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16577896691)) (node (node (lf 1187857) (lf 123151745310748) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 1004392886252634124) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827015) (lf 7231970431693979353102) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 1677893641) (lf 139647641436176) (lf 1677893641) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 950367284655325222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 7010609514903689986084) (lf 794719) (lf 794719)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 10604118046) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532526851584983048) (lf 7010501413119470108680) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1925227) (lf 9445615774628938547260) (lf 1925227) (lf 1925227))) (node (node (lf 42332338626571) (lf 3244399) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040583339) (lf 113263120072776) (lf 16040583339) (lf 16040583339)) (node (lf 15101173961) (lf 9445480640251838119948) (lf 15101173961) (lf 15101173961)) (lf 16443662549)) (node (node (lf 11879456911) (lf 13087752250) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460757) (lf 950350790370050062) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 6936741465019331723284) (lf 14564368537) (lf 14564368537)) (lf 17249050875)) (node (node (lf 837756402512576650) (lf 112160387203096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 950357389721616432) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 9445831934216913190948) (lf 942181) (lf 942181)) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 917544) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 9445498652451324379144) (lf 1663051) (lf 1663051)) (lf 15772262573)) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695639569) (lf 139651802185806) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 7231970430594467725324) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454263) (lf 1044951121959649300) (lf 16577454263) (lf 16577454263)) (node (lf 1810643) (lf 8781505944386189901844) (lf 1810643) (lf 1810643)) (lf 115457138711701987074490430)) (node (node (lf 999886538786652302) (lf 327708) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325111) (lf 950367285460631602) (lf 12819325111) (lf 12819325111)) (node (lf 1925315) (lf 9445777892120896274470) (lf 1925315) (lf 1925315)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 13422362652) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1044951125180874820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9445831937515448074282) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 9445777875628221857800) (lf 13758980237) (lf 13758980237)) (lf 17114718415)) (node (node (lf 113809185431687) (lf 10939924496) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929043885775664726162) (lf 1004399483054063624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 6494001589552452780046) (lf 974931) (lf 974931)) (lf 2105561)) (node (node (lf 954862087049461892) (lf 94567664025616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665754) (lf 1071972720797663268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 9445498667844487168036) (lf 8389369941) (lf 8389369941)) (lf 141304359002337))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 123152819290140) (lf 1368103) (lf 1368103)) (node (lf 4899528711) (lf 8781280757807751200776) (lf 4899528711) (lf 4899528711)) (node (lf 9076870068535266164902) (lf 9445831940813982957616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 11879669903) (lf 138550679928886) (lf 11879669903) (lf 11879669903)) (node (lf 16040714439) (lf 6272631652368769122316) (lf 16040714439) (lf 16040714439)) (lf 16846315699)) (node (node (lf 1140973577) (lf 10603749406) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950764670996) (lf 950356287794053132) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023575) (lf 9445579720543152078862) (lf 2023575) (lf 2023575)) (lf 17114816699)) (node (node (lf 10268876937) (lf 83565568294936) (lf 10268876937) (lf 10268876937)) (node (lf 9224218816401005428890) (lf 1153037514224697382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843423) (lf 9002857874867945439268) (lf 1843423) (lf 1843423)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 9371900839435329765406) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 9445471630853560107016) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 9445804925813288452156) (lf 7181262891) (lf 7181262891))) (node (node (lf 42332338626565) (lf 3408241) (lf 42332338626565) (lf 42332338626565)) (node (lf 16040386703) (lf 138551887888456) (lf 16040386703) (lf 16040386703)) (node (lf 123159128408264) (lf 8560054939110678544396) (lf 123159128408264) (lf 123159128408264)) (lf 16980549845)) (node (node (lf 11879456905) (lf 13691805772) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1004406080526581774) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 7010555462912068419604) (lf 1777865) (lf 1777865)) (lf 17249050845)) (node (node (lf 4093878293) (lf 10201464856) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021045) (lf 950367285326413872) (lf 139100906021045) (lf 139100906021045)) (node (lf 876611) (lf 8560081975002093977638) (lf 876611) (lf 876611)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 116555749425192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 8781442887394336833544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980222125)) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369155862660481040) (lf 139652204838996) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 102762974726248130400632900) (lf 9445579719443640451084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023607)) (node (node (lf 46732801187861) (lf 79167521783824) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1153044110086504468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9445804903823055896596) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 8191210140077751713934) (lf 7516520476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1099000916571226162) (lf 17114325179) (lf 17114325179)) (node (lf 1597603) (lf 7010555475006696325162) (lf 1597603) (lf 1597603)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 15033171996) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 1153049062116687976) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 7010609521500759752752) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3490135) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234445) (lf 123157382692916) (lf 11611234445) (lf 11611234445)) (node (lf 1679501) (lf 6272532573176966791180) (lf 1679501) (lf 1679501)) (lf 70926084202545)) (node (node (lf 10671480971) (lf 13087473688) (lf 10671480971) (lf 10671480971)) (node (lf 33538661834789) (lf 950367282642059272) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777875) (lf 8560054940210190172174) (lf 1777875) (lf 1777875)) (lf 8523849851)) (node (node (lf 10268893331) (lf 102264245534736) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1153037514090479652) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369885) (lf 9002803831672416895012) (lf 8389369885) (lf 8389369885)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 98966650126366) (lf 15503646887) (lf 15503646887)) (node (lf 13490512007) (lf 8559928836122088685576) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 9002857882564526833714) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 16040468647) (lf 113262180548666) (lf 16040468647) (lf 16040468647)) (node (lf 131405532684431) (lf 7010501415318493364236) (lf 131405532684431) (lf 131405532684431)) (lf 64329148440629)) (node (node (lf 26939175837705) (lf 1335336) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443154611) (lf 1004406080392364044) (lf 16443154611) (lf 16443154611)) (node (lf 5973385289) (lf 6567779561946705330196) (lf 5973385289) (lf 5973385289)) (lf 70926889558077)) (node (node (lf 2080612379) (lf 83570400133144) (lf 2080612379) (lf 2080612379)) (node (lf 33539064504349) (lf 950362886877184042) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 9002866882067200196644) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 954862082686615592) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7010510420318724866056) (lf 14564270277) (lf 14564270277)) (node (lf 1925291) (lf 9445831971600308535400) (lf 1925291) (lf 1925291))) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953479747289230) (lf 123158993305676) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123159128375440) (lf 7010555458514021908492) (lf 123159128375440) (lf 123159128375440)) (lf 16443416757)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 950349691261059092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 7010564470111323176980) (lf 1007709) (lf 1007709)) (lf 16980353213)) (node (node (lf 85837127663780156267462668) (lf 1008889886931681304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198964) (lf 1098994319367241776) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990885) (lf 7231970444888118886438) (lf 1990885) (lf 1990885)) (lf 3408153))) (node (node (node (lf 40134925950983) (lf 3490125) (lf 40134925950983) (lf 40134925950983)) (node (lf 26941055131661) (lf 102266124582956) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 8560090965708674318344) (lf 15772278987) (lf 15772278987)) (lf 138554170245292)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 16912449648) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 9445615748240659480588) (lf 134704738771093) (lf 134704738771093)) (lf 17114783927)) (node (node (lf 83418980840616371454885892) (lf 9663905808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482905) (lf 1004396186398179364) (lf 1482905) (lf 1482905)) (node (lf 2056403) (lf 6567788577942053109796) (lf 2056403) (lf 2056403)) (lf 140204310388927)) (node (node (lf 2080579601) (lf 819749693805658140) (lf 2080579601) (lf 2080579601)) (node (lf 140200551833759) (lf 1004407183125233724) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 7010609518202224869418) (lf 7047258181) (lf 7047258181)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 954873077803057180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 1153055659186454644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 9002857881465015205936) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 3473755) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685025453) (lf 9298167918430513791028) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 9445372553860781031436) (lf 1695823) (lf 1695823)) (lf 1657395039200722992)) (node (node (lf 113810124955783) (lf 1335324) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 1153037512211431432) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 7231916388498450808846) (lf 1777815) (lf 1777815)) (lf 8523833403)) (node (node (lf 10671546515) (lf 116557896908816) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 950357389050527782) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7231925407792333471780) (lf 14832804045) (lf 14832804045)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 6125057697579801018376) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 8560172053591711318066) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 138550948364346) (lf 12819194023) (lf 12819194023)) (node (lf 13893214353) (lf 9445471633052583362572) (lf 13893214353) (lf 13893214353)) (lf 13724904574675183108148)) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058197) (lf 1071972719187050508) (lf 12685058197) (lf 12685058197)) (node (lf 5973286937) (lf 9002749779680795328532) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658288700)) (node (node (lf 10671579275) (lf 98966247473176) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860061) (lf 1044951123436044330) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821465) (lf 8781695104366632828964) (lf 17248821465) (lf 17248821465)) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 13690830888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15638143177) (lf 9445480638052814864392) (lf 15638143177) (lf 15638143177)) (lf 16846250155)) (node (node (lf 81000834017453136196747268) (lf 3342709) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 116562057658446) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 9445525676248111906828) (lf 1745107) (lf 1745107)) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 1597552) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 950357387842568212) (lf 12282388631) (lf 12282388631)) (node (lf 614427) (lf 8560136008302017871892) (lf 614427) (lf 614427)) (lf 70927023726655)) (node (node (lf 86441664369572064459407374) (lf 954849988058529820) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 950362887414054962) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 9445579733737291612198) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 8560136001704948105224) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574823)) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031301390908245950482) (lf 950336496316022792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 9445804899425009385484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001705)) (node (node (lf 99516071190661) (lf 79172353622032) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638710399019) (lf 1004400584444756004) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 8560036937906308562980) (lf 2056347) (lf 2056347)) (lf 9445881518900173848766)) (node (node (lf 6509797401) (lf 1144008871808172060) (lf 6509797401) (lf 6509797401)) (node (lf 614467) (lf 1098994320172548156) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9002857878166480322602) (lf 6778560549) (lf 6778560549)) (lf 3326245))))) (node (node (node (node (node (lf 155659) (lf 3424553) (lf 155659) (lf 155659)) (node (lf 352291) (lf 1008906378532012060) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1153044112770859068) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 9003056036550084984874) (lf 2007269) (lf 2007269))) (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068316686594672459788) (lf 100067638165556) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1495245658989821964) (lf 9445588724443871952904) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 17114718443)) (node (node (lf 9731956875) (lf 107212047613968) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 1004393985495842824) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 6493992582353198022670) (lf 974937) (lf 974937)) (lf 2007257)) (node (node (lf 954846693886673028) (lf 1008885487810969616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 950367284521107492) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389402717) (lf 7010528450110397169700) (lf 8389402717) (lf 8389402717)) (lf 70927023743073))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 954876376337989660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 6936606350433440595976) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 9003056039848619868208) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812045835) (lf 3408225) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339945998) (lf 7231790286609372577804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16846332147)) (node (node (lf 9346855575561) (lf 123158389325852) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 950350790235832332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 8560136005003482988558) (lf 1826967) (lf 1826967)) (lf 16980598971)) (node (node (lf 10330573011789929414664) (lf 918813496337596432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029098) (lf 1044951123167608870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 7231970443788607258660) (lf 778319) (lf 778319)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123534344) (lf 7231862342004387381256) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255299691) (lf 8781695117560772362300) (lf 8255299691) (lf 8255299691))) (node (node (lf 24740957888523) (lf 3285391) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040419471) (lf 116561655005256) (lf 16040419471) (lf 16040419471)) (node (lf 13758963857) (lf 6494019602851450667020) (lf 13758963857) (lf 13758963857)) (lf 16443662517)) (node (node (lf 97316510998665) (lf 13423108168) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 950352989393338382) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 8560054943508725055508) (lf 15101272265) (lf 15101272265)) (lf 16980599029)) (node (node (lf 15944730714125) (lf 113259898847256) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 1004400585250062384) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 827459) (lf 6936741474914936373286) (lf 827459) (lf 827459)) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 102815948431499) (lf 16912449576) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 6567833598545164107784) (lf 5302231115) (lf 5302231115)) (lf 16980418765)) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369121227708629008) (lf 123159530176596) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 64327403610133) (lf 8560136003903971360780) (lf 64327403610133) (lf 64327403610133)) (lf 2023667)) (node (node (lf 29139004497941) (lf 684626310076760080) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282290327) (lf 1071972719723921428) (lf 12282290327) (lf 12282290327)) (node (lf 1810635) (lf 9002866873271107174420) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 999903581552459926) (lf 109955994943516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309471) (lf 1044951123972915250) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 9003083055948826001446) (lf 1925283) (lf 1925283)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 13690830876) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1153037516237963332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 6936777509209513541680) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679557) (lf 9445804897225986129928) (lf 1679557) (lf 1679557)) (lf 1144045712696983758)) (node (node (lf 10671497359) (lf 13087408144) (lf 10671497359) (lf 10671497359)) (node (lf 8929061900174174208146) (lf 950362884595482632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 6936723447322287325198) (lf 974919) (lf 974919)) (lf 1908953)) (node (node (lf 954862087250813060) (lf 98965710602256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550600218) (lf 1098994318561935396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 6936768495413189017636) (lf 6241820701) (lf 6241820701)) (lf 17249067233))) (node (node (node (lf 2483101701) (lf 3326259) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 819741997224230942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912860231) (lf 9445363544462503018504) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 7010609522600271380530) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 16040468651) (lf 139650191573046) (lf 16040468651) (lf 16040468651)) (node (lf 13893165199) (lf 6493992581253686394892) (lf 13893165199) (lf 13893165199)) (lf 9224480056519836713138)) (node (node (lf 26939175854089) (lf 13087522846) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058227) (lf 1004399483322499084) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002143725928598) (lf 9445777878926756741134) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846315707)) (node (node (lf 14563877013) (lf 10200776728) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 950356289807319082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 9445579732637779984420) (lf 1827023) (lf 1827023)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3309885) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331929636) (lf 11543085096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012103) (lf 6494001586253917896712) (lf 15638012103) (lf 15638012103)) (node (lf 1958123) (lf 9445831947411052724284) (lf 1958123) (lf 1958123))) (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583311) (lf 139651399532616) (lf 16040583311) (lf 16040583311)) (node (lf 1008919579920498832) (lf 8781415867995595816972) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16980549813)) (node (node (lf 792713258540826760) (lf 13826023502) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34638307680279) (lf 950363984509779982) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564270233) (lf 8560081965106489327636) (lf 14564270233) (lf 14564270233)) (lf 17249050813)) (node (node (lf 4093878285) (lf 138548666662936) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 1044931877553201200) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 9002803832771928522790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9002803816279254106120) (lf 13893214411) (lf 13893214411)) (lf 138554170441932)) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369155862660448272) (lf 15033303136) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762089264516544363790356) (lf 8560145011103226118156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 83417800140907063963435012) (lf 774698303697944592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405017) (lf 950350791846445092) (lf 12282405017) (lf 12282405017)) (node (lf 2056415) (lf 9445831925420820168724) (lf 2056415) (lf 2056415)) (lf 141304358953151)) (node (node (lf 2080612377) (lf 138546786926620) (lf 2080612377) (lf 2080612377)) (node (lf 140200551866527) (lf 1153037515030003762) (lf 140200551866527) (lf 140200551866527)) (node (lf 8929278100447367282850) (lf 8560081977201117233194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 917532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 1153049062921994344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 7231970450385677025328) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 3359067) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 12080513076) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738501) (lf 6493893502061884063756) (lf 14832738501) (lf 14832738501)) (lf 70926084153393)) (node (node (lf 113810124955787) (lf 107212987154460) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661834773) (lf 1044951121154342920) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827033) (lf 6567833601843698991118) (lf 1827033) (lf 1827033)) (lf 8389615675)) (node (node (lf 10671562903) (lf 109960827043856) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 1153011673151037476) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305045) (lf 9445525689442251440164) (lf 15101305045) (lf 15101305045)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 100066161770526) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 9445372551661757775880) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 9445579740334361378866) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 116560715481146) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 7231862344203410636812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329300565)) (node (node (lf 3288473613) (lf 11544059948) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 950363984375562252) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 6936714443421567451156) (lf 5973385241) (lf 5973385241)) (lf 68727329235005)) (node (node (lf 3959660571) (lf 86871619387416) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 1004406082405629994) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 9445588739837034741796) (lf 8657838173) (lf 8657838173)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 12214255656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15638012101) (lf 8560036922513145774088) (lf 15638012101) (lf 15638012101)) (node (lf 16846282987) (lf 9445831974898843418734) (lf 16846282987) (lf 16846282987))) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176731369614) (lf 13691125836) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123158994157712) (lf 7231916387398939181068) (lf 123158994157712) (lf 123158994157712)) (lf 139104664461525)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 950350790772703252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 9002812830075578630164) (lf 680011) (lf 680011)) (lf 9445872513900345000124)) (node (node (lf 1302559) (lf 86864103194652) (lf 1302559) (lf 1302559)) (node (lf 138551150198956) (lf 1099000916437008432) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876163) (lf 8560136018197622521894) (lf 1876163) (lf 1876163)) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898341) (lf 109962706092076) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 9445534681248343408648) (lf 13893197963) (lf 13893197963)) (lf 138553767592108)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 17046683760) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470204565) (lf 8781695091172493295628) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 83418980840616371656237060) (lf 900799095143366672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12215287960) (lf 950356289404665892) (lf 12215287960) (lf 12215287960)) (node (lf 1728667) (lf 6936723459416915230756) (lf 1728667) (lf 1728667)) (lf 9445881521099734106334)) (node (node (lf 6509813785) (lf 11543085084) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 950367286131720252) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 7231970447087142141994) (lf 7047258149) (lf 7047258149)) (lf 3227941)))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 954875276826345500) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1153055659991761012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 9445579739234849751088) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609030) (lf 3490139) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879686285) (lf 102266795671606) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556239) (lf 6051198665889813790732) (lf 61028197556239) (lf 61028197556239)) (lf 13577380161132323209264)) (node (node (lf 13892706439) (lf 548892) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 1153044109281198088) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728711) (lf 9002803819577788989454) (lf 1728711) (lf 1728711)) (lf 8255332411)) (node (node (lf 10671546503) (lf 123154966773776) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 950362886608748582) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353237) (lf 8560090981101837107236) (lf 16980353237) (lf 16980353237)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 113260301500446) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 6493992579054663139336) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 9445831941913494585394) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 139650460008506) (lf 11476983951) (lf 11476983951)) (node (lf 15101190345) (lf 6494001588452941152268) (lf 15101190345) (lf 15101190345)) (lf 112434676543674628493180980)) (node (node (lf 9731956877) (lf 12215148598) (lf 9731956877) (lf 9731956877)) (node (lf 16443220149) (lf 1098994316951322636) (lf 16443220149) (lf 16443220149)) (node (lf 15101272277) (lf 9445471637450629873684) (lf 15101272277) (lf 15101272277)) (lf 14020102025499227422780)) (node (node (lf 12550660251) (lf 100065759117336) (lf 12550660251) (lf 12550660251)) (node (lf 33538661785629) (lf 1071972721200316458) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942040) (lf 9003056033251550101540) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 13825065000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564270217) (lf 6494019600652427411464) (lf 14564270217) (lf 14564270217)) (lf 15772246187)) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055115281) (lf 123159127523406) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 6936777489418304241676) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (node (lf 16577388723) (lf 950362885400789012) (lf 16577388723) (lf 16577388723)) (node (lf 1007643) (lf 8781496937186935144468) (lf 1007643) (lf 1007643)) (lf 115457138711704186634747998)) (node (node (lf 105014032031895) (lf 98959536488476) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705591) (lf 846774592856358962) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 8560145025396877279270) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495245658989871172) (lf 8781496930589865377800) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 69826572574799)) (node (node (lf 9961593097067841052682) (lf 3506559) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 92487031319405306755432466) (lf 950340894362599432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 9445831921022773657612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105591)) (node (node (lf 117108257235077) (lf 1143993478645252112) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 846766895469658148) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 8781397866791225835556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 6509797393) (lf 837768490630152220) (lf 6509797393) (lf 6509797393)) (node (lf 1614019) (lf 1099000917242314812) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 9445579735936314867754) (lf 1908965) (lf 1908965)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p33913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd45398a6f0dca3f0c7c588439e0e210a7e2cf1914fd3f0e38e83df1ec931662d68c589f8307cc5194f5f8a8a3d7a763c5b307ea3b1a7dfc0c309093ef643b88609f171c742d485b30ec21d7c1ed867f1f1607aa073c0e7004d3eee26d84ee9f7316cc62cc59b18b13ede08781ea9f6b13e420884150ce53ece2d685be9f6310a42234f999e323e627d7c8e1119d3d462a18f509f5b101c221479f8012228c3cf4f5f8db23d7a7d5c5ff0bdd3be62d88ef89f3329fc0f98f989f5314ac0d84f999e323e627d3c8670fb13e96457888a9f4716b462cc54b0b7d1f1e42987c698973224625823f18b121de47b88769f431c9c1e68f9f8d9e1d5a7cec61b0d1d3e6e78f88ca9f333e645194f5189ba3d42284c5090a0e0d5a208c4dd08213bee26e8efa91a3234c4684f9994fe0fac7c88f8c9f2f105427c4f958b621e2c37487789f270fbc2d88efc9ea31b347a84f918b663bf27c7c5b31cc13d7e26e859f1ebd3e360fe89ba9f17048453d4f8989ba3d7a7c3c5b3034206fc0f64f8588de15fa7c1c7e5115e23c27c0c3b70e793c2e2d98f0a9df30fa477c4f7f8a8a3cfa792c56b0ac63c927bec08f0112009a7bdc355071a3de641d8f7791d6210a7bac4db080e13b27b9c7151e3920e647b88389ee31a1c7b64f6f8852223e47b888f0a253db637786f30bdd3dae47e887d91a621f27b4c6d90b3e1d5a7b3c52908c53d9617b83a69ec716cc1f78e609ec3166c2df4f5f830213f2135c73104d53d7629c85ba9eb713842bf426b87ca0ea41d5830504d53d6631086429eaf397c0134f4f9e9e1d827aac60504493d4e0dd80269ea3167c27e4ee389ba3b8a3f8c8530fe13d3e79085ba9e9b15f43ab4f4b8646368a7a4c355107b238441e47d791c21f5a7a3c6eb0dce17ba7a2c72b0e5217ba7a1c4e10e521aba3e7c4dd0f9d3d062d8872d07de1dfa79fc4dd0b3a13f279ec4dd09f9104620884f89e7717fc3384f398186053a79bc4dd09f122b645788ac9e6b193c7784f3382b20c22050c19f086a14ba04fc09f00160282798c59b0ead3cbe30d8f2d8bfe190a795c2f71c6d3ca634386890bdd3c9e36386d30bdd3c960d081e69e4706f408281e49e43229478fc8f711e93c762d486e507c61d82135c26b0bdd3c6e11a836c9e3316b478048e991d623a278bc8ed1e1a13c278ac8870e7a23844764f1388923c464428f0f91d6218a786c8e1110d3c2e1f381a11cc13c264748f0791d623e2782c88511d61f52780c5491e013c0e30d877690ff21fc47446cb8d861b2c2f747ef915e1fba3efc8eb0fbd3c062cd87910b7d3bfe38a873c9dfb065c7304219807a086277dc59d082213ea3ffc0830ffe238c3d44ef98e5a3b1e37a87788c5708343158ec691bb1bac46e4ef7808e03ca3edc8af0fb53bd60238e5f01d53bce41287f29de317fc3394eef82520362776c65501660a541364eb1817a15fa07ac6070ead03c6078800d01e91fde75887f69dd71924772406780ce14ba426c8c710993ba60ff89ae9dcf07c44d74ee58156096a771c59709f93b8640587f29dbf084419a86a906192176451885c9dbb3a5c3f94edb891a126c2bf4ed983460dda76bc6170c713b5621a80269da702a406e4ed187f613ac2064e5d8c923972767c1d11d9b029409580d69d97080c13882569d9315042974ec780de08e246ec62b0a5d13de02784f68f4b1e9446e48bd91be22f2762c64f0ce13b0e0e181c1004d3b06103837d1d211ed647287b49d7f16843ab4ebd901e1e6473d4ebb826e0b9a3cac79500113ae609582e69d6f1ffc4718eb5903a0b9a759c60b0ce13ac646f884a884b0ffc24c84249d5f0fec2fc84eb081d125e24b848b0afd209647188249d5b1afc0ba88db8f42236a755c82911be203a74ece9d10493aa60e783c69d4f04dc06b4ea587fe1092751c06f0a5d3a861fd840f0d7e3a7e42d88d9918e236274ec8e310913a6e17687b511ca207a74cc60f04160d0c1124e9791c61ffa401c20b00a2184411447998f32200a45bc5cf0f4a22da25ac40100d612d4312843a9d2b19bc749c6510ca615fa415c801101b239440642fb82a60bea3cec79d10553a460e880a904f60f1c12b880b10913a3e40587b29d1b0ffc028861108413a2e1ff80510c22108a3e7c54309fd1e863d087ce9017238c4054e898caa19ca743c801104f23944134e858412001402a82fd069608e23ddc8a30f753a0e3db885991be2162740c20b00a218441134e7f809203aa73ec8df0fed22ce32f80bf04d919de3cc88b30b9d19d633a85d30ced39ee103805d045d1fa647b87e89a7739ec69d83251b5139ee19183271ab939e602c8617045d39de05f857e90cf234c4334d718b5a137429f852e9893090c11d8c489673081410182071ae10a2e059828b01d52cde59b8b390a5d39d61d687318e621cbc2f74e739cce07b432cc1bd004d13de1ff84f70c1a109232bc6590cae15fa738c8a70c7b23ac442463b8c7a170431d4e6f910e23843f0487f91d6229a23bc477096d1e9e3d3887e9cdb1c9c13083cf075539ae1f589c0874f06dc1da838c874b0e9c2be83a49cd3185432486829ccf06740dd81ec9ccb198433385ee9cc7198c33485ee9cc306fc0f34e5f816202d42bf4e5d840e0df412c4e5b82b20c32623c203043130a66238035005e30a2623ccb70056311a72cc04701d9) (ReplayFast.packedGroup 6 0x3126390877693ef119c25148f78ab61cfa475c04f08412396244857e91c719fc25144ef89de27da470c041008a13ea46fc0650a5d106620c8f3691a71bfc29748c988fe128c463c87710d9230626e8fb4916b17e475048b1841a3a12457c2071d21228e2d98e72914307d477342198bfa0862050c5b30141227e1028ee485f70904624420984120bea429c2451cf10bf610482fc85ff082417f422f840a08ba118c2050461096e103825a84af081c12b425d840e097212cc20704b1097e103825e88170fec205440d87f61032207c3fb081d0876101821c894b169c25244f189b613c2276c4db09d916ee2d285ba8ec316a43b041dd8b5607723b1c5a90ec51d7e2d4875e8ecf16a43b344a98b4e12a2251c5a70945129e2d384a68437080c10d42178406085a423c853108d20de4298836912b22bc44a47a3915e1e8a3f2c8af0fc921a645788688f2f237c3cb47cb91be1f2a3d6c8df0f59215e47288568feb23943fa487391a621ca40cc8d310312026469880890d72384435480791c2201a419c8e110652246475889090df23ac437481791d6205a449c8f71125210647b884090a32144464489d90a2230242fc85110bd1f1645187c48f5f228c3d747cd918e1f322e7c8e30b9d1e5647187948f7f238c3df45cf9162173a44dc8b50b9d15864508560913322742b048979136158244ac89f0ac1224e44b8560912322642b045139126144a435c8910a251e8e44a851288db21ac23640098f4600223cdc79b00111e5e3cb80089e0716947ae4efd866a1aa40ae835d061910462a0859d08213bb60cb81e68ecb16a43b249398b3e24e249bc5b1126d3bae2a78f8c9d5f08447994e6780763aba730c2071dd511de2d784768457082c1154229841608a220ec3ff0839108e1ff84228d5f1384357416189c60582112c20b0449089e10582268447082c1114239841a08e2280c4dd0a0113ee26e84fa89ff137427f4479880611e220fc3ff083d396e0588e5888430ffc210443b880210ea136c20f04d912de2d784b68eff16c43bf47778b621dda3bdc5b10ef50c3e108830e86230844188430d84220c32184c21106110c2e108830a950b084472d41eb8b6607aa0f2c5b303c9079e2d981e68ef316c43bc477d8b621df21f3c3e71f0d2a0e3908f948ddf1bbc7a14a81841e3bb2459c20f116529fe2d98e6694f706540d845bf8b5a151c2df4a798b5a15242df4a7783420fc40f6c5b303d929d6219852e94e73c2c1bb4a6f88ce11fa519c10f137706fc1f581e98b6607a24c6c03f012d24e626e86d71f2d24de3798f0289fb16bc218852e89f3309c660824519cd13be2778543149e24dc53f85ad0b2e16fc5408fd70f1e29dc54286330b5213e44dd853d00fa07ec4c684c9098629e453d842908ce19fc2238fbd094513e6527893714fe13bc2cb8a811fae29dc31985ad0a8616fc26e8f0115060dd41b9870b0dfe1c0c1ec8a6f09f213f41e18e81035a06a463e8da91ae208f43158dd6926f13bc2a184dd1e022a0c49b893903fa07fc0f989bb131a28cc2d9819714fa0dd41b98e6107b229bc5398a7707863e340bc817f004e042405081e50dfe1ba437381bf150a0c2c53a87851e55398629c81fd137607cc51981970b6607fc4c685a51e022a0c2ca837506e629bc53983c315021e247ae8efd114a29d447b81b70e2e0bdc420838d07b63eda53ec5b31e45222e229852e910b13ac5ea47418d723c5a277c4ef1fae13bc53e8f01150629fc29985a50a9a136c2ca81fd03fe07cc4dd898d146616cc0cb8f8d06e6058c539837514de0f0c35c84f1110a222c47588af11f220d419582f714ea3e4c7308a8507b61c543c28f8a89df13bc2a885491fa113be53e8a771e022a0c5278f4f0e8226ec0b4807d1fb616542778faf15013f6e03e81690b2a1e04277c5ad0a6a136c2df8a810b3218cc53c840708923c44277474194fa293c7808a771e9e3f6c3a04faf9f5e1e3c5424faf8c6614d438a887114f213244c684bb05ca01ec53d84290cfe111c443c69f10cb3ebc43248718a6a136c2ca84071fc613bc4458887115e238447888710e7e073c2434fe38b2a07340e5873f090e3f7e4788875915e21d27edcfdb15051d065418a810c663f7c3a04f1789b616541e18f169fc33e944784fdf95060dd4381870b07b229bc1e18e488e8316b429a84db0b2a16fc2cc8a79080e13b44458887115e23844788871090e11fc0e7855b0e813c3e787886e9e9f29fc0fe8f4e9fbb18143214f4f937629fc53b8f0115063f7429a84db0b2a07cc5198efd14ea0ef438b83751fb629bc78bc73d02da3c5a77ec5b30b4a3e4c77e8f0b150a0f6c53987150dca3d3a7eeca830f0a2a141ba8a6f02da3f6c1e184db0a6a1654278888b115e20d419581f314663e4c1b98a7505ee29ca7edc6b906ea29ba7eccf1108853f5e7808fd5898a19d27e9c1050212009a7e8c9bb03fa29fa7e7c5ad1df93f36388862f0d353f2e19e83769eab082c7aa4fc98e4a1c8c2f74fc591c221927e0c6cf06ed3e662f786cb0dce1c423f3c8530fcd3e360cb809503613d8619e83d291eb23dc2d488f50ec13c1e2d68f609053237c4144f019f8a3e3478385b11f323c0453f4f999e0e1c847ca83f71f813c1e5428fc51f3229d47838a809f8f1c742d483df1f171b943b04f078f0e07cc519819706e6)) (q (ReplayFast.packedGroup 6 0x7fc521510d8b5e16cc057910ca247192412d510d827a4432890c6930c2a18da88fc05d2235447630d85af0b62193c347511b8c3208ba88cca4903e2286a88bc6650bdd44564b4898303de25d2889ca31222307cc531510f80ba185c117510d80be048a885c331075923d605588f505cd442601a8216a20f3b8412d51058a9a154404e5103806e102c74180d8a20309c487fc02f188d425630a909485d702a417550958bee425487ec035188d43ee22c8e8c85d7192417588f591ea096a87cc0a904b543de354830ca16300fc09e90b0a1eb193c33750f38286135a878c5430b3e1b3479b50ef88b6180c022842289db14d427650ed8bfe181c38850eb8a7243a62c385baa1cf270c20889c4a1cb19fc871875f0a0e143c2dd900d0945438e47e88ff10fa22b425185050b75438633f88e30dca3ffa86fc545011e05fc0d850dd8a72063a86dc0450c06116c21050d98caa182c1488672a1af0a3c02480f2a1ab0a4485e50d386220d226b9c8d11155313e2cf85a11d4930fe61f82490486093461e4c3f987e092c11f8c4e987f35cc61f50d19b2e0a0c66e50cf801e03b26e9cdd304e609f46c44dd39b2609dc6f74c7598ea36a4673827f1c3131d663a8cd904fa32e263ac2830502364a628cc75049608fc6284c759ba608f463a50cd80820272865c00b002e061a864c23f0486363a863c49509a5431602190c38c16089a075c01101d520de44688370659430618e8d6e9ae709146b950bf9e6e063285ec60b044942ee023818ca173164c06a81d4a16f165c29f8fb2a16b1dec3be86f31e8904762c285ba822f047408b8026a167012c858c0af01d942be026805109f542b606a8cbca157156c251503588ce19fc24290350ebd42a629f8597214b3cdc8528f3ca14f3cf479b8159214b013c0c250a38ad215ac1d54efb8a823bea850c047009613ea7e9d0891fa5427e43e85129fa73f4c84ed08903d607a40cf8658a1373db43be5099820e042c0134bff80922ffa84bcf451ee31de47b8877aa12b18dc44e87fca1271c740c75091837e07a2847c51d0a56118a846c5f7188e422e76e822ea11306ec0ce81e6a10f0c641aa5085a086102a750c1bb1d41420e31b808321031ebc45f507f9f86210c7e3507d8962134a83dc03f01d941e623384a6a0ef05b46b0507584c20e92839c727075141c60e0830ca0df1ab41864f2b833e3caa471c4670852238a7c3c4671f0d26a62d485a713513dbe2d38f6ea0db1c5c39f506b824207a2748c4291d2141a62f186729c5f0bdc1ee83b71c5d13b62c5840709d937ae44a88f09b0739f43db4cc98a3a3eca656ccad1992360c6f58283198d3326138827f04fa33226c1c27704f2334a656ccad1b1e32bc13d8d82995b41a465682811b0941a613a82731965419e026860f045541960278ea4a0c720f447d8fc69e431d9479085baa0c3162c278505f88ba113c297461d8c3e1874297505d8b1612147ae84f0a0b7081c13882188fef09dc13e8df087931fdc1e44f4ba0b641747a58e36a0bb0c6418e8daea0b7371482d8e4e9fc31b940c7c18f0b752ffe30582a304552fb62038fba97c33f8477f4b918156095a5becb7d17fe2e0c18e8be096fb2e445f6832316f92e4618c83151721416e18a8e3ea0b309841d54f499f8e0f7c0c882f70dca3d2447d4f7983220bdc1ef86e51f863de41aa48f5901a207a0c7c8f5114906260c7800f0311415e0068098a0ab14d47c3446d8cee11b2829c7150e8141462e788549d671954759504f8d723e02826c6072097193c2f74f818e2e3e02824c89b10ba102a823c68d0efd41162ae8484a087217c3fe4d519c4a13ac6a850419e7a3cdc0bf903f8c121082799c16d1e6540f60de811703c940ee33f87151e3e40243b180f707b607aa81cc43b0a5d13b62768f5d090d40de4638484a06b21d447f50338d7205b41e18d60a063064c7b9902f8dca21ac47d502d871a211c479502b815e03aa814c72d0efd409e2ad8484a04b119c44950238dce1aba810c51b0a5a06c220fc04b083d407e3068422a03b10a44fb4f438b0614cc2038f42a03707b408dc1150236009a80cc78b0e42405e3748776a02b0c1435750138dca3c8a808c46f096d403e3088ea4a01b21f4455500b8862134a804cf1f10ee1c5433f875f0a1e12a2803c6890d0e1b2a802c64f0ce5400e29484b6a0030fd40f34fff90fa23f43b24f13880e162c7898fba9ffb012c2104ffb9fc21ce23d1c5a903221b943d188ff0ebd3fe62518f6b0ebd3fde29681e69feb12142ad87389fe716340b586b909e13fc637a83f50efd3fbe24288730fc53fb602f80989fd70fbc7f34fe98132005c0c24fe78e5a1de27f2c7150ebd3f8e78f88609fb7011c0754fd98ab61d7a7ebc26907550e8e1d1857e9fa306fc0f64fbd803a06127dbc4491e233c4427644b38cae12cc23c4fb59f921d5a7d7c42909493e5e022841e9f2b181c338447188e215fa738ce7109d93e363a4857e9f1707a4296857d0efd3e1e2038fbb08fe3d7643988889e9f0fdc5414f439f7618f445385ba9e67162c2038fd91f751e9e25186990f4e2352787c4431e1e11fa795c19d004d3c8e38a87609e2f18342104ee7885212a2772c46709493a860ce81609d23223c4414e858c06108239ec5950e2e0ef439e4e79816603ca3e4c7950f9139ce02886110455) (ReplayFast.packedGroup 6 0x23cc8f452479e52491a92fc8510ff94976256852ea4b723444775259896a14ba8abc3e322ad495e0cc921ca4ab220c4448f1f10e62fc43b0525399ba31c40938d20a4a31bd41f49028a49f1e643db4fbf9f7e0a9a32fc65f08f13b8e29f8ee2a49b143c4fb4ed588023b527fac86f11d23fd2925c4050905492629f90a12441491e37a83f30efd491620286b11895490e0b58dbca48309c46d7523f8e2a1c5c55f523d88ce021a3ffc85300b21ffa816cab907c22bca7c0d02d1f0148ee2b984b6a473237411c52118ba2484291bc2cb096d48d608984cc97e3156c2404b6d97322db418d8bf0a01f0144807509f91c610a484f523388ce10a444bc86b112d48c6304841ca45f0d04916c04d045148ae30391aca4530134111522782b20c3a37bc6f70de2398a912c5af0d1d488e2ec85e70ce5488629f8ee31e2e468290fc45911c2108290ec4351d9141a62ea9068a437195413644878416083c15344838906154c2434e8588ae3a1290cc15906660c3290bc6090ca619ba90ac60b0451484e32a866ea423176c337520f80fa069a252c0f90949483602f8096a4170a8c33a4e9d9d3a0f1a904c29b0ce9481e37a877ca40b0a7c33a45178a2e15fa901c5d50bc619ba900c0b301dd47fe13383aaa3fb183c11451fb9bfe37c413e8d8ca3f310e425b51f78b5e10c476451f584c20b4a08fc11f004d47ce4738f1f1ee5402e8058462831f1c540c750658c124192738c4071ce216ea8f8c3a523df0d6c16951ed896e10c426b4e778b621cb473b83aa9183150446051eb91c206c28f4c5550e7d409e46588cd1e3e21bc3b085558aaa409a8f3c87511a9479620084df0a5d478e2c28f02a3c30384072802694f715140bc8a7aa3bf0ad4158877ea3bb10e426650618a2a148c0d84837906e41820b0c19502c12f4e5e98238a3b7066403851d99c2e38742758d4a9f5314647d451d7886a01c28eac05f007e026a788c8f91eee0e32043c4db0b162242042cf11088500060428001010d474e204847ea3a319fc3b28f6b20f1473e0cc808d03613e3e1f58f8e999307a40f5856b199147360d083f103d5472e33f869c97db162c5f650e58f0e4392836c59120d940263c190089e2714d478951ad8caa46b25e9c20d17a547260a682f2a38f09d487c51c5833a0792880c247220137862d88de0a34b160c8d250d78166435a8e1c043044540060d090009fe714dc7f94219840608628d0c53f2341419e1a390669273150449c51c186021bba855c67f21561d8a8dfcf03115623443504ec989ba3b22259c429094502ee2bf80bb096546f6032844d0875232623388c8a377119c2c888c8a37306fc2d987270b4215fa78ac1bf03c9378626f84010aa21ba42974dcd8e3a43926dec6b91e2a13c26bfc8f911d21ce2625c53f0b2e3cda493c927189609141258d7e98af152461fc5991f65249e6448de1047a36f217dcc3f1b9a0bec6be824718ad244649381f303e22442493c92703f2241a8dbc1f3120d46d626f84010e0e46c637d852e873b0e742bf4dcd987e31ac6c9823d1b9946ae8d58787236217ba8d9c54309f5066e2a884df08021bb40cd852ea36325948d785b109be1ba420085510a5e065c8ba51af922a07f449051ad851a19ca8d5c9570bdd46a67d8886590ca1a828d3d0f50cde19443bb4f878b2614f40b48f86a34b14cc2dd4ffb8b1a3fec27851a18b2e13ea5bcc3ed1fcd1d0e171869c8e771cec2aa874296eb2de48d08bb704fa2dd28d0c27323412de65e58b7904ee2ec2863c5af0b5a05248634b1196222f2a8d1c04b0c1210928afc1f912d13bce5cc8c0704fa2f625d4c48f1d192e2e1ba915e96e309e459a4b1983b62922429c20510a52c1e77982fe96072c1c5b88b8b048a2c0a583cba9160e08fc58c4ba9847a092c5d4514580c6025a586d145161946861388b82a33f0044079519d8092430a8cdc6050092089a770cee1221146663248258a3271a8c17f4b25a3262cbc59a827d1649464e8c98b7905022e0a8cbc249232b09fc5275171806a45c28c9c27f05062f2a780c0351e0245c28c8c7ad101d463e302918d8086089a8c5c08323131ebc3fd51878c8646162ed8672a3071efc07e518186861d5a175c27505d5450e2fd9142a2ff15c42b79058a2fb07e450a517b8cda134a588cb11048e2e0a898c26504c62f4c8988238a28b451458c8247171545161249144a2f3189c11c4ecf80663b3a8bbc461013545d649781f31241457e2d6915ea2e700d40529171a26a08728afd15f22df45b450a81f7135d45b60f7916b83e6272a5e9c5df046e009a586cb79161a092c5e951698c4208e28b3c23905a94596031805f05a9458e0f789d0a2c307cc579515f8b5a16cc8aeca4313b607f44db515b957207cc50451598b6216cc8ac912b224f449c52451598b6216cc51b8aaf22af0f8454f5155865e0db28a9d107043945460e58ecca29f1fcc4058e60a29b3b8410e4eab9d560bf28a5c6212293018c11c514783fa273a8a2c24d1605450e01a821ca28311840a7484f8f76213a5d0cb83179608ec5d0513f86fe22ba89ec12901ad44ee093805700fd44e621e84cca26f3b7488f51359b06035a899c5710ade16c42d983f904c20eb2898c01b0bdd44be3dd80d6a25b07cc518512b87c60f7c51c51298396035a88dc0592235449e1ee8abea24b))) (q (q (ReplayFast.packedGroup 6 0x336e0cb81e485bf13bc16f8a6505c6261216fc2df05c22682636ccdb026631b2741ce8301b94dc6096812918494dbe0cc88de91bb08e40d588dca4db1744936443b88a2019421d536d841a083c16a4f57986204cc64b4657832a3d5a255c657095611e29b5c54308454da60de81e4a3ff009c76191fe9f6f101c7db43018bde1cc4363830120454d9e0d680410282483278ac1971e294d9633f87150d3a232c926c8771e3e49329b1c50f0ebd4d862ca83c50e7d4d7e020818c9e133c24836535d90fe0472788c2f71e223f1a9adc717077a06dc1c65359837e0fac7364f818e2e0bdc1db8f80a443165c4709220a6af1c543c1875ea67706840f3504987f6412299cc2e910421e6488f4ebd9d7a227a3bec6e90ef92c1e2e185cb160e0872360c5f90d81498e9608aef15e61e0c578517d8c06108a74fc26f0ce51b062758ed11d3e1b0289bc51d06ce38d2892c80f1cfa20a49314297852e0cec1124e358c5608e4036852e9b4308ec6abd137043534f614e82f29947328c69acd3522fa25d269ac1f103e6267a651c9db224a260a650c015001a026a64fc291231d1e6e3cd8d3d03960734660823b19a51e6e3cd8c9f039e34da3cdc79b039e352c11d8d408f37328c11d8ca0851734d4145879b06460c546ab4d3d839607346594d359a6a34f46d6831f1b3134f618b83251b4134d669a8d37063234f23cdc28b1aa60c746b0428b864e0c8418d8e34819700ec99d40c9828e00fc1454009864e13ac10185f907f6032410e80cb00121e6c42f87cd1cce03540ba40cb818e032c99c8174819313ac1fd87f30ff21fec3ca87cd10ba05d40648e66a6ab1a8c17e53538bf60c9c01c821aa31300c48c48082a6a302ac730934f81fa1f14409534d801a098c113534b8bee086a9a4c22f0006096a9a3c3e321c14d163c28fe0a6873c7c43b867f25e2076c85553418d223c3a99fc1212399238e23385950cfe1c542d4842911c63fe443c850d10de23a4448848503921cfa99ec1ff12d1236e4c781ff152905ce0a984eb0d4605cc46d86bea67705cc99cc85b081d4cde27586a311694cd60a9816ea66708f41238dd0a0174cac80584d6a2bf26dc8af89caa6634cc49998d3f062e368a999c321062a3562998cdaf1ac60c6c71b532f99061104722532d8866118a995c54d0a92135a994c475096d4c7e006931ea64f002c00b818d239d4c961848eaf02ba06c2991c67f25e1287e2c185850b12287a83bc6b920ed4c8631582390c42118a98fc0b925a128be0f98a2ea313462410c531d900608a43028462a63723c445691a4a4cf082c9338228a633010c3028228a62f138c26e818c9f1b1d547c651eb8a8a05fc8f553158d520c2a989c1b903260f740ee522d868e48b2988c0570056049c041530f8bea214c205885710014c3698682c3054d4c360269214a61706fc3968f41058e0eaa7c4c5451f1147a62a091e88cbb19741364befa5962fba984c10f07cd4bc643b8f1f25e14936926875ea60f195432883aaa60b46cc36e53038066074406b51fd868647f2980c24921f9036e05280daa5ff017411752fd80c6027297dc8dd20714be6390859b0f1a1d5a3e4c6e506ad05c63e48170a5ef169c2c29024a5eb055c0c252f389ba138436e52f18952129c2878fd8a5df065c0f552ed94022a540f98a34a5d7110420552e98a921e3c7d952e795da1e1c57452e595561e2455652e386e624fa970cf45248d485e320863f1e89405655f867f15751066368854308311bc637890148917122c90b4bed8a6a2fb28eac13d23a9473e2a791cea38b06ec8e25131841a44c281dc783207541062cf9040a1bb1e1c86e4f338a6a3cca818c5a920613ede29a8fb69b9b1e1c6e652df8c7e1c4296ec50f0ecd4b6e3668410a5b326943c389a0a5af1a2c25b52d58cf24b4e1f69028a37f18cc8df52d1a42a0a9a6dec5870a6636f2967c6070db94b3638a873ea597138c270830ca1571d9428790aaa5931c543b152c784d20302962c9cf0f122732961ca9b0f0e2a5a960d2c115f21e2457b52c18f0e1e1457a52b78a863cfa135c3e5256e09aa95fc51d06d94af623980c0a57709ec6f852b98cf212ca42dc7cd10b5490e38b92429f0b16bc7c2411f883613ea08cc119023d4ade11a82d898d70b9403d8c6aa56b0fb47b84f5b8bde1cc47ad52b387722ae2958c1f312393d5e29181991ead4abe33c82d4a55b0efc85c4fff8cfe3ffc4fb52ab85e213ba7ebcec31fae009a954c3b909dd4a9e33f8a10a54b05a427852a38022008c0c252a19cbe03ca94fc8e30cfe119c214887b1ff21564435529d9e7a14042a08e8ca537058c0d35299898e2b2294bc2e10d414a564dc821513794a4e0ac9291809a0632947c3cf20e93c5e27d8f171e794a36178826105a14a2e2a7817f23d149a61789268a5130bc40a752878482446a942c211041e0e92941c6091d49219e43388aa87d31bd41f4902906da0b041d752818186075293fc1f3141d49f6169927b85ae49e60348238a4ef29ec013527589822b7a939c6090c0e3cda7d3c1a71f4e3ec2938c1fd138149be0f98a0ca4db176c338524387761cfa035c58d2485019e0358066a4d7017c013526984c20a9a933c5d7004d49962fb821ca4c70bfc2e2821ca4c34284076524588fe491439c51e9882e238485090af00a523ce3f187e710e6) (ReplayFast.packedGroup 6 0x395c0e38e52868f3cdc1a384fa87ff0ffc200814308c5071e2758d6c810f407443c886f0b26119c2d384072736021c0e38480833711fc497893103363f9c4b2419b8df2066c2cb8951124206d44a785a70b36258438a8599129a119c04388f910f2257433f89f70a1e4d5a0cdc6f9129e43943c0895d0fe216b496e819b099613244a08949268e2532872ca790df13f9e37c83ed1fcd1be637c895688ff439423f51378f064f9223fc921121e11fc4a293df03f62452471c78311c543965198930a01b14b489b4fd98bbe1582738c5850a0e143c2dd900d13ed2de645291a492230254231490b8a9a118a3f6c58508ce1c5487246f98df21fb2484c6e90f162de23f6c9110fda46dc48447ed921624449ef87ec9bd71b946f549198cfe1b943af490b922211fc48c81ff121537ae33f8fd892232444498c47f1289245e3198fb0922328cc8ba49018dd22de2012c59f07fe004c01284fb12023cda483c11d201a4072481c3ff002600948d08c4b12031b640c248478e2e169c2338dea8fe3243c0f88920894b14cc738447f894a11fc8d789568fdb240c0fe89068fd72444498890903fe245a252c47f094a243c4ab86f983fe24822f6c3bd20d9129623f894f12ae0ffc252896121e217942f485ed0bbe175c49087eb1e3e158437c85512826065c4a08fc726f11fae4ab89510bca17a42f685df0bae22948d28561a3562572252c9570ac2253426389490a72129449046f983e624ba2b0c957124206dc1de84a50e2e255c2f285e90bda177c2eb850325ee239c4ae91ab20d912962c387170aa207cc4979413032e25049bc83df268911fe4a785a70b5a24040cd8941094a243c2648f19129a258423389210e2e0ffc0db847f12a2312c2cb86d5216e4ba449e878120fe259223fc59109b62264439847f080e508a252c5ad033625042d384a5125e065c49093791e3206dc38e89610b2a1be44a684670fd6165c4a884db0ac2211c7e1837512791fae78c89611f4625743c093e48df312944978f1912c216b40cd8941032e4de41ef854923ca24841ff85991f4625743c086f9283a312ca018950894b129478c8960894b16b40cd894101f24c4c3f6887d0fd606e438b87f1129a119c2c884a48fe31c5c2d6819b128203e4989859912ba1fc497489649203253c48a8921283225340fd8900a83350644a88915124250940fd890ea84b3e1ca11c4cb1291508633f91baa5bb24540f789209203132448747f18fe224043f6887d0cfe0f8496e84a8a83f14d443544a58b4e224428584a4a05f06448178fc6a83b1c7433f8762a8370fd4541541987fe004c01291a118961b540c254178daa4fc2a0ac54509f54fc62a293f0a8271bb42d981a123c950462ba856f0a5d503e2b185650c39503629c8fb0a2c34584524540b8b3e3cdaa04c6070bdd501e3ae869115ed46ee214840723754c6e2c884672636129c43c887710de232c24281370d394c6e2c8812902621a748f384848d0b1924342446d8b0e4c6c827442b885210ac23654058b4e119c44993e2a80723e4474858d0e3a0ef439f4f058a6a3c145f65401a3fa1c429ffcc6927fb04c461948b7840a186445b53fb988609046bb53f98cfe49329fbc68d20314fd63668756a7e71e447dc53f1830213fa9f7c3f727db043c97753eb83024e429f4c6d51dc542ae78f88770cfe42aa9f3d24d11cd4f9638a859108ce19fc9b2924d026e4f8e43684849bd737ac83653e1832e043c0f253df832e3e3a9eed03b11cd4f6e09089baa7b316647d152fb9d464bea042c535080e10a404253d78dda14ba9eac46109ad210e372871d1f86210c3b34ebf8e463afc8344fe980823fa29e9c0af1cb14bae01892eaa7a314d427853cf8ad24ba29e6c575202d4f2e0d684f708c54f260d781a90a5d4f1e0fd899ca78b01f40b48f129e0b3c140d350818f023e8a31dc0570882020c840863aa7870e44197830a872f0e541cb8eda9cf7017473d80fb0f8a20129e0c4911d0922e62978369247118de30a863711723a5c42953bf82960bca9dec5451e6d3b4601d8ed090b7399c01d84eb10b54eee03081ab012d4ee621e84911ff9464e0a99192a76f3b7488d53b5808a40fa9d9c5290e21269e4d380d512f94ec638886ed275f1b9c18653ad8bc61b7242dc85b02ed3ab6275803b02a61a8c18f8eac916b13ac01d86a3063e22d29d5c11b11454ea60c08ee2a74f19e43b253a58bfa1034821d04304314e6e9cd8beca74740042be8ff0a743043c8e6539f9e5614ba7f0c71d1fc13f3e1f58fce9fb33f642594fbb82d23eea9cec4dd1ea243c40278497207d4e6e441887720393f9e3c786e91fcd4e663c090b6a72f043c7e990a111c2053a9cacfdf0e7d0e8e0df857e87430e841d152a58b1e4a929c9c6e91fd547a60c191e8a7231b5495b538f807e02649c6c01501d94e2e2cf857e9f073e0c0ea4f898daa3e22803d00720314e2636286d11e514e1e2e8861b0dba1c42916c4912165183e307922ca5d717d49755385837e1cb41f783aaa69318643249348913f3a5c4058e7b0b92227a292c5250a3214ac28f861d08a6190a614c03118514e0e2ff866ea7030fdc090877f0af215f425b852b03d94dfe965857ea6fb32b415384eea6f7046c1619088a6f337844b24eb191661954758826ca6ef02c407653759d1e096a9b9c4e1061d)) (q (ReplayFast.packedGroup 6 0x2f0e09186bf04262f0c6d0814d054d36860918f0116b213748778bbb0bfa00f40a6846102863cb45d78b4711b2188430d8bc117362efc1938da09e03137427181ad0082061a5e1c14902452c667be87f085d310f404f41239612048c5d78b1905d24e9258cc123175e0bc435f42e99612048c5d782e91e024de2174cbbd05d22c240918baf263e1afa248c2b317350ba6584802f02462ebc12593810ff61ebc3f98e971786020c02b936d168d048e584812317862ef4174861b087a3cb2174cb0902462f0c5de843d005e091c9c087f31d2e4eb45df4123961200bc12393810ff61ebc16e9365168e048c5948135010601645cd9095059a2ef45df93e505d1048e5848247005e4e043fd87af26ca2d1c091813f16322ef4248941305d30ba45845413a0fa2efc9f2c69526f1124635f826f09212c66123802f27021fec3d79365168e1ff444e87f31d2e17dc8908bbf059a214c5cd412396122c640918bbd17864f9284acbaf0d7e09bc59482cd177e1a4c84a53e596122c645d7824714b62c645d78b09048e00bc9c087fb0f5e4d945a381230a3e145426584c508c646dc0178baf048e4e043fd87af0f761afc13784dd165204d48328083000226745ac800302d2035a091cbaf048e504ca0c8bbf27ca12fc2658123165204d44c24123805e091c9c087f31d2e50645df9287173618843fd87af26ca2d1c034823906c215dc29180af03ce048a9f2d3e5175d5066123802f27021fec3d79365168e0b345cd80590272020a248c47b092226ac5dd5413887a504a174c02f048e4e043fa881f0d7e09bc1745413975e4f947978bbea7cb00bc12393810fe63a5c9d6d287173634f63108f2c9787137421e84411776123c9184b19961234f45e18b19274b00bc9c087f31d2e4db45a3812d13094e0635f826f188e17ec2fb8bc10e0a2ef29b6c2bb05662efc88d8b9a97871afc5e18f01130a4c7e099829f1651412e30d904a9e031afc2ba8521047a2e6c15991df056a0ac45a38bbf17721d7414f8b29024e269269ec5650a2a3ecc0a58b29024a2c242bb8523028a132c26481e5168e015c0528b19005e1afc13784dd1a7a1fec62382190be210745dd4d3d8f761ebc06b807f03de28c258cc24b27591afe35f82f31a7a2c646abc4c90ce92c6658c86bf09de3c0498f4d3d963234f46ab8a4f1e022ca49df86be9e030a0c3a78bb49aaf34f49c085fb0d7e4db45de8d57047e092c5da8b9b16120c8c17982b3024a051c5a38b29014a0a0c780536d8e162c626abcd3d0e9e2c6269ecb190e162ef49b687930cea34f423d93a517761afc6ab93810bf6504c42e87fb117e4d4c31c8b59087a11049f28b08a827399c975840b16b22c2421e93e5829a06b404f53a5891e19d26abc6170c2a2e6c15a8bbe9a7b1afc2ba8521047e477c5cd4b19a6da4f949d28bb517864e0435886bf0aee148429185150e2243b469e9413177e05340a28b09168e07946ab8bb90eba2c626abd3810bf61afc27091f105622ecc5cd831d047a355aa09c64f0c36401432184b90d1d4f962ba85210ef21ddc15c86bea7870de48c952f788824bda9d2c4ef27021ac435f85750aca0ec414187571652481624a9204a7031afc5e088d9176a13bc141931fa77e2ca235fcbaf27021afc5e088d9867e4c7a35fcbaf09de09fc59486bf049208ec1238bbd17362c241068621229649ac825836105ad1afe46c86bea68b13ac5ac48d986260c9c9a28b588d7f13748d18bbb26da17ec9c0821b0fe61fe441288d90d7e1ccc9e1832f067a2ecc9d28b588d7f13748d18bbb27ca0cbc19e8bb316b21a8c27586bea7cb13748d18bbb27874d145ac84eb15254eb63858bbca74b464c1bc83d6a7032ed413e84eea6f31c2c5e1504b89c2137c2ff904aa6db137401e80351776468c594536580ae04bc0415345808e4c5a98fc753263d49ae01f84df09c602bc93545178a2a145a99bc8050f8a03f27fdc5371ff54c7e30392f29eeb14d47ba436586c60d94a08482b8b32166c87a439f8c92446c415825a873b0e7c1ce530f93964c2e4cf81fb14290f261e4821ca6031e0c9b246c180761b0295ac72d2569002601c8008a5fb0fbc98551518066454297bc031261d4b7618f9336a54b02bc98f49ab807a26aa89dc02b22751be613986f89d5b17e475640858b160212421c3df10854a7e01e93a49f7714dc7dd52218a7e4882924c27f260112962c284a4881f17f42074eb385223aca8c9c31f232548b63278f3aa3e30d649e14c2980e630a28dbc13f245946be29b92a49da317e4768519d80864bf28b7c4c30335457602191fc85330a648cd465f8546467205fc0bf0cbd10662ce841884d74db413550e58b524a7a7d3c53d1f4d0fa639683e8a10b0f948f850418a8a410273bc1c31ced41562c59054a09f1634827502b8b2e4922207c03d081d3f9e3af8f6b1dcd27560cb90df1fa526d601f902a8de31cbc37849ab8bfa421410c496b809a0d04111494d929a26ac4ea81fb145925364a6896b03fe26d24a6c20112993a9e20b84130b45394e18d831f1b89047e2ce811e9aa335447164d6d89a230fc26a49618b6615fc29181e692a3174c9d6494f841e003401080b9213925364d581fd12f925262a78093036124c63df87b2925f072c75347f1a2de457237cc64906fe0962240c68d270111fe2998740838f) (q (ReplayFast.packedGroup 6 0x9d40548313071600d413a80a9049208ec5d3870505fe2eaa1c4c05b006a048c1c0827501520c4c1c48bf3067e0bfc605438980b60b2c1c4438b807a44221c4c03504ea02a41898bfb067e306417fc5fb043a00f601e87fa83a7138426f904c80b709d405482ff00b6074c3249123101e204c05482070626137419d834316be2ff4019815307122fdc247900e87131a8c41483fb0bf21e7c33b86131161074e091838106762fcc1658bfa80b70bfc091838107120e2c1bc831317022d5419f8b8f0d462e141b0815300662bec11682750152136416582c9171a2d0c32491230256203c409881510521eec3e2885105fa3b340e9845b07f2075c07d80ff00aa016c24f9169112a2e2441f86930c2a1f24340445b815209d45c691231016207409585750a421ddc17686930e162e2217fc12304ea02a417f8b6f17022d5419f8033171e116c2e58b8c88b7054c0198381170a09d405486bf006602a410391c70b9a17243e68801105a2e242ff861b059e2d0c02e92ff0f2a090442a8643160210f422d8ed1170d20b6121910f059e2d0a3e6c03304ea02a43da892e8f97090c5c442ff82460e041bc833b16be0dc419d8b9f006609d405482ff0b971afc89142ff97e6082c27084df17f60bfc110864f209617bc5fc861304863ca405483f9059e075c5a5812b1cf50bfe13a84ee8247048c13a80a906260bfc01981530b96095c5c0880f067e20a48c98b8e8b972c1c892825c85ff09d4054831316be2d5419f803516d217ec10e820984121fca091c12306762d7a091c275015200cc0918153006609d4054831305fe172c12e86bf807a204a14bc33b161d08264058256824720b401ec7bb125d00e601c8b73007a010c091833b242900f601c8b7302460cec01e82a11ea900f601c8b7302460a845de803916e6048c19d851f0a2a39cc23188d924522f045ac8b0900722dcc091833b1ce62eec220803d175e093426e84eb14d5048e09180390cbe2dca0bbce9d0411048e01e8baf176a2ca4140812300722dcc0bb821f843e13ba0bbc4dd09c605dc0c38bb516522d640e8812300722dcc26e834317820a5c5dd8e8b08b2137401c8b73176a2d6459481d102460cc45d9834317820a5c5dd900f08f600cc01e8baf05020c4c584813501be1edc3e581a526690a5e2758a1282ef00f45d78bb516520a04091831300722dcc2918515034605dc5ac803303a20cc45d993350f9a1ee47668b47036200cc01e8baf00722dcc10584df09c6017c01380a3125d05de091803906822dca091c5770aea1384271812307560eb41ac830c824705dc271803916e613749488b29176a1384271830f1766048c5dc837b16b2074418b89fe82471384271830f17662ed401e8baf00722dcc091817716520d845cd8297008601345848b590482074418b89de852f00e490a8b728247048c594817780722ffc5b9412380722dcc0918b0902df010c90a412381861384271830f17662ed401e803916e605bc5cd812302ee0134968896a82ef00f45d78bb50502030c5ac81d113e6277c968824d001645a45de416f976a1384271830f1766048c01e8baf048205bc5de807300722dcc28f851510062eec231844114a505be01c8b7309ba18140b78705245e2eec52a9345178105be01c880316e5050621e8e8a807b00e45b9829b0079048e01c8b73062e0c645ac860f178100f601c8b731d322f0401e803912d62dca01ec03916e615dc2ba84dd16b23a045dd84eb007a2ef4302919b1eaa0a5c5948331176a2ecc1d681d11d5a282c1dd89f8807b2d6401c8b731d022eec275803d0a4614540d8851f0a2a00f4317846316122eec22084dd034a274a01ec03916e6431401c829b16e500e601c8b591e02048a01cc03d177a17dc09186bf042615dc26f84e30a4600e40bb8bc102822d1c0f2816f175e2f0c1248131007e4e043f987fd1d2e22748878b9b041a018c01391e11942260421e81db22422ee41658bbe82df15dc291814103ca2d1c2ba85730a3e14840b78b9b056a2efc25b82b123be2ee40ed8a3f148a124633f8a4882df05045a38039007a2ef411f861700ba422c9c04141807a2ef4248803927021fe43e689e304261afc09181771782050402f8097034605bc9358b29039623645da832113be4cd419a8bb282df00e49c087f90f9a05dc5e082111766054c18d893302de0cfc0e68bb493c7084c35f812302ee2f042bb8575007e2ca40e5901f11b22ed4153832113be0adc19a8bb9075e2ecc1bd89e2a03f00f45de8491849208fc2488bae9b43011422c901e8283050409e8bc391b20a9a0bbc12302ee050c0bb86bf04de00e401e8bbd0bee0c9c10e87fb0f76048c5a38bc3175e05248a88b28978705dc09286bf04de00e401e8bbd0bee0c9c10e87fb0f76048c0a38b29014a44a20bbc6bf04de00e401e8bbd0bee0c9c10e87f31d2e05dc5dd8da117862e6a7cbc45908452f0e01e8bbd0c2e08fc5e192ff168d2f0e091804500be2f0a6d0c123008a018c5e1c45901351e8622c8f9682ef1afc1378039007a2ef42fb8327043a1fec42e87f90f9a048c2758e671da210f423d84dd02ee267201ec1230d7e09bc26e90ef177600f42fe8bc31b422d643828bc109d62674193821d0ff621743d08e671da211ec21e8177813e32840d1817701a241ec5944da19786048c0d68461013d) (ReplayFast.packedGroup 6 0x9fc1248247174e2c148778ba50caa17fc0e9847b270619cc385870505261d5a0e9c31316de2d5c01985fd043a1fec42e8e670e0a2eaa02ac03d007201543108177841e138426f81d2824711ec32a82931de101560bb85c70716016c01e80390626173402a827f057e2e24197833f16f62e3c09181530d4609949aa882f0f4a0d445c38609069d0996351851f0ae612dc5a18afb171a018c2bb85750a42148c1a58239057a17443bf8b8503da09948c9882f0f4a0d3c5c3835189d61af21a7c4dd008a3e5a132c34f06a2136426e83dd07060e141ef8a4d1496139c274849f0942225a02ac5c702ee0e2c019805b007a00e41328055171a2e2434982bf0d7e2d0a02ac0330626092419f80550ff61eec76682bf16a109960e5838a82ef171c1c5805b007a00e418982fd04ca1744310863503a2173401985750a4205dc15f82bd0efe196c5c68b8916861a4c35fc12b1d363b3232dc523057e15dc15e81ed09c2138c1248b5118123b3432d87b7226239f4022821d0bfa303231acb8104922fe20bbc34b0c6a0d6c1b08b7b02ee2e1231ac34b04920d6c1b08be7181205de1bd81768b9b17341248247162d1736580824d171109962e382fd0aee0e2c02d803d007215d42908523057e0af43bf81ed06e208e4031863504ca196c0e885cd1701099627084e304c20994869465b93ea27f41f189d88c6b2e141238b128b9b091c5874265841e138426f82652811171e01e80390b8e172e10784e109be195430585ee8b8f0e2c01e803909ba18842e3824d06860cec6098bf9050207441488e8113f213ac60645c7871600f401c85c7052e0a040e8834316360a4426e8e8113f213ac58a45c78ba200f401c820f09be138c2e3445b917a18d21c5c03d0072083c26f84e30716116c2e8862116ca093457f85c78086018c1138263004d116e01e80390716083c27084df08b62bfc1268b65067618145af85ef0502171613284ee88b7083c26f84e30086018c013860b26990e2e10784e109be2d541248b650c42074e32a8faa80b700f401c805b03a62d541c5823b08b50e2e02d822103a62d5413f838b16820c4c10b87f5103e3ae222dc2c116ad074e0e9838b807a0b1c01c433584761f2a0e9c03d00720cd414081d10716171c22d805b044200f401c8ecd0f6e39f4107904b0b8a074c3138b6f04922e9a2e2c31300aa17122e3c38b0502016c110803d00720c4c22d8ecd0f6e39f488485c585822dba22dc2c116890e2e01e803900b60884107838b047627921c5c28116863b343db879920962e241c4c243221d0cd602d8221007a00e419a838907160a4c5c0438b84de0c4c11d82170fe61fd4412881f1d722d2c197833f16922d4c0a99355069a0b145a74389866a00f401c829305822e7a19ac05b007a00e419a82c116de09fc277433580b6088401e8039041e0cd411d824307110cd61078335232a0e268258b88866b0c4c30b8335065e0cfc1c4919716850e26091861725fe20043fa924916f62e3c0a9838b058a2e1219acb81169609fc10b8edd25fd016e01e8039058a016a0a0c08302822fda02dc33b06860cc401e8039041e196c1c483130a42148c16382c106da116c140833517462d5c5ce8b45006607441bd805b1d990cd614085750aee0ea419a85c516ba0a441bd834d14e10cd65a78c09066a090c927910e8b8b07442e28b4906f60d3450145c583a200cc1408ecd0f721eec4268823078e3ae41bd824317cd116e5ee8bfd16be2fe45f98b4b173e054c1c5c34d0486443c74393548713138426f861b0c0a17ba19acbf316c23b3c5a742fd84fe0a045c04055a4ca08742fd8c12807b00f41978054844300d40198b54824717dc2f98b8e80ab0bf401ec05506262d74091803d17ba3b045f181d1006609d405480c3026e4c0c3db88591cfa2d7412a831304420cd4263847b091e2f947338beb1e5e2f9c2fa821d06862dea19ac25505ba0cd45f3904b04160a9c91143358f3239f4189833524ca2dea19ac64f09c2137c105860b0bde189c5ce8243221e0b3c5a442218c9e0b7427084df12de24141538221209617bc4b68be70c4e090c5ce403d806609d4054803d0715048e02a82750152048c5f4833516b9048e19882750152048c5aa8b8d066b00cc2e5412385ba030c12a81230626015422d832f054e09d426e83350712171411d8249048e2e7c5d58ba7160a074487789f909d62e922e2c275149d116e13a80a917d22e745bd912304763b82091c3890246015413a80a9062600cc22d8331066a0cbc5fd8b8117fa448c2fd914c88b709d40548be917ba448c4078e7d07170c4c19d833f16f60bfc5f5438980aa09d4054831316ba2d9c8918331066a203c5aa8b691cfa450a17fc5fb0439048e02a831305fe048c1bc88ae824707441898ec1006609d4054812317d22f8c89188130f763b341648b4885ff0ec402a8b5d05fb095416e80c306624df2091c4e109c60d6c188405b909e0f1a02ac31304ea01541bf80a904ae20444268ea880ab09d4054831302460e0402d803500aa2d7c5b0833f16d217ec10e87f30fea202c40f912316ce0b2c5ab823b1d75015602d803504ea02a4103831302a60bfc891880f102639f44148217043a092411d85c50b8e17ec17e879f069601541c5833f07110e2e5cf916917f10e26609916917550bfe02d8389006a))))) (q (q (q (ReplayFast.packedGroup 6 0x188493c4b4581fa1f1441147f7a3f61fdc9208e1e8fef1fdc1398d96968714649d94b4183fa07dc4eb4b2f8b163dd2364c59f0e461b243ab4b2b9656434413e828119792cae6768daf04fe387a594c01f233d2c6e2d3923c962b2c545e58b2f04f62ec258acb15176e0a045954b1584ea09cc59a4b13803a003c0794b0f807e03ca584c4dd27152c1e1238e2893bb26c44ee81f714512c1600b800b03192c0608d909c95ff101c2414afb8f0e0472538c59f0a0129b6138827f19a129ae6cb8df104f2337252accbd1b2e09d46c64a5380820612526c46720a9056e00b815b20711bce34486f325a5292e9d182cd03d527f63c389fc945f1e0c4c04a03803a433a4ffd0b7031927b64f689ef0f0627c24fec5331fc127e6465869c93eb0e9483783aa93e73bb42b58fa293c71ba40bb877893b317442ed909a93a716742a18f3693033f1c1de8f0892671e0c438492f87b63e02482c905146124467bb935a920b44444f248b1945e2782413c56b0ad20d8441348af832e06c244ad3571f361a6242ed0af044520a68af8829040207d4521484f99461fc441fc5290a362442417ce5f1ded20b662588eb1dc520a68af899f03ee260a413c35b075d20962fb824b188d1ffe13c827b17011fbe2e891848f9b09143ca439f815208f413c839e8f9749bc51d47b98d861aba3cac02b0ffd1dce2a1852e8ed7066c84b868e8abb15742af939509091cae8588c828db71b6c79e43838f120e0a389c2bf029d0e0663c8c61070231ca31ac7290e563ca484d45c78a7e429226cce411c6e0e046ff43dd835a053a1c1d35d20d905de2e381770c6a1ca4390872d0afa0f541c18795279e0f743b584d906960c2c71787131dda290a389c76b077a0bdc7178bdb0f0206dc2ca857d0e2607fc77689830ee628ec78187a5914e1e7e474873e8ee7131c2608a3d108e28fa26cc3dd0ed64f3c1c185c706e615f455481f31dda28da1eed3cf0f2a0e0c390872d07aa171c0bb8635077a0f741b98aa909b2180e0f98a3689b34b8c1b989410aa21ba4394872b0e421c4c2ba85690b62065c2978aab25ca11fc553863b0bde187c2198e4b154218cc52b43dd87060f742be860287bb171c0bb8635077a1cb4394834b06161c841ea879505ee2f7c71b8bdb279e06dc2ca85790e261e7c0f983dd1c5e328c4ab89551eca1dcc42288411c661fbc44a88e7262603dc24f8adf098212f425b8aef15922b5421384370d223ccc26c8f448f3f1cb4394830b1c6e290c3c48a4480b7016c6294795870615f42b492e90c064bb21c1c7950afa4f3c3cf8383137d1e7e9e787950b8e15f43cf44d98dd21c4c2b48ae70a8613643c0873e8f3f1fc40fe900115511e561a583768ebb42dc0c4473d82da059c4e44735801a3ef235fd11503f61af60f889b68cb70954061827925564df231dc54309b118d62e386350e5a15a497481f3157118d639685690c6a4ba455c44d989b21b4438846358b8e07f4396857d14722704301c3f71dd918062628a0c8b8f171c4d78603142e18042e389af140205dc3968a09076e1c841ea856906e6281417b8e370f123e8c50a46018b8e26bc50081770e5a282439083d50afa1dac30183730c01180e396872906e60c2a300ca051c5e3bb44ed45cba42a4df22e3c56925d2068c2be87f120020dda273c16b14250e0e80087f082ef05dc3908a1882ef139c1fb84e702ee0e0a273c3830e4215a42738af11f461c84273878f15e113a60f889a289cf1c8426fc1f3148d136630186011e6d0e2e0f78a4687070e0c39089ce870b07cc578438383fa1c849e78af08677049c62942fd86e61fc2149ccad09dd016e02d8dd684433df40d842178b2a06dc7c1873c82ef15f4776414198d2091470c405b849635da02ac4e326e500f61f5901a80670c4c02a80330442050401e82170fea207c75d403d8066016c5c6817717121a4c5aa8055007a00e417e8293170207444f642fd8282015452741778066016c5aa814100aa00f401c81770c422dbc17e8b8103a21c2c5c685750a421ddc5ca89f10d2a1d7499c8b8505862d0a17ec293149d0506019822100aa016c01e803904de09fc17e8b55171a0cec1c18141170d0e0e0bb862116de13748778b01026a4a1c02c8801100a209c3d78083087a45f4197800d067e2dec90d93c3171d05062ff8655171a1374338874f0ea62e545c7869502810cee019805b04fe01545c68b89066b1a4c532414189d629b2091c48f250500ce19d812300aa016c01e803900660a4452740338a3e148413782811d022d7c5fd8bf90c16172c5fb80330d26089c3168043057e2c3c5a581350c75048e091803d00723acc19d85750aca4602091c03d0072436423d8eb30b96188464f805500b613743a7874b02462e7c5878b5f17f62ff409a802b250e0164400880510ae1ebc7338140824700f401c829100aa0a045274055807a00e409182650246015411d803d00720cd45c0834f852613ba19ac055066a08ec02d8b8d0aea15941d8870b0e0a2e545c787570d2a1cd457a42978e0a1d5a091c28104de0154120823b007a00e426e81d304422d5419a8b0105fa0cbc19f8b7b171e43bc2ff8655170e048c96e87330ce1074e862829680ab01540e9834f05020cec5cf4351826e037a1a7c1d3007a00e4132c29109dd074e02a803d007215d426e856516de) (ReplayFast.packedGroup 6 0x24fc1ea8373139e26f44e885c71392062427390770e06358a2e3c37307e2473484480f70242171c4e34bafa2621b7a49fc373136d1b7e8a191252252065c19588330dbe24fc1ed92ef02423f845d78a8707be2a225d7cbaf20fe2a9c55293dd209d2ebe55b8ab50d7240ec4738efe927f24fc5498a8720262a242158fe0927f24fc54f9025154d24fe809907f11f22adc47488458d723bfa36fc845032e165c36f91eb07b64bbc5d98bae908b250c49f907f127520ce55e915115311b7e7f088330b2a065c2cb91eb09ba152c2d68a9f036e1b7c3ee88cb11ce3bfc83686b115463b8c26484c50976058c4c88aa1154a075433f8a57026e37ba36fc941127e3c7c81d8f23154a1b7c090903d0a5e079421c8f5290671c542ca879f20250cae1ea8a9b15f22abc55f82f7108a2bb482788ed10660caa422caaf15362afc17b81b7247e16544b28963032e165c8f58baf07b63e047b286b1108a210477187e511ce058c3988eaf20da07546918adb025213244d25151a0fe2ab277fc5951dfd450e8a89142a2ab1a3c25882d0a2a33f3c51a8a37148e292438a91510aba290482985351476291448c88f3897e28fa2aec7150b2a291448c8a3f098612ec4c18a3d01a2157439f88f303aa23c40b18875249646828a8c7150b2a1e7e3cf88f8a29b04a40ea5143937e273c4de89d1136e165438a83eb1376422407b8121138e171c4e486b91dfe239c78f89191399171e2ca85970b8e1ac44e68eff2012239a812d053209e141c81288e6a2630dcc78589b6a25328dc51c8a4920fe28d27f0ca971fc22aea892c9c1137a26fc83f89d0a22f08ec6d7511183420fd437a9154a2130f3c93450ef82fa252286fcc69024e346201ec1bf0079434e86f927681d7007c07550d189ba48748ee852ea19f1c549b050c584ea0e3a857c80f04b538ce7198fa2a13703dc4dd4fe990fa27da788cfe9244112ae38e8f1082e715cc255403b807605ca84cc14520f94036291900c875f1cb41d74825805e20923dcc6e70f7126d609e89b4a12f0a6c74c4fbb8b1e3eea84ac5f7249141c62a29070a117012c9e0442b8f06500a1fec3fd08553f5e9428fd691e716444794deb8f0e37aa31bc2450c6d421e0d793ca8caf149c32b4f1187be3c42255c567095505ce2fc8172920f14e44834f71841e4dea035c53700d53bee6ae81cb19cd104672f9260868b3bec1a28410986f04ac61b433f87ee18d219ec10f20864e5a0c1c33d067d047e0c1811e867f0cfc7714bbd8dea1202201c4af0a5d08860cb8a7d04410d5e372871d1072210478f8357071e421c3b344018802100c5de46358c6a3dc2843c22d04aa4aba841c791216d20ae3c786e90a9243b44154f0984c23c22838c17f023d3cce1d290710755240e8e0882d9d0e4b4a31dd06f21e21b343c88fb91206166c2d986ed06e206846b8863b1e66112c4164f338d9a1064799506f8f224162799d06f1e6541ee3778e868e6305e40bf811a88e31bac7a3873108e13a5626e92731d294166366859f09ba16cc0df872720b21d5c1e78e93118141be3928f510d9a150c26e90a5254605547e48f470c3a1c4282cc5b3037e1c9c9ce504d9d8e0dda821c20d041e0b4281cce930ce1409678f8f22a03f19fc9cd501b83364262801c33d115d3fae2d390249fc715dc0f64fe1a0fe2aaa7dec1b303c93eae0df83eb20b13e6e0908f149f2f3f8c7d84f8387e24cea5f0cbe109e13b9643b8ee49eeb065c53e81e50ad606ec3ab8f7d053a053a799c5a10cda0f4c3ab4f298cd6445a784d27b23e93c0653f830c9dc30fdc76e908903362c0276ec3f70902048429681ea9d9f2d2470f4c499892198c7b64ec187ee0b6275dc3f705ad0ebe1f781bf075d3ab601f8ca101d93aa600b819520713a763748feb0fe13a6e82f92fa9d0f1a340cd8f289cf73d1480b432b82da1ae41954e338ad60792717c54d0e2137be319869e8177168c05d4d439e321fc264fc8e70e7d306634692d2981b042403848f787de4242253c69d1196233443b88e911ee129a605c4cb158d244648888f89813002c9c64bfb8dd22fe687691a697e747b42694beb8af215ec1d44be9896e2f9e2b385790ead2f9606a848497c70ef41c14bdf8dca155a3a1d36124b61d0a5e1c8e726c12ec633f8fe697572eac1b98bb0975f422408d81ea97572f045d88baf154e2eac0ff899d27de2bb483f837515252eae9738f4f17552f060f98a40977f02543214baf94262ebc55b447381c611cc0e18107258d2ebe5d781f327be29025dec4b703352eee237868d20064b4a5dcc63328192ed6374877e81cf038c0734bb38242066a5d8c1fd13912ebe4e481fd14252eae575878915d12e9e38a86e503260f8c78e88f911f623a441e8739210e1cfa2abcff90aae1e8a5d2c67f0e2a1644233924d10da239c9224ba387c250725cfc53d00fa245a457c54b115d2e76821840e874716cc186830925961ab41d1473d8422082c14544e78e7a139c4d74b9b95122a641de8a00971f320c6d7824b1c952e1e534878514c52e1658990ba96e715ac1d64b6f96ae38741388dfc864b34cc1928d9496cf137485092a096cb45a45b0c00b002a03ca5acc0590c2e420a5abc27704fa0c846a14b538e4e0eb25a8cdef19b209ec70c4b4f84ea0a046fc4b49969237fc1408cd0969309d41398cec968f)) (q (ReplayFast.packedGroup 6 0x1cd440c832b03460214137863b031213742cf90f10d9a150c739804f214e4bd45be87450c12125a31dc0850656206439a81670f2209bc85e863a8b8f07bc5224497892e171a39ac8330e6a206419581a3152a42dc0c490e5152520ce042832b0346206439a875d82ce358c3ae81671ac609bc53182150fc325ac6d747358656021440c87350f2518ee31d8d368e6b1cd41378d568e6b348c7c0826f0cea1cd426487e08e6b20cc7a993a10346434439a826f0ebe3f6c8128af513460b8c06782f319a540960fd9024a1a31c0c771483390663e063af90d109923e044d2910983e22922868cf5309923e060fd89a31db22672419d0d1224a442441981fb1f021d7a892d0d10fc207bc26584c9148e29142618a3b17be28fa884c1bf04de165c26e85ad0ebe106481c50d19ea62fc27f0d27320713b6638a806a908b09046c048198656068c042826f07a6211440c8ed89fab035456a4ed99e161fc25f8c1ef1491211676c832a903309bc78c83d88fc307bc894455d82c642e2195c55d065602144e58a95108a2b547f08819148606d45f88ae702da42e43ee87e11e3e3c345f68ac906e62aa41f186e50eca13047ea4def842a0b841434bf195aa06d46f78af11ea2058c85c87dd0fc63c7c4398baf21e2101406a859317e23c7240cc819152937be2c9871526c2239c78f8def14862e9c5d74defa7da4e841ed9013155121162ae8085065621145218fe1098e2b2425e8aef15be19fc9a188cb14c60b846f74fe18aba21146514fd595be19fc57748458aba272c54a832b10330dcc554907f27be2ae231dc21514c5157619580850aba3c64137863b0ce91d7e13786748c7713248cf863b03e2268c2ca8ba706e6264231dd1851531157619580850c763c642ae8819146a291c520871520a62114283853511ce28ec78f875f148a19fc479455da1062064523871526c2239c78f855d17870dcc51b481984de0dcc6ab826f103212ec33a4819832e20647e78833247e3f843a1867f22622a4455281b7095520664d1899b13421c5481d8bc28c7709bc4db89bd0c76272478c89cf20a614d47ea89c28c7718ec4e789cd103225a426484c320df27145d289c690331c549b088ef1032033c1719295050d18ee837863b22493ce6565840715ad3a1606780d513312ece6d58ce904f237ea2e3ce930ce50cae042832b15e63c6413781f11aae2692195caf3149227447e7837313a2292478c832a810b171c0f780848caf098c16b917905a1021604285c709de272c1b9915f0cae2bbc54a8ae715e62aa43368ad514c6075c0b68ca30dca0f8c2c781b505e22ecc564809509822b7c8e880f72686053c3ee928097671b941f1934717da18cc789840715be495403981131e71195e8af8af3152a075c6518bb31ea205fc0bc90f10b3e15444ab89550e4e19b43348663207e3d1c04a8a6310060bc488491e10cae3a1458690d0a2bf2bcc54a8af122be2eba042cf190109104626e8410a33f07c44b440858b8e02144de8a99153646168c28373150d461638a85950f3e3dca042c08506e646144e789cd03e225a426584c90986270c4e288e3138d46161b989d0810b02140f8918522be264455584c90996130c5518aa1232f238c552408595f2465c5348af703e2269426484cb09862b6c85b8acf15ca2bb431986b90109465e4e88af90e0607c44d284cb09922b6c567919715da05b4438855b20a9465e2648597277a3b8c8cac04f207d461655689a315ea132426584c315b22b349a38ae2a30305b45f6517d8cfe41e28afc595174d45460f8899098173c6454a45c79816171c0d18f19148645449d08376a2a3171c6058f19261501de03b898500fa265a03bc07900ee296a8a1c1fb134144c680a8ab4a25307ec4c150e582d2358a7f9cf1f1231302e2e38c0b14862a5457981fb133e3fcc83f8a3315713fce9d08aa8993f12f456f4c0b981628d45238a490e2a01ac52081fb1306327c51e8a45174a35c62618a3e993f07ec26489829817302c54c8a9b0b2a1c540fd898f098613245488a8f152e19fc9268c9e8aaf14f43728556981735c46058aeb03f6268c26184c915c62b647c384cb1599302e7a9871500d607ec4ce84c309922b745698ae911c6302a6b8cf531ae23fcc0fd93a113453fce55681910dca07ec4d184c30992132c5718ad915ea2b3429e90e49ae33d4c7f981a10dda07ec81291291ae2132c8fb8999174a266a6b8c1a10dda35c489884af239944c69d084d0a2534e844d05025898a13244d081a1132e12ec4cd903b10c22e7c4c24ff39ea607ec7c08ff3204a132c4cc8ba5097e266a812d025132e2b0c2618ba51589409638a8595204a130c4c8907f132a1cfc4738f1f202641de1ed904f82424242812c4d117be2a9483f8a3315692f7e29e87150cfe238c2148bdf15453fce7f08a3313413e0638a84c9132226847b2c6e5098a265c29e84bb1336155e33f84290aad3d4e57c8f5315da3fcc35c8f0d11da1cea7a9cf5303f64e844d24f538b2e2be42ca854903462abc0fd89a5098613245728adb14660f5455f81b705ee211c5ed9315214d348e0fd898e8b8f171c78c89cb09de290c5d78af3152a41fc9ac8ab8927f41fc4c845c78b8e24fc6914eff8e2e1d02691ca9513962bcc5d9cab920fe2ebe1b98aa8927f171c52186dfa7be272a2e3c6df175e) (q (ReplayFast.packedGroup 6 0x37fc4bc80d70f6e39f487f823d1bba1884806870120bd25e6092812709a634b425882b324b525de1598d2c924b02941c4805d266d248e6d785fd006e086484a821d0476392c6ee914b06b61c147a548bf99da00dc70f80c50b6a36bc59588bf0ff61eec76690f31a5922fe10c909504764934725472b8c363f72175c24d026a0bac6ff802b088217d48908b59117e37743d79311057e34b235ac14d09ad18c605480a523ba37fa20fc5b509ad095e3048ffc818b031450a40ed8c1217fc8c240c5818a095c0768e1f0e56300c60386750b361c9c3ab84ef0c0e19cc749865503862c3c5a440c584ae031420f814919d9107e12b80ed018a04944bb872a84af03142658c8301da1cac6018c0704ae33b420f86750b361c9c3ab84ef2542181c02484d18ce619543fb441f818a03b470f90b7083e391409f8d2d0e560de4137921d1bfe2e444078e7d054636bc123905a84af03b439580c304ae19d42cd87270eae13bc3038e891d9d095e641802b018a049412b872a81db031439580ed0cea166c393875709de181c8d68dff212e36bc13c814b19d903b617880c5818a387c268897b0c6233b4491863119da031470f84d112f6320c0978d2d015e03b40248daf048e27aa318c0c51c3e134409b897a89a3031426880f10d6a18c2069c0d31445134635a826f09a2031470f872b06f225e490e8dff13f633b485882a31a5a36bc5c8880f1cfa11642308e45124a392a4fdc4d10d6a1cac062897692f3031439589771d5a33b24bbc2610186095c15380372479249612482188d6b031470f84d10d6a33b4491d0b11e491ad606281371c3d13460628e1f190613440788ced026a18c64b78ecf21b22caa268cc830c6233b4268843d04de031470f872b06f21ad41308dff054636bc123802f124634b48598e45043246243f9800310163b2a491d36523222e42268c26f0e560de4268849d0d6a25e44bb82611bfe248c69680af216603b47228047080e40ac4ce492380ae2e44055934e8d6b031409c8e1e8c63031470f8c83026a1cac015825784de0de41308dff0152095c74780d68b7f04a4696425da05a33b2066c29b171d03163958379180616fc5168923144224944bd89fb09a609bc26b843d13d63af422c846108be391472585f50c620a3414f829b1bfe33b46d780c5019a08fc6ee82b51c9a192412e880f1cfa216433b9265081a0c4c35a84e51c9e1bec27e81ab1dfa06249984ebd93d6320c14f829b19da36bc093823d1a5a26b61598ddc8b7f1cac2df867501e2166c393875719da13bc30391ad1bfe09e484b8dae8b7f1cac1bc826f051a0a7c14d8dff19da36bc10380a9006a3af464185bf0ad215ac2cd859721460eb490187a105620adc1f28e451bba34b41fd85fd04ae017440787971cfa054410e8313061916fe2df89ac9d7b26b414f8ced053636bc01a828d1bfe02a4137872b06f2095c40788131cfa1eec41291fb1c9634b422b82b31c8a377411e8218935b0a6c3958ebd2496320c9278fa31359496e726839f1bb9493e6418daf171e08f4926c5ff1eb237724d6c96d135a01e44f34ebd853636bc1468dff04de166c85192110562377415c82b71c9a34b432486191e5a3af411f8e4aa4973e8c04f52498c424034922c7010a5d49063dd813301ad48f687d8e44a4531c0471a521d84c21caa8fdc0a5024e035a8fac2cd1bb9477e3108fdca3bb0ab469651c795aa2b9c2038ac8a383267c57782e514c5449657983e3155140b60998c829e4b04c46964c59807e4832395cc59142a44943954e33a54e286a664c6490f82203412d877b84de0bca395c77b1c3e3324395897c99931dec70f8cc91c66048426885bf1e4a40b4720919f9412286c1ef8a04a05b048426882cf059239346ee86931c9611846418139048225b2792c56b0ad20fdc8164e339c3e34b409889748ef71dec50b4cc987e2473479281210b7e13423bdc2dd1c6613442a385bf1e0e15a43bd8a0f143628449808a188ef70fdc66482bb0ef538ce09084bf1a5a350c7198974a30b4cbc725502d9fee1de2719c12d0252320c9c78cec9a87065c7194c59a05a31646a1515f9d0e0ae4243515184f233b2894c2b51bb931668168c59142943964ba80f9142127ee4fd8a2112f603c40698ceca05b276c894902d0aa22fea816d12921ca40b48af50e5a2a2449450c8a17141e42dc8728974a2bf39041b983f8a1cb286c8729137097e28425fcc6e926562fe28a8c6e90a922fe2894c7f1214e449626590b721cb283c5098a0d080e48c472250d18b224b3203bc07712d1429e4ed9049914225d2395c131026e04e4696872b19d9409674791229f0317542f18670929f253c90d4f538b26165456c4d578e2a21c2691c5950f3f1e7c7e347a3898613245718ad9092f119c33f849688d71c7458d88f9174510be29b816909b606dc2d48fc70f4623e4214842f0fbe18f444881d51f7611ac01b904892234e844884aa7956a44c4926491195a62604553483382d2136c0db859520da239c47888930fca3e940ea847d1f751d768a88a368d7b3f1c1ef89108c7728e40f88994885710ac7e344978b52224443c88f926c6128a195c6bd12d1021619581a3092e02143ae863b03111d76042849710320cac6b18169152618ee85b8a94810b021440c84970656068c3ae44978e6a125c3c88a94892f) (ReplayFast.packedGroup 6 0x33b416e80c50b6a053435a84d308a20e1c33a845b12fa25bc13c8dff055a46b43038939133a469445588d10d3a19e45f4445b81de36bc07682a719da116c13c8dff055a16fa22dc38701da03142da80ef0d6a116472284511d06392c0a684d3054e33b4318845b213216fa22dc6751c9a116c25b93290ace15e407a867288b70ab45118dfe870f03b406285b501de1ad422c8e451d06392c1538ced006a18c4137828d1bfe28847268a231a5a398440987bb22790a9e14f814701e103be07680ef0086182c1138583087a03b407790fb1c8a116c67682a71c9617d470f80c50b6a09bc14883868b0703b407780430c16089c07680ef08b633b41538e4b0086387c06285b50522133426b849d024a050c69689251bba46741ba92d088b70a8c0a480f0854f03bc076918f054633b486d8e45006e03142da93d508c2049422d425d86e645a2077cdaf1c3e03b406285b501de33b4595803504ba10f42308e4b0bee28b212ec0c501da03bc9da88bf1c8903b615380ed0cbe33b4305829b190603142da92090fde19cc328841f1c96160c21e85f3211e097409287cd1bba089c005804d129208e49d087f08be7403c7b48e7284bb0a9c076860b0536401406285b509a619cc32991ed0b0610f490487ef083e392c32f8ced190609743e689ac84bb03b432f825c8b070a9c076860b053648243f7841f1c9619cc329865f19da401464180c50b6a300c6038e8d099a135c9978125028a1f3425b8ddd0a3214a471a83712179107e3998fdd1eaa089c740843d06261b3c0268e451c9e1b046b140ed990636bc01782a705da33b4076843d172239142fe897904de09e432590691bfe181c2ff82ad1c9e392c5c78d2d26221eac3d887f5113a4d2c9a983131e96358c31c8a8506b6185c6ee40ed854e0bb46768631190636bc01780c50b6a135c9278125028a34b402b841f1c96134413c8dff235a03b44f344d1805e44d4412441f818a16d426b81451a5a133424e812505da33b431885ff235a37fc13c80fd1262035a176c14b053e03c2153cc831c3e107c676813500560a9c268843d05da392c12690d91bfe3b3c05480d70f6e1eb445e80010bea17cc0d28e451c9e13dc6b142ed887a33b470f80c50c5e115c86c8e451bfe3b3c05480d70f6e1ecc3dd88591016208c87c91230b8610348d288ab11a21a6417644d19906387c20f8ced026a00ac153860b1d1a391422d8e4b265e17d445e87b709a2401472682eb8d260baa268c26f0522035c0548dfe88b733b486c8dff1d9e02a406b87b31016448c7978e4c883f197c153cc83083e116c15344699c9617ec3828e4e88b710f40928e1f1b5e091c017846919da2cac4f58e4508ae392c2fb9095117a1fec3db845a88d3387c6d78247005e04fc69693650f521eac3d88e970fea22742348e4b0bee20941c491211d961fda234ce1f1b5e091c8458ebd1c8a09bc10c42a7883e04946418e1f1b5e091c01780c50b6a11a46768b2b054e392c84a87fb0f761ebc06b800300fe020c99781a50c1223ac6b142a7818a16d420f8469165633b46418e1f1b5e091c01784cd09a243f410c85fb1c8a393c9188a4f054e1954366938289a3049406287fb0f761ebc8fd80d71a5a000c0888b4100fd11a60928c8304ae04fc69684691d9a392a234c05704ae391470f8daf048e3af4266826f052a127410c8dff0fe602ac8c1441f9906387c6d78247083e33b409a896c883f320c06280f104de107c21e8daf1c3e16d42348e4b09a2209220fc41f0189133e137822681df36bc70f803f018616d40a493d51c96092445d920101de37fc3fb80a3099e393480284d70c1210f42c148bb8b6a05249ea8e4b0492030c13782951bfe133c726907d09ae34b421e84590156160e722905b253e26ac3f98583234a202c453825b10de193424244cfa7aa392c2fb8249099e10f422c91211c8a22ec3fa905a899f4f5472586930492133c9da849d1c8a39a492f905a9e4b35cc08e4ecd9b5e17dc64180571c3e091c0178e45265e4d948c487a90f621fdc74b889d07124484765cddd0582393275ecdaf1c3e17fc8458673200a391432a8e4d0bfa37fc3fb914f220113462fb8247005e1fec3fe87af113a4d948908d2d20fa3932234cdaf1c3e17fc234826f09a111a68458e450bfa16d426b843d048e00bc06190ff253e26ac3f987fb0b06469474b880b0f5e229c9b2886f1a5a121483e84691c9a448c9438dff057e3772744c3690a5d3a0e23086b491734eec04d845108be22e2602c03f029245da600cdaf1906300c6038b8f047a377426984d70c421c3c806843124892e466d78ced190600ac304864b12f2115c2fb8e4a8c9736bc13c91ad1bfd116e3d780d70006020a1c3cdff01520e1c696814320fa393434986152246116c40743878bea02a44fd847d0b0a00dc6008c051d9a1edc3d9879910b2202c1c4840d04b6448c5c88ddd234a192c72688a50596224c1c38e40961f182c14d918c945b425412487fb0ffa1eec44e8ecd224234b4726814320f9288e511823f1359288e32491070431288684c82b51a5a377411f889f0fe608624fdc0371d06102a45ec24d117a1eb4890808326ca393402c91f51a5927ae6768e1f026a00dc6d78b2b048e08648c487fb000644ba4bcc63112f2392c41292410ff525e631880c50b6a300c60385ff235a)))) (q (q (ReplayFast.packedGroup 6 0x20406c84091e1d1c7e57784ef25821c1437185a10eae15f469a8a168dc72b5c06a8a1683b3256c4ac8af70d0222e495a83f7118a2aac55d8a450cee1b8c0c9871f03b2225a87cc23d18c2196c61350f38bfe12f42609186a1bf0bcc4d0890d133e1e2496c8c491345436e0f780fa9043208473e9100a167002c990415182a2363c634824b1c3142661b982389d6b4e8417e4b4786e22d1a73fc00d220927ee8829400825704ac4fd489f913e3ad2147c0b3051e39fa84ac1fd139904b609693fe9a6b07cc0fe8a4519b62732445c1fd12d1107e4458c68825b107c0968d188207127469a81029dd310f426b48df9dd24c3a030c06111bd222e0998cd281371c0438793bb1116026a0a0c1410486090463e406580ca23aa845c9a300f62b32510c0df1442363a5c8cb91193204b4613505b896e13525f4cbe91981078e0f187f0a0a307cc52247798dd2405c15c8778a05b3ea40f287f0a057053402d502586ea1fc2805c77d24c539a673489589ffb0fdc6514fed9da63bbc766cecd14c93bbe80c82b915053b4e5328a630f0e29a2766ca630f12299a765d2631d7b0ad4756c2b10ef939ce26b863f201539a64aa878912bd38de0d586fb09f937666ec8dab047a31fa378c6f106ed360e684823d1a1d2d065a08c7e97eb349c11f8d0897d332cc11f8ce6970f2e1c5334b91825204cc6194b8f824e310a527c55106ed016e527805a93b322e415889d90471293e527823f048a310a5a0cc611cc230ca527cda918fa08f46eb477389ba1dca516c2c50c69288e4e68783139d288611e8c6893f7437c66949eb942e279e50a89ad8f0e286a4beca190f1228524bcc3310ddd25de50c896f94361e0c50b496d86621aba49cc015001a0272498c9310476090c6d449319aee09246eb49258bba4e1a491c9a50f06268a475c5b3273d22fe8ac8bf4917b3cac0f648bb8086451245cc3f3240d1ec60198b328c97376c6ea84eb1a8104ae3258c27025630ca325c12f026a326231cc4611d59026e04d809f0aa24dba2fec24d0482375a2f9c5190e2116fe5fe8bf709d62d7a246c80b2691107e09c93fc881f1884387922886a3018c01f8149117105460a88c43049a36a20a8c249048e31f206fd3fb048e08ec62940c9887a1082062c0c5091e031423d80df0192054414d8b0f1906182c327867106a2392c32f8ced0c62391499785f50266440a1a8c61b083d054606480df1b5e05440b28c83056a377411f8e4b08c23cba10ec2790b7d080e01f8147277505966d7823d225105466d780c901be031423d848f092a391467682af1bfe09e42df8d830431037621e86428193037c062847b01922c3c64180dd1c9605446ee92f702c9054606e8e4b01be03245878c830536031423d865f1d0233b4722932f0c6217d4881812712ed037606f80c90c160a6c72680c508f63d541138e81009a39146b183fb01ba37fc103864902a2377430c90970662393c71b85f90919054606480df0536182c113800b1eaa0dc48b440dd8192037c14d860b044e00340628eb32436168439390970ead032606f80c51b5e03240a88d2d055a03720a8cdaf02a2392c1018ddd047e393406f80c508f6447c40087b5092a33b431880351ddd080e6d780c9018a0d4406e4151819236bc06280dd018a037c6d780c902a23774726847b055a34b402e820319da18c401a812901b21edc3d987990f7e447c07e823d093a320c0a684610e1e35b2101c4950189054615480dd9bfe09e424a8cec819336bc0648dff1c9a192406f80c508f6125467686310be5032606f8daf018a11ec1568d2d0c720aa46ee805d019233b4318803501ba1edc0a88165891e39120a8c8591cfa080c1fd85fd081e1e5c10e84e502a20594189935f1ac518e66d7863901be320c527823d0552377231cce4d01be031423d826f053e0a346768dff0c6219242f9d3750b7d172613793be8b7f00d4769448d9cce1a8c82843518552037a135c49b091a2a041ce826b136a0b62135c5ff041e018c8a582bf007e2a04761826a81bf037c1a8860b0086133c1a8860b01be010c062849519da123c72280371c3e11ec2df8e4d0c9e116c72585f50b9237fc05480dd13f61edc21e87990be637741c48d2d028612c47f693d909a917ce021820b00c6189c04d82cb097a1daa2e4c0df06a2160e30580430b0516fe1a8860b01be010c062849519da123c722803708f611a46ff85838522089a234c0a9204a03721a8c0c5092a2cac676848f1c8a00dc06f8e1f08f6248c3fd87bb06a1116e230872a870f459460242eb887a026a076c1ad2199037e70f8c8301da037c137860b0416031423d848f092a39146768b49006204d432a82eb1c9a0b1c6968057014a03643db87b310b21efc9758e4b0c3603f424e82c50ed50bae062849519da123c722849305d6392c32a8f3b054f182c7aa934d1f42486a06fc0ed1906037c70f40ef85961daa06fc0c508f6123c24a8e4519da00c409a80df0f6e1ecc3dd879910b2202c41192eb1c960a9c6ee805904824a1c72680ef1bfe43e42e4822e854f1254676848f1c8a082c23d86211e5a10f425c840b0336170c2fc90f91c9e37fc32a8f2721a903be09a82c11bba090417340ed9906387c062847b1b5e00bc123849519da2cac09a80df0f6e39f484a846921fd031607680ef161e36bc07680ef054e) (ReplayFast.packedGroup 6 0x10c113820b0c9e498c36783750cda0cc424f84c1013a006c7a3868b0b073f243578e62893f066c2668f471c5d0e1e22d80130c9e186c79784c10d1d04b6096838688b70764009864f24c63b4c22d8363018e082c30580430586089c33686cf06ea4cac388809700363d1a22dc29703b2004c24f865f08b604aa24fc0130c9e186c3478f2f09723b4c0ec93d501bd076600982bb03b1107e63082791885076620f801324c60764305829b200a42f42d082b90d9e0dd43ab857d03d21fc20ecc49f03b113e66fc82791b51076676982f3052e0a7c14d81d8883f004c32785ff0c363cbc15d868f0972401414f82f1052e3a0c5c841d983b204a45f442c386c6031c153c043045103e62a186c50e21004e07c80130efa0b0c15380f9202e05dc7609024854f004c07c82ab0ef903e607c82a700263b4c1b18583018d0a9e93182a700260a3407c865b083e127e8158ed2883f083c156840121b2425c2f942a780260a341794297a5b2267a135cf8f0fe1026e20f809b0d01050600a905681f3004c07c81411d6616847598291054d050607c90d9002503e613580f924c6050433685ff08c213340a186430c3e12dc2b38579052d09ae07c9263028219b49ea4141a4c603e42ff80130caa13bc33981410b42177c31f8ed309f22e8424f826b04fe17f42a881ab0c3917f65d08939243612240a1839d05b109ae5d0820f150202cc1358a3309c62c6227cd1c901f1127e04f8ca10356486c7c78ca284ff2e045e4827f166503e607c80df1da50ffe2f485608283498c32a820f0ce6196c2b08e6481f3004c1078655051a17fc338865b055a10042f7861f1e8e3bc42d082f305561c1438787570e4e5044136800d1fa61fc41ba837303524c9414592ec813704dc20f403b8d0a1ec2009c0f9002600ec0a082d524c6459416f814301350b7e3748299808627ea04dd3cd0b62010c04d41e384024c3a0a0c03b002603e430582d524c60b4c9e686e9202e469c0a0829924c616c4387817706ea131c32181e30c39050601d9263202e004c0a04299818e3b320a0c2d324c605dc1ba83f7105100ee00980f90076050416a9165040b010c305820b044e4854882866306ea5004906809d07fe3d1a0a0c03b2032004c76980c7828217f46e5403b80260b54063814320323b4c01d866d01f20a8c009860b245e1c147a8900f040a4b9c5734205a3b21a0c32582411876072c4f540c780260b5407c80c700864c641ba920c818f00ec331866d01f2182c91787050e023d4480780c70bba138439186430f721d5c198856320be0d741bb81971945031e10580c71ce646aa063c20b12ba39cc2f7403b81f2463c00982d501f2182c32f82271d0242f402690f10d9e0dd431682df083e47644ce401381f2205493180f90076197c14d88150cb613bc587860b0416089c85e8ed300261b3c27c85f3093e1b8a01dc0f905361ffc7aa83750c5a03e414d88151eaa0dd44f5916d01f20a6c3058227009a0a647aa86cf102a1ffc587865b1d02004c878871f13d60cc41898733024a13bc105803b093e072c0638e651a8235146af8c3b1aa635846ad8d030c26081432480590d4617e41fd80fb0f8a226a24fc4ef093e27ac3c38fd48077309c6728ca519d6337c0d2803a8e3f2bbc973871f0d05205614d860b0b624f3480c90170ad215f481c47ff81f20a6c17947b59f921ee23d8ce1b0d2238623d6c7b117911a1634a86971c8d17f60a085fd18a51a0e6528ce509d633aa340c139184d18b608787f08be719843338e651e8e17cc31645b980721ffc59940f597e616e42b3857901e9196e3618ebe8b7319cc3298bf281d703ac73280f08b6f12545fc438793120e1c4c345259b52339c13c8df8881336946fa827919c50e1e3c3898a85db125417640f981f23b3480c8ed281f303e49be80df070e0d8a1b2c363180a037a1b1c9311b96432470c40df9442037c6e5433b8cd23122101c6cb1f6903e607c82b7028a402c179866d09a6048465141d997ea343a07cc2db1fda03e46878d131a5234246c18649047e30cc69387010bfe14945a58b4d0e1e1c142978d2b040606ac1b185fb19320ddc13c80a9006a0c4c8a940f981f2016c0a6840105e60a7c5f4812905e6437c4d0899f0cd2040e3c489a281f3076409282f3053e03e40948ce881f3076409282f30bfe102414f833b01f208f40938cb281f30a7c19d861900ba0d94137812505b631845a080ab1992205442885b7020604942698adf0cda03e493183f7148516de09287890f0e1a1424e80f909a619b493183f7148d0d9614f81250bfe0d94204c5251d061184244905a86cb049419d8365171e32ca19dc33b19810d96577826f0c3208f46308b410c92205442886810d061d6424e917b258107662ff840121be07646ec8dab1bf6051c32d8ce883b310042ff90df05e243cc16d8b392392052c20490f91966310c0ec836515be19fc5798eef0cea19c426384a18bb63cb21b2c70f05e217fc3c383651dde39a433885db1cf50d9696089630e0a3afc24f85a1098e39943ab8acf0c3e15f4393836500fa0fe49f089d0893f13bc56d80d513d5076657084a1093e0762204cdc71aee196c66041d995de16dc2dc85a50bfe18bc200805d0c3243e45bf8cb31886361401580a50c921c7c3ac83f70d02076452288c5118607cc0fb87ad0f6a)) (q (ReplayFast.packedGroup 6 0x1fa095ceb7045d03ae1378c8319da2cac9888e81265d031e21e812f0482004c22b809b1c8a1ea43d587af00623a5c42b882325fe0b9c2e0826f081611ec79a409b887a115c9b280311c8900ee6ff8b49113d004e009803b0566026c009803b057e031c9be813d18b20dcc09e8c59041a49ac8868728818f004c01d82c9059a402c04d8043242a004c01d8069168e081204dc01300760b3406388b924c6031c376801300760b3445c82350136197c1068ed302a22c442ff86430a9a04ac1ad83670e0a47942c187b501d504ae04d813f0075031e04d865f002600ec1648069041a49e48b485d10bbe054431a8ed2813700ec04d8013059a22e415f937d046a498c3058013041a031c2f485e50ac1031e3058013041a0d6c1b887b51cc642f204dc03b00260afc9be860b0592083493c85df0c6a498c01d8013057e4df4305820d059249e42ef86350136004c01d806922d20afc9be9279021e044c8128377217a200c2a8866d265a133204dc09b052d00ee01d8013056a0834095840100c627640639262825b0a7c17940c78076004c09580c7044e0bcc33686690cc6083415a84011e8e1ad49958bf309a63e6438885731c6e08d47e0412b807604ac14f822705e504ae009803b056a0ac4113877d17220a5a07ac3671d1100ee009822701ea04ac01d90c7092a0d442b98bf28077004c11380c701ea04b4095803b26fa0af44a681ab03d6328a096c8bb00860dd490a412b80c60b048bc8373131a22ec9be40f5825a031c11380f520320a5c769812b0cbe0542096c0c7044e080c32f8151046e07640964237844e16dc5c3420380260b04327822702564df430580ef052d040e73180ea81eb089c93181030b6e04aa063c5ff00261884113820d0c86153407a82b508020bcc7658663018e398c7a3820309c20d6c14c40f5802618842ff8643044e083411b84011cf6498c14b82c30802125407a8bf30cc60a4211bc6210bfe190c2a6820d0c9e412c88e82cb0ed60ffc7a3900d09f9089e113814b046d0a463658be6846f089c11b82910802004c14888b90c564f3432f81d90b621df480b86e91d9a0fdc16f815100c600fc882852f03561fc216fc20d0c4217fc90b86428523197c0ec862d002607641b1837122f21abc76641d983b2406211bd2630026089c14882370cbe0e1a11bc20d0c4217fc32d8237080217bc732865505ae0d845b242378c42193c11b868e8523498c11382950cbe004c148840105ae0b7c1c3ced30292054216fc6630cd2083431086431cc6080c2a68f4706c2138414cc5631c690a46331822701ca197c00986270d1e08dc00986270cc619a410683ff1da63e640a88063220908de2d78627041a40343424227870e004c11b8ead046e0e1c00982b105520bc4277822705222ecc20494070a490a4684b90bd21860dc41ba800b047218a43718710844f08dc17884ef00260aa431085ff0c861c0438790f3044e16e4148900d1d35089e2a68b0f217a089c740837121650a465c18b71176d08de1c3801305221df415e937d0c1622e49e685b10802083473d840f046e0b7c0a74291870e1004009820d24c63b4c38f82990caa0a440a8849f09de196c13f8b250ef208d437686cb0bde39948768be70be6153425b84cc8ef3018c11c86290fde168439483770d9e3e843888e7f24351ca6031855111b9127e14882bd0caa100438f820d0cda19a41318261093e08d41ad80c6893f100410681510c5622fc39483770d9e2f9c25b849e8e53018c106855103563df427192388523436486a82910b421b3c86187571f42003432e429980260e1c20092630e3e4df416b8361029e018c11c862905311c7e10686210bfe190c38087051f921d5c2b18565201a417a371c51d0bf91abe0318150870f004c15a80130582189c327820d26fa182c1c380ef24c60ffc2d08202870f0b049be860b0c4e193c10690f5200a0b2c1c385af201a1a141ff8f99018e15441ad833106ed1a16797904b0e021c3c27e461f9a2609e4684441f883e309a1b1c2cb13c503be313820d0d1a03ba0ecc01305962a0a063cf470d96160a00dc90b0999004e0ec80130d0a39a4063836300360bcc34686890ef2066c3948f2917f10d8e3428e6903b2004c32785ff0c360d8c34682b90ed50d8e34280c703b216dc0098f2f0d0a031c08181d90c3e0b0e230812a818f1abc00d86851d9a0764009868d0d120ae41c3902a8037076434286e91d9a39a4009864f06c6031c305865f1d660a6433882c30036017c34482d122be3c9c4bc46af8d0a004c3279383098e3cba342c1d90d0a3d3c651468583b21a14777865f0292037c7a789048d0b1a1477781d88d0b004c0ec86af0d0a1a34269468583b2004c357861f0d091abe39085a10cce19b43ab86cf217a184c9be4685802607645418685200a182c162937c8d0b004c0ec86850c9e19a42438a830d1a457c361849e8d0b4504797464b92fa285a316c64f270603a491641039342040c4cf461f8d1a1a2416782c7070e4df2309c68d0336083c51645fd83d61fc22f9c5190a5243b222dc6e91c5d0e1e327820b0c161daa0aec15d06110d968928a4283c7078c46f41d9870e076400992631da60d9422d80c700be081222dc64f0c3612c434743659da6037c02f82c706ca4df21c3ced3070e116c0ec801306c6031c30582c30c16) (q (ReplayFast.packedGroup 6 0x12ec5068a11207621842f9cb9f13c917a63c08a05098a12ec50685571421177e4d1871509de433c1b888e713223c7c48c84bb133517064e08fc7137d16de3198887173d15862b093711ead158609c8131026e308224fc07d1e0910064e083df137d01e603c9127155d06ae26e8fe080f3455c200406b8f1e127c50d8561135e06ac5008a170f020ec43c883d514321c540358a1300f203be26484c3141e2e9450840798f0226bc500879114321c540358a13142e25d482489db1e1628140c885b7142212ec25f8a0f141a434429e807911e21c0c3ed80ee8b6f1c545d285570c02283a2b0c1ab093e285c3c083b10f1e1e4450d83d514321c541b98a050dca144447c88e921a2283c26484c5097628345088bb101ee439478a89da8a231b947918f7307b63e444ed449f83561e042da83b1093b1e3c40c43878716273a1b1cbf113a1031606289a4865727141a289c2844f422458041ab8f0206ac3c7879114322be457a822706ea08dc52382c38992130c56c8ae30cfe119c5198abd0e3a0b0c285850d1ff10b0e2648f53036e1c743d1423783de273a113c1ab0f22268c04d87911432400c06341ab846e13243c782c3044e08dc3c081ab098a12ec1b88387065626944b48991132e26a44cd898327d61b947b981930852267447d84db283d0cae19583cb09de442438a87430cfe07c451f432ba21207c4195863b06c64fac2158a40880344ac51b43878b2a0ec480189d1137e271c38a891911f223a496641ab8f1e0b0c11382370f02131425d837103f626944c889970356266a161c227046e1e3c50d878107620b0c4d7900327d6276c509858d070e4b32161c78f14361c543c08a1b098a12ec5068a110aae0b0a113ca17046e089c52281f109922682113c227142d0e7e0fd89cc846f08dc3c0878f073e10041ba89c488030e7c200844f86ea2742200c3b121a2239c78f8f7306e20f861ba89be800b3dcc38a81b507c22e8c9ad8f230ec60e3c28886e103ba4d4473080051d550d8e1b1832a87ff43444738f1f1ee60ebe1b98a04873f0e7c0f78a0e873f07bc1d88a1b073b43441c3c8e71e3e3dcc161c37114090a661ba89cc846f08dc14c87810f1e0b0c1c3838986ea26da1c3c3b12006130c4e889c5138e1c54197d0d10cfe4f9a161c78f0f02093416183cb065e26dc5248a3d147226041b1c3730eb90cbe80189d1138a25a44e08981226e26fc99f89c6853308dc3c083b10f1e0a6416f832f149228f438a90d111ce3c7c1b88a37123235c219aca3d13020dc451b432f94660dc4261832f15b62b442658bdf15850cbe1d8818305df48fc26185950e7e239c1778aa7157d0bbe2618595036e0bbc5728aed05e7136c42342ef8b5220cc48842df941e286c26190d10e2a284471993e685331e3c3c0824d05860f2c1b8829885871ccc33a429983f60a464d28999132a26044c8424d8f1e1e041d889db141e286c868871511ce3c7c1b88a0512323f1c8098a1120ee282211bca17148a089e80189cd044e1e043c78af7045f28cc38a837115560ec46918aba844f450c50b42058de60fb4784420387ee043c095904301ca427207ec0fd2121076688881a107ea292a0d5c7150aad059647c88e921a104ae087928881fb0b1c19783ae81df4a6c77140eb8b222b4a06dc09b1345033650c80c783e2291a062c1fb13a1026e4e781fb143100ee0f88a30805f004c04d8e4d005e00ec1598ddd055a37fc64182ed028a33b4179839f053636ba04dc02f057600ee0098c83005e34b404d80c71c9600ec72682051bba0aa46ff80c505e603344c240c5802600bc06282ed19da072c6b180db09de09e43f040db85e200ba01dc013018e392c017803b2251031e0098c83005e0bb4676802b1a5a026c0638e4d01d60bcc4c2826f051a0a6c6008dff08f6398474780da81d7004c641802f1a5a026c0638e4d0bfe03141768ced0396358c17884ef01aa43cc0758ddd1eb23af42638adb15ae19fc56840eb802606ac11e922f1b5d031e01780131906031c179898505360592063cf2f0c9e131c1788ef08137004c117403b802634b401782ed19da18c4101402f8026320c70f81390026387c641802f007637741668e4d0136392c12683348137004c017803b1bba0b347268069180e300c2ff82bf0c4245a416486430dda22e42a6900d06b6421427e84d9226100ee0098c831c3e09040178013018a261453181f3021e28c2017c0131c3e320c6968057005e00ec725824d14ca1a4c726864f0582189c11b860b0cbe03bc6768b490d1e1274113403b8bfe00bc31086430a9a004c6018c07089e4922017c013190634b402b8e1f1bba0904532803b1c960e243498617100a393409587af04de03ac24a865f200a36bc304802f265e020a01dc0131906387c6ee82411a5a00ec0638f2e8077004c70f8d2d1c9a17fc641812f00ae03146038c031bba447c30c88051d2e04ac3d787c5103a09bc04d82ef0076195479d86730b4212542448ced05b2029489d839d01fa07f4758867f0e422bca01dc0131bfe00ec055849503b108de6d78e1f025e37fc3fb88f505ce170c410422f824e0bb46764227814a2d1475c4205848a06aa101c0131906049c122805910a61e54402843d265e1f1424781d981fa127426641ab802603141768ced0056049c3188059223620143d787c521b6) (ReplayFast.packedGroup 6 0x26942618fa315ca165c2338aed02da4152179c0c506c50a461488a48818b3f3c17989d1066a0312148c1f1099626920c1c0eb03062bb41ba82df01d627441268adb05220cd626184cb15ca3e1c567429185be0314075c24d05be3d4c00285b507620a4440c8673093a196c274838706e63e8c2618597099603ac19a85de870f288c1c390b70bbd0e1e31686b9070d13a624e8f530c02186485b860101a2177c27481f10b8d13a61b984e88d7b07bc4e246b583e228d2339c29107aa28cc16f8291076216d440c83d50c023f3c30c465b95321e0c54b463185ca294230cc1fb1445127624e8ad888e307ec4e14335836a16a430c87150c621b940c984710f060cd2238c4db159611c457046319542465c555461989b616a45668af5155a2b8c29a86e50326427a075c0eb14890a461ba82908b8f291c51d8a450e2a24ca274c5c709d21c540f8875d097e268430086e50cb5171e5238a37148a1c543728783206a23ca238c53524650cd68f9865685230dc416f824d000a0ec414884c3099642dc19a89cd1446186219ac471066a2b745638aeb11c62ba219ac47102d20cd438a85c70f06195c31888e715423fcc56245c78a6e136c2d48aab1e722b2c57086e503223a447dd447195ae2b0c56c8ad10f062f7a148c37105be093414889cf137e271451189810b8e2702148c2df0522060c9e3429185be0a4423881fb01b6265c3008d5685230dc412682df1ea611c414881fb0ce61b944c8467383f6036c25f89a10c021c5432dd03513350a4674280d109de268c30083cb0521195e3c190d088e30b7c12684708c6b3f7c242462d8a6e07bc0b48a47148a1e0c5f045df95d61e0c574447183f626621ffcafd00662c2a16fcf1907fe0ec450c896f05be285a1ffcf1912ee25d450d862d0bbe11c41d88a190c6a26bc1ff89da8c6b00144d781211a8518b62388a19142e03bc98d8a108c03248c4d045df92ee177a2f4cc37185d177e50d8005076228642ef8a011db242dc50945df88e2286412683b106e2281486888e71e3e3f1c50485c7879619d22c6c23f18b912763c18ad688e3093450743af8326225a1cec40702d23eec73790b8866b18b457a42f3a16e2bb2177cacf0f062b32161c3f30c6909362cc800514f108be51189d082cb1e0c50d40ef9c66285a075ca3d149228ec51f8a412842291a04cc58d01d501ae56d8fc71545019631991a8800b0014032879115e901960028a170b6a0ec43c080050f1e02140328af700d627340fd822f134101ae3c785b507621e041ba808480cb00143c085b507621e3c50b808500ca00142e340658532001603286570f22019404c800500d61e3c3c082c315f1026603281650f22036a035c791148d0196399800502ca01ac3c083b101de247449089af13b61e3c50d82df049a28041ea8ed9142601945078f11174a28441bb86ed034247da032c5970a92238426e81bf0b5a106426284710282019404c42df89920b7a126c0ef000a09343c789db02ca26bc399860101de0014126878f14361c540b285e9135d03be3c085b507621274002878105de0f2c27780ef0f1e132451983710b2a28dc5248a3d0e2a1b9406a90351ae103be17783cb09de03bc2ca873302ca1e041b881fb222a26440df878f018a1c5486785df0dca239c74289991e3e40d4809899b07b641aa177c0ef000a0bcc1b8878f0b2a1ccc3c083b109920cd40c182ee85e703bc0b2878103f61e3c0628371132a1c5c1488f65132103be00281650f0226dc3c789d10e2a03bc1e5837109de26fc9b086e511ce3c7c3b0891907b6413c4e340ef82ca1e3c4e88005136e16543c083b1138206dc07784c30992271c83789c505e62442077c78f13a201ac3c08371138226fc4c089c5098a027a002c79102ca1e041d880050cb619cc50089af0f1e286c76c8a1301de0594824400582ca1e041d880050cae1e3c50d83af073a283a1d7c4c920910016002878f079613bc0b28781076207c41d784c9046e458c0da8715219e23c447787e511a207bc4e290b902c626e49f482e11392472c43889c7097e270a002c1650f020ec445080050cae28244ba878f1436132450790d111ce3c7c5d186af89862842002c16511421e3c0b2916307621e040b283af07ae09bc1ea8313099207bc4e789c51382434447387e910823c7c00243af83ae44520b2c3750f0216d41d881650e661e3440c865682cb0ebc26483750f020ec41ea867314321e3c50d837302c90ebe3c8837507aa1e042da83b10cb61abc3c788191402286c5078591075e276c7858164875f286c5d383ae8d5f0ec41ba865b07aa3f3c357465b8f0216d432d8a188d5f0dd403580730f020ec433989db0f1e286c38a8a1b097613147198a1121ca283497884291fce218428384470d0b18cc4f246738f0216d432dc78f0109195e3c88a18889b16b48d09221089a3b2231dd0430cae009a288c5971f1105965028a0f02ca1442235c7dd229906e60dc846a865f2bb438a832e8c6316445f690551e1a156c476873e8c3327444e789c5138e2e9430c462d95f22bac5668ae3203e2b62197caed15a60cbc56e461993a2273c4e289c3139250844e3442f8b5240ba177d23f09860bbc56d8ab312962a8c5688ad30d7a19fc29b816905f22f8435b842e866b16d40428a49148e0cd451c46018342286450d8a17098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100657583bd156d0f863c38ada80ef16d403b86e1015a03f43c0939313820ef47a789ce80ef19340fe837100ee1b3c2c48913122a27341f081ff0b763c0c4b485050a0e14cc4e189c90b3e439c8f48fd307b61b1c4e88fff0982271a1f0c8a51e3e17041f0407783fa0dc44e789cd13820ef448a89130aba16d427482f1080227443748ee10902080c048804100ee13349c889c8880326fc4e087170b121b942008a2f21ba271426389c28dc715ac7a646e1939a1e1c4e846758f0e2afa339c3c50ce515762ae864d8b6a28cc274455d8c9a13bc33a81fd139a02b42da89c1077203f40db89bf0b123d3c36789d108021c742e086e511f223fc86e87df115a16ec29989c91ea2157487346c78e421e2c217467583fa4e8499e467387722af2326c1fd09de16244e689b9258a07fc1708969237e270c2638674830716540c1464b8b163eda234c27508d115c629a8fac82b715c40ad462da43e1e820f1c12503c515b6056881882e715b40b940f98dce03e209ec13d18b1149e293900c885f02b47b44349815a0d221ecc0ad07b10f4e05683d287ab02b41ea42578932095a1fec7230f710f4600292f886af0f7c1ab43cd89c63aa21e5c24516b1056e271815a873b1e0c44a41d383a642f21c7c7831749085e1de8216823704840cd811a8657486c65642f98f121a72009c0131c3d03f63c08012815b02b4002832b142902b61ba800501fa1fc47a78375000a0cac5778af306e22aa498780050656272c05683cb15cd02b6002832b01fa0f3455c83d109de1c740db83b109b6163c0b480ad15aa0e7485c8ac90fba094e7f59274815b0ec407e83d109de0f34195800515720f7c372858f02d210bc12987810d9e1c744aa8957015a2b242a684b915be19fc3b388fd11a2199c3308f471f99094e38e81b70d2a1d9c47c87df1eee43140ea40ad88f60ec400280fd06560f3455c81690a6e163c26d81910dca0f7c38e85a9036e254c7bd8a6305f201f431981a70fa61f543ec88411126223c31e8809071e193405683fd235e17ec129442f82d214dc2c784db07be1c742d481b712a63f1c21788f90fbe3ddc31e889121720e3c1c691af1f7619340568ad505f217e41fe92988c3314cc29d89b0879703f41e883cd0795129e3c38a4886570014812800506560dd4274432b8656285c1ba80fd06560f344d7853b274228145048f4f1436467c3c3871d0dca1d8447f88ad023a283c2538a0d25b619ca253c71d0f0e155c25e8a1086570dd40fe80fd06560f867a789d0865707f400284e927420cac4e643cb9ec23d42195c0fd137e1b941e689c10e3a10040db858907a213bc1d8878721ba170447c88ff0fbe22b42dd853313923d442ae832a868b29ac5368a5481fb00141a28af101fa00141a28af306ea0e1c1ba8345000a2854002834515de03f493183e115720f2c27784a706e22aa2253d0cf11ce3c7c38a901312320f6c8278ade87c300141a280fd24c600144e58aef261e1c549d08aa913022b5425e84c715be155c5644345868a28641ba9146868b0dc41ba80fd068a001493187f107c20dd42539095142d129e38a85870762129c96688e71e3e281448c861914123e6c50846198762161c96688f1115a239c78f87151232161c78189af141a284429d84b90b8f047450744a786ea129c0fe89be894f1c542c384a709de433c0ff88e711e23c7c45689191e0607f44e3864b1385129e1e5927087c3171c30c4345800a03f49318345094e0a621a2c3b10c5a1c5c1bc858707c2467c50290130dca23e447f90dd11d222b4506906d141e0d14339d1a514250f8633981fd07c119ce38b85870dca3f1c1ef81fd130223fc86e88ad21d214cc5d58375065518b650d81fd089d18664e893df157d171e0fe8a1a894f07f450b42518c6601f412843d78a7a483a07ec37501f90cf6958892a83b31ba441686c7120504ae0f98a3881fb00143f881d9070e001407e8a6315e21ba41d8812b15720f2c9c983ef1e8213bc50a8aef0f0219e4170859509022b7c84880f7094d04ae1bc800501fa0f5c98780050256255c4aa83f705e2089c0488202825728545778aa91396298c0c886e915924c3c319807d12ae12041fb82f1021e2b7c7d3816903d207ac573856b0a3a0cf207ec0fd258a03f4002861881fb00143f8812b0b8e27043748f4107de03f22e3c5c70b0e14ec09586e90c5a0f2c7a084ef0cf207f450b89e50b760b8445588d10d3904ae09589cd025626bc4e7867313920ec438b85870f4a469203bc533070627142c389b913863c0c31988a91f8a120403b89c68ce706dc4e787170b0e0ec47e59391138a1cfc1c188e70a0614e47f589c3138e07fc325c4c112d104ae2e3812b03fa285c4f283b10a760e0c5078a130dd2120450891a5040222a44ba8fc5173e131c506412b8a760ec47e5939103fa285c1c18a0e80ef26e44e1940d00e601ec03b80e902550b0e03e8a0c849b0b0c126819a8c5b07f4504461983fa192a2e3c1fd143113a60f1888b12e912760028a14870f00143f843638b22211a19ac9b7148228fc7c38a3a85e7263c16fc1fb1379093634688b8818b284c8dd8a10800b3c6400280c50a9209345fd42918b2603547f790b883071c5c0db8892818b3c6406240eb87ce3c02062c2df049a00140758adb03060f5454d80c514920a4456782f303e2) (ReplayFast.packedGroup 6 0x25542f586dd12aa247449d85970d9a257c84085068dbb24740f78912831b00141058023002208440c685eb0515121e72990c11a7d0a4e107820b090e0a4a2f5c5eb0bb23c6436e466d8cda13ba443c8871529043621c810d23b5222e2da92ec910f01dc976485181fa39023f5c2831b110ece1d984aa8bcb0efc04242f99e4a0be22ebc5d71d9d066e0cd8957124201dc8ba419ba2de066a2ebcb49257633720cdc7eb121e24840cd81ff12ad066e0cd85e50bae12ec33747eb9e321fac78c885112ad218601b846890a301dc4904847852a39e2422c7b5029d20ce390878b27e917862f08730831f161c0c748298f26498c6c64823991a08f46f24821952a0ed455c481d877e0ecc50448199732305c1258b1e902b01dc0424809985e32f41258cfa8fff388c6a784eb1c4d1f8613d8dec8fbf1ed416b47db9d020d1a3ecc53b21d11f563198f9728391f169fc867f11961a623dcc63327891ed6089901a8f6325c403b89928bd304a461a416b8d7205ac7fd412fa4a617a4097813519391e9660e8c0f09d62daa3d1c59502da1ae49e8447788ee14ac21c88a288ef11dc25b857b11791e5692882cd07cd15b61d8856c8efb198c7318f4725bd1de617b86e520c60d5225ac3b50109009626e85430b3e1b348788f510d9200943ab90a52546013c731856f0cda40fc0aa84b48eeb25c44bd89670f0e3d223b1ce3b06fe38023b0c71f0ec22b041da8a9c8ec30f0c1de8a8a8e6b0d0494e47318e6a1cc499988448ebb4b2c16b82d10c4e45e471a8017275d1d0e4f889d713de277c4f089ed174d1cd63988c4d04763172398cc712666365a2eac5d506191ca635592188e3f03f4042450787861cd2010c021002a003400e85068dc3164439c4507a50a47fa1e6c66d079a03f2221c5330f0a414a1e6c3bf09dd0bc66b9869880ef07fc03b408f80f6245a03bc07727be023c1e682f11e9e2afa047c077079a065c17884431ec6023a221c99527de2afa1e6c2f1079a1e1c22185070f02416455d450783fe1d6439443cd80ee4f7c1e640f184de03c2221c759011d0f360ff82f112861d64047894500ee065c2c489950e3e110c53e90f11ea205e40bf89d527c2200c39880271efa15ec1e68ab5087248dc28343cd8eb2065c53e8373153e1b944a1894513aa0f6c7a881791efa05fc0138a5909ba15443a183cd01420b2c15890150dfe1b823a1c759156214e480a8f208e5301dc178871f0f0e4f7c55d471f8e3e4f7c03b471f80ee110c1788589132a2adc544837302da2a7c38f84c1097a2ac47a18ab28e3f1b942998ab50e3e2ac42638ab3023a22949f68f1f07b644c43b2471f9e06229443b8f1f1bd62aea047c1ff088616d43c992c105e201dc9ef83d5157a265454483c3011d0bc6178837900ee16d41ba85c11e9e1c7c17889630f0e256238fc1ff05e21c7c22185b506f23d3c2e0471f88860bc42da871f01fa0ed4961471f8b6a0bc41bc84430b8201dc14b837327c206ec18483fd0afa143c14b87810ea60a943348663021e3f647ba450f86f20f4c95480fc8a1b10e42978775096d0bc6178850d0a1e110c0bb8077032e1ba40ff890d130a0fdc77081eb0efe278c0498949009a0b3415d85e18e160bea287c4430a1e01dc0cb8de10dd215441bc85b30b1216d40ff88db134226444cb82f70a723c0c4548fc50bc23abc38f878b20322fbc29784ad09a91c7e0b18589132e3c0c4528841076a24341bc8077032e16cc2da83d513462f7438b8dbd26b614bc26a899d07b610e4257817f114517862a88197036201cc4c286331f623b744cd450d85e2110c286850f86e601da286c5b503fe236c49f89a488870dd403b43cd804e3b5460642f185e24fbc03b42f180ee0bc44b192e320fe1c7a178c5e100ee065c53e83790b6616242da855106ea0dcc3948743076a4f842b585770af606ec1d18f7d04420f34221907f05ee29a4286808f18ee368c1e9824705e2384a286c6ff0e1614bc3158c511b3e35d41228c408887162403b837506e61ca43a183b50aa22abc5558a5708862a842608aa51b9a119c2638aa288872abc38e8077036e16242d285391e0618cc45288a711523c7c3ef8fc527da4f841ed81bb21ba5074110850f0a1a2a940b18443112212f40ea847d00d51d0e5438a9715363f1c37283df0e3a23fc86e88ad151a1d0c2608a908e87373423391a5151e4b6c54947299282259483f893c8bc301dc1bc85b507aa178404793ef0f251c7e1ba893a8bc30ef41da811186ea2a62047c02f012a023c2ec85e112b2251c49a86430c66392a047c0950112023c0cb8a7d0b6615440d6837306ea04447be9267061224f48da8f4a8dc338ac64782471b851b1e0e78cfc8a0f065c28343cd8c1e200c02690be8223065c2d981bb1d42079418581110bba1aac1e64659839a073c655450783ca476c32c44b58dd629d203bc5b500ee13a223fc7f715022caa03bc0770a0e05dc23f8781209911fe03b83771e1607f4283941b090227045de85b30342141c37a86c72836273c38b847f13921dcc0db807702ee27347f889c70dc227141fa81a103d6131c25a46c780ee1b1a370c3630a07140c1c146c783fa26f2326c4ef07a60efc07e45c187aa03f45cd83c30abb0ed455e450783fa01dc4de89d10dc24e844df907f0c9a2702240c9c1077a273a03bc1fd00ed)) (q (ReplayFast.packedGroup 6 0x3bc34c44b3942a235445688cb10ee46945158a27143a19fc781855309652aae5558aaf89921e4a555ca9d0cd92a9e49a81e4953b182c2674821942601dc573471f80ee208438f4a8b92761dca53fca05143626bc5008f49141129f603b8af0877728241dd8a1894f3385467182751be929d60138a6d86820cc475043cb8bea11041e54a6ba4fe28f252bca3d000a295693f8ad494972bc426fc07709bd28c62a18e948dd71b9c3758098945b285c277c07720a10b6e16c82db13260a320cdca170336291427781f3004913be0cd85eb1489066e50b80770335021e3c88086875f0ebc277426f84de3a62511c26f1d890cae137832a8fb709bc3ed485d84de21724aec95d09dd288683a84ee8a1f09bc2874021804213ba326c26f0c9927fe137926c8407080c2774205840a13ba0d5c26f035518ee31d84ee8b07160c27749fb84de3e024f8c26f1fb5253e137894e93df09bc5b349ed9e1213ba4f5d28d09dd24fe49f84ee927b24f427749e184de40e24efcfab09dd0cee19d84ee93b309bc95049d784de2e124eac26f162526d61378b28935309bc5b047ef84de1fba417c26f105d269e1378ef4933b09bc4da499384de3ac24c5c26f1e75074e13781d2931309bc90d496b84de25aa4c3c26f1de1260e137922c930309bc802497d84de46324bdcfbf09dd25e61378f5492ef4d64277465d84de19724b8d2a509dd25be98684ee92cf09bc7ca4965a4d213ba4acd28f09dd2456137906891bb09bc91146f78dee13ba460c91509dd22ce137918e912f09bc8cd47a1a26613ba3add17f09dd1c9613791c28e4709bc85e46d784de419a364c26f1ded1a061378e808ce309bc459466b9cda13ba332c66509dd198e33184ee85430a8427742a3854613ba14dc29b09dd08ae137822a853b0a7427742a5854a13ba1e7c3cf09dd0a7e14f84ee852b0a542774289851213ba146c28d09dd098e13184ee844b09bc112422384de088a079c26f01e509b6137826c8cd319ac27743d98cd213ba1e9c26f0ce10e7e13783d8853309bc1e9426184c213ba070c0e109dd039607284ee84cf099c277419b95de00940cd8af5142e0a640f8896514890a661cf8a1683371ccc57780250336285c4ac829903f6285a0cdc19b0bd707c450b43af8e461d1c4ae419b948a285c0cd8781024a00142a481fb1e323ecc4e68af50b32350c4f98ad701a20ebc2f588af056e4f4c3408cd28bd7139400287a12162339479c846114ca0b246738cc104860adc66943af87860dd454b419b8f020eba043c5970a7e00147a886cd21e21b2404385eb009e1c94247903f0336230204cc8dd09dd021e30486d71895009657780250f0202644d08af7010e0ebe85b8ae8810f29143c084cb159614d42618ae10852132456b8467142e163c2d484db0a923c647d98af50ad61c54043875b14664e849f08abb155627340db8191112d026657b89a127322ba42648f1915ea1c5404c8a17036a0ebc0f789cc875f132456b84db0b56130c265837315c22b2c5558467085214d437283ae804b26844b389cd15de001457b8a1712de2a5c04281670bca0f0c2778af50f22132c264802509862b2c56b8ae9149a2b824b7c96f1e322bd24b7c371155625bc2648ad692df285c0f78a451466260455d496795de3c6457a8a1706ea25624b2c4b51f7103a607484ee92c703f46ff495d8cd2066a23cc57f1d2611e24adc95d0b6a1e443c78af512b6285a4afd2d513ed25765778a1703e612d650b84b5148a01dc57744b5942e12d4522895d1f262aea4aec5b50f222bd41ba895b8f0225662838a96896b285c3c785b50f020dd425a8a9692af4da401342718072255c13982711701255e5e4827716ed254e24a8c748efb1df41408273184525366418c6504f630ba3becc2504f6317a246ce9709190b9e53189e503fe0b9a10dd18b0435066e0cd877c8233066c08c4477833611da08bc19b022d252e0cd92e08407066c10142278336089a31dc19b0c75160e0cd85828207066c0814947833642d2475c19b11d522f60cd88bc928b066c73d49438336434a19fc19b067d08860cd82209283066c9d5493f83363dd249ec19b1e510cee0cd833a81cf066c073493b83363d1a01ec19b007924e60cd9388926b066c795493383363dc2498c19b2569248e0cd8fd68603066c18049218336491a48bc19b1eb51bde0cd86f6922b066c8f0491183363b0a487c19b213924360cd9006920b066c7e4490383363df2365c19b0d9523fe0cd8f6c91eb066c7a248a38336228a479c19b1ce9237e0cd8e6491bb066c73145ef833617ba013c19b004d236e39e8dff19a20a0c6c648c594f61ed2192c3251b1d230e0c28189009e502a45fc0050e9e1e4a45dc1f30bcb0c4c2f243c1878228621c2c385148d0f9e53f83e721ed13a6274930e91732794450c005222508260548208910b2f344428b5a913f15fc7c285b10d1d226e67f8cf509d632aa44ace0d1a9213ac70248939b160a0c667473d8e7a09dc8a8473d9b5e09ec65e46dd88821f32069c9a7019e034a2f5c0051e610cf6750811a831b063419e807712390cf619e818d92aa17ac3c7818c8bd724ec4aa8005041e084448e85eb125606343c0881507860ed44af8943037e2d4a0c6c93b216e06322f5c91d127625540028023002217ac39e89ff1e321e04283895e8bd7) (q (ReplayFast.packedGroup 6 0x1416781610aa203b2167c55105cd058690882a5053a00140b086070cde0dcc3299149059d0b9e9088005117e1dbc2d883f31c6a45242b982cf829e2fca0b0c2a1054a0a7428e8173035a053c5fc823281770a5c1c3837300aa02ec14e829700020e1c908834f24f20b4c0b088bf07da0f52166c51d1146299c530846d14b1058600280550676153c0769203003a0a5c15080ad031a14740b98bfb259e0fe41ca8161239e328c083814312861ed48478ea7251503b63c08bfb24c502ee14b80050fe2001419d800100aa0a5c65181ad03520f542a79203015a0634083810b12864b3c832883f25a622fc388400180aa484400e829705420a9414e80ad031a147400286790c9e43d49c185f10c12181c18780ed01ee0b34167833b096241f437b81070216050c21e868f024a423c2d8836908b6242c3b48377084e147c7d481a31286058c1ea80bb122200a417383dd063a311c3fd87fd0f5e22740008c8b1dae316a1eec8a307ba311461e834d11610f7600087ab10ae0f746bd8db90f9a32da1eec51d0762102c20691a50a66229441b88770d7212a457142e785ce311c6588d751b3e310436e8d9c85cf1fec3fa87af103e00041738c6686d31bd41b6430f8f02498c346845b099903b602a90f50c0e193c9c19211003a0a5c1a782a5053a001407682330d1a1334269845b0ee20b448a4814e84670a84152829d117e14740b9800519460f743f840ed80aa43d4303864f2422007414b834f05420a9414e851d000a0f541f282d10466149c18788bf0d1e05cc651814f098203b20b9c48702e50c3e1b48233015a063400285b118320fa477c84cd09a6070c386814f0876024407a84e3004d05ce6d1830f1c7d0156056818d003a1d4c3a78173052e001417e8054867748d426b417387b241ec19d40558cc61d3c1ec83cf0ea60d3c150829d015a063428e807907f20ff449d809902e6015423c87110a8615440c444798c361884169417382e636d418f8d9a82e70c9c18d8e3880ab355469c831d1acd007614b82a1054a0a74056818d0a3a12ac02a8749262a0c24757830b003a003c0af92030d5a1d543a78479033601e41fc8f51250613f43ba8d4d16c61a547c681731ac91dd628e80050eea0c9c65a8db109d6072c9738a288eeb33c40e589e68e930a5c00282fc8def050c17d44798b620cec346847889fb39446db83271ad112ae14b800505fa0f3c901839b07220e6414b834f053a02b400292cb150a0c3400b8387242215444f682390c9e43d416886090c0e13fc05d85b1244912769ef845f946613a214bc45f021e0a5c0028a2709d1117e14b8a72861f0c9c6ac429787b202b40c6874f067e066c1e787490ea61274152829d061e0a5c087893f06ed0a5e03b851d000a0ec427e812109ae117c4bf829712e61ec43ba84ab032e3ef222fc077233e00142b0845908be502c50f8a05143628244fe882089fb0014269430f87b202b40c6874f067e198c1e78753069e0a741f881a1239a13f48448121061d1276002849d021e0484269430f861e177434791ee89fb1bdc1ec8f1b0b05127651583d9015a06343a7833f000a0f3c33187490ea60a948e6849d032e24fc0f2857709ae134c2a7893b09f912760028aa91572147424e89cb1ef22bca515ca27145629ce4dd83d49457001408784e8944f4f7c1ea4a23833626b61f685f2917b494410248a3800a298a428c00515bd1b1e056800514e61fc2342c36105a919ce0bc80268be71ba481445e58c661a8228ec005015a147454a4553915a1f6228ec0ad0aa6147403b8a008adb1e1c9a18b788aa7075c056888a8a3b02b451a4481890226ba1e6c303004d0eee50c8789142d080e07383bb2556082c770804304050eee0738f4f07cd0b16381907a85874acc50a42218ce60eea0ceca1515720ef457840e7897a17942a98221099201dc57982c324c615b41e6819b04162b7c087851d15720ef4017804301ce067448782c51396471448142c589921c541f88aa90aae4a620cec10f002a038c0de92bd058a228a073c10f0992067c0ce81a1126a039c55481bd257a0f7c16288508a3b1794087855300ee132456f83cd15e61c5416192630ada066c10581bf07d611cc9ef93091fa24c1c45e89cb1552147434780510086155c30d932d1591179611084c90336154c03b8af30b6e0b0c931856d079a39341e280e90d8d16de33f8c9e8aa7132416192630336285450d83cd0b0e12f42638a11141a3c0c45288a910ee3c7c7e28deb140a0dcc2f989ae87cf182c51143cd89920b0c19cca7d14310b0e26483cd0586285419c8a950bca19b219cc2c3079a28542b683e70b42088419c8ab90c1619b41dc897d005d0ce639381bf16a60ce43ab42c3879a0b0c391866c896724ec38842c38cda01dc05683e704420dd44d7860b13ca197c4be84c7058625321e6c19b079a01dc4d643cd8b42088450a84b3079a19b47d0850f15710f361e68a94896712cc14c866c896702b439183ce87cf19b41f38a3305310f9e33683e70e4e26240068a9c87cf08842d0810f0cda3e7c111800d13121c9c0df83eb0eae0f9c1d442218992082c555800f009a08842638aaf097a1e040cd84b300ee272c5798ac915be19fc53185b705c219b2259c19b098e12cc3428a0c8443154411044b38f022abc555805121e2131c25e819b0966) (ReplayFast.packedGroup 6 0x140628087e0895333342548ce68be317c41398ce70d2633a22f8cccf0d2633322eaca790a0233522e1c409199609dc65a427d965a09f459145c186621c8a2c1cbb3112609ec2c1448d8e7a12346c6828312c5160e13b8cba8a4b0ccc913435d9a6e0694621415d8e1e14bc1ae815c8a0f09ac6514501850209cc66544fd8302505227ac49b1d26278474f87451db5126e3a6849b0ebd135e8448117121d12ce1569091129d12b630f84b2844b1494112827b095912ce64a8c9304ee3262256c277197112ae3af865317ce181c74f44a984e63362246c73d19a108963f58ccc8447088c112800f0ba9116e22d87f6890f125407844798e4e4dfc839446d946a07c4500446994022e6c042445d910e280222dcbff0bad10ee5f68f5d15fd102e32a8e9e87fb1e3c80b42f98f120be20c7c785031d0f2e01883ca87830efc1e043f38fb62172086c08902190fa62cf883286bf0d7c39443e586ea06321eec3d90b050f562b48b72879b098416a434f95f20d3c50d439b830e0d221ccc23f18a90e561e283bf15310da61898506869f141c54d433b941a141c566430f8a0e28d2182c6bf214d0b9e4c4826485a701dc4f242cf8c9202ac12f42cd92220eb2165c51b257d0b16171826a854b06fc14c42a1903a2a241dc8a00849b0934417429d955201dc502426b933e01dc4ba424d8b3e275a123c90d07f108d6374893925a508761b98204841306840ae4205949e1c4204ec43d013906be77c85c0830b0bec0d6837681f344d462340ed82ee3b1a02ac51d015a01545f740bb8a2a23643884055972a0c7460e403d8a9a257200ecbab15cd000602a801d035a0104000866d015a00141ea818502aa09aa00ec0010926015433682a5053a02b40c68005017606a400e91eb02f20f5401e88451945007607c8055017606bc00e820900021994334866d053a02b40c683d5040a22fc07685dd259e12ca076c209003a0014000866d07aa288c07c829d054a081493188bf05420d3c1bc80ed0432122424986650cd202b40c68917072a27b210ccc1b0d26305a07cc37301770154056818900aa3f2c00e8001091e19b41a7829d015a06344e986c5127a08d4126401d8412015400086650cd219b4150829d015a06340028247117e08749318fcb003a0bec165862706b60d9c3b5893d043203e438380ba803b015410e8fcb000a00043368669048e498c247801d13a613d416281a10fe1087610480010cda0a8414e8005043a0bec766829d0542082410e82fb00aa06a40d782c5800219b43348665048e22fc104848f08f60a84056818d12761c4446c825b0d1e1894492852f09ca2e645ce8c1084b716bc92e4247815a06342d88e870d1223d4270829707aa0e641628930843b01540d481af0002199433480ad031a189c49e84e104321a3c2d888ff06e638d210cc4e10b5e12b4373852e8413000424780550cca19a433680ad031a1c2c104893b0e0a1c3c4e98219124a412c347911d095a14bc0d48188843301541a7829d043245940d6846121990866056818d053a0a84000870b000a19b433486650412498c49d8247091e11ec1a782a50e620b3410c88291b2e32f46e188611b7508663988219191e31c46328c2f006a11a210ccc2904b6087467a8cfd198a086424687f284b738147058dc9276e086210ec0a9043a1edc3d98e7d1016311c2e1825a859b02b41d888151141091e247866908f6188449e86430a4e138421e846120be2f6458f8b991822091c4d5424d85a60f941ea4209815a06341044055815a0634000866900aa22fc336834f053a1c0c12682cd06b608d4377893c859b0fcc056818d05a63a1c83d830507a9093600080550e0602b40c68669117e16c412687691d0e41ec27082cd052f124c472424d8002015445f866d053a08141ea4055800219a4056818d000a19b402a9263041324c41ea405580021994334866d069e0a8414e80ad031a124c2448209052e01542ee84e10d5a093444f82cd815a0e640af8308849b0d6c126835922a901560008493091e02b43368669053a0a94150834f0cca082414b82cd0a02063449e91f10c4e0b44345861b0c4e188c056818d000a24942a8854d09aa041c085814300a601541e68376859b1aa498242978912124c24780ad0a3a05cc5b688d9260a1a9c2bf851d02e61a942ee8b6d015a063438382970ed612c425682d10a4e14ba104c0010912124c24786690cda0d3c15082a5053a02b428e820902e62db446c93050bba1a94353857f0e0e0a5c16982d71c6a01a4056818d01ea12bc21d805312220f5214bc39507a90826000866d069e0a7414b85dd041208cc93e429780021224249848f0cd219b41a7829d015a063449e9305046647c4185847905a60e641cd86290a2e1c42119c35b06b20b4a104c39107a9058634282d681db38a46cb8cdd1be231c4104882480ab0bec166401d815a0622000c161052e0014651800100aa484479680010e1617fc02a9211177e007414b82a1054a0a74056818d000a117422b80ed059e0f5449882e7118a1c1411942e782fe014a167c70b0bfe48445df814f02160f5405685ff24222efc0c6893106e645a439888a3143e44b43a14161852e0e1a05dc51d015a06240b9400180020d3c14e80ad01760b5c16a816106c20dda0b0c001053a0d3c05d82d505ae015400e8297054a)))) (q (q (ReplayFast.packedGroup 6 0x498c0ea8883111220e4420887319460c6c06a8aff04a62b2218dc78106e62aa4372895506ea2a547e18ab9079e03f40e7866307b22bfc49d820906aa2b2431f82f507b907560f780c703e6272c0ea837515290756063926305de04ec0f981ef13960c6c579837315521b94892858f09b605b42788bed03e22b240d783e103aa130456f867f10862ae41e78319839e03f20eac16d0326163c0da81d506320d5441d886f0aaa130458d8ade87c306d43ee87e3108221cc7e18ab9079e130407e8adf039e15547f5431b8b1e136c0da80d506ea2a540b68bed255a07c456487dd0fc606bc43982538aaa094a177c1f3018e498c17781ef15e6272c5d786cf152a136c0eb81930dca0c6c65184c7159214d47b78c9e863705b4358858f110613c429a8ac903ae131c65142ef818e07bc0eb822f03e62bcc4e58373224a2aa40c986e51946131c26d85ab159214d425e8851085219fc435887b11f6128c2ad8766845f031c93185a10f0203f43ab866d0e4e0ee433a82c28277031c1f08ad4818f031c0d784cb1e32031c0d782ef09864e6478c813b018e06bc2648573080e14d42c7822f15f22b948dd846708524d02117c4070f062b8c214867f1191031e78c80c703f608ba063d3991e3204ec1ba80c68277177c57640c79e320ffc2df82ef098a04ec3af80c682773c642df82ef02da1e0c35c91191e321e04262857301a2163c6a184bf01ee2b94233905d090a1414772886c818f3c643c083ff0b7e0bbc262857301a204940028af9018e27cc6a184bf01ee2b8c533917d063622043e3813b00e622bc15b93d312dd031e78c80c68b7f05b478c85490f0216fc61f85728b7f034421d45758b061a44112457395b61e0c56c4521880e2bfc7ae8fba8a1b37f413c8cea89af000c8c444098b861022200c2e3035d0c6e17281ae85a70c6c169436d892a1d7a135c27f035f141c0d7826a823304648fc802684d70c1478c85b512ea05bc4d1836906ea263a0d7c36d132a10040d7826a86db09ac78c840102de25d403b89a306d2263c1ba897504d610044d1807702de0da44c7837106da2642200c27f04d50db61b68999134a26844ba8a2f132a1c54785899102de26944dd93db01ee266c8be8f6b12310db64d0896902de268c4d28715097613144cd89970aae26447858304835f3c644ba89a50e3a05bc1bc89a3035e16541b6879f13210db64ba85b502de0de40d783710109045e2cb8a971402045c548840109964a2c4c784c5151e07c451a8f1915320e3c1b68a9a8803165c7d1818d010e045c5488a8d152e280454c840109922a3c471827f153510065468117152228044c78373150e1ad454c8781152e16d413f8a9b08d21c543728f1501ee2ec21ffc65b1535045e50084c3131e1ad40c6853f0b2e13742d685b5032e3e8c25f84bb23d640f43c08f1709ae05e408b80271e2a336c2bd850d1e3211a21b6c18d1dc10b2e84782cb1ece0db21fec21504390ede393865c875315f44c9416f82de26921ccc1bd022a07921b5c37506090cd647f877686370c6c6ef823d19090c6e125839885a736cc6bc8245188908766e08d81048a3132104c18d127608720f6c2d314c503ae0f680eb04110c5e0a580f083a7074c18b8b5d06422dea18bc317062a2d52179c2f3140109fe974856910560ff213ec27d04fe0a041418b7684b30cd451e40c5941a283c0628a1883a72f745c0831b16bd06be4ca83bd134505c61db83c3141105be28387591e32180203ac65f00ea032e391829a80eb13740198e8b0aee15d418980ad06820cc41a1829b02de00e41d680750c4605c45fb85bf16662f745af81d30bf2298406a8153158e01f4065417189ba09ec1dc8b3b164213ac55b416f8c160a6c267800d0aee15d44c482ab075101d630584cf005215dc26e80331d1615d41038255075a05bc5fb85bf16662f745af81d307f628744f480a902a601d403e817082df137413d8b3b16422cfc59884eb06fe282a019c03310060dd426e80330c4a403a019c16f068205bc1a1865f02de02b4313843d04161384271851f0a42148c28a81af08c610042b983ff0d521a3c0198b2116762cb4768904b21b2215459e80391d2e202c32492870df218a412c8b27166239741bc831106d62cda019c6a909ba00cc5ad81d114251a3e59f803317a915ce0d78572880305bc0d784010ae62212200c2dd080106be0b78b0f035e1a5444284018d1e00cc59f41af82de2c3c3548627015a15dc2ba84dd0c461a3c56986a7035e099488584008d5302b43d646a782de2c3c05686230d1e13742b285750eae1e4400e468f910a00cc34746a586ea13a234ac4dd14251a3e59084eb167506be26e80d515d60f14599416f82de06ba346c263004d188e5b48b3f03a22ff20d7c68f0002145428f84630c0a082c270868d0c46418428a851f08c62ffc2bb857509ba15941bb870b0eae3ecc01781af14261e94345900124c506be32c81af24c51a3e28a851f12f2118a346d2f30c7e02622b9c5650aee15d42b9852320c21a2c4b082b703c91a2e18284cb0fe11a1601c86298c522ccc1398b2c8c5309ec13a8bc88c4f189c31186270a4618944a492148c4f0dd4312c4c5098e13a2311c04d262d09de13b8b228b87188c6c382830b8509f613e827e8c47102413d85c28c3f187c13c827b1a6d187e6a282831a61) (ReplayFast.packedGroup 6 0x33ea139ce2504e638122dbc00101fa445c00945898002432470c823b1b51037e00080de8aeb181491742238662088a2aec27f0a3914b621e872a89df13bc577451d82ca066a0eac19b1e32075228bc0010dae181c023836d0e8e1d4424a87ef1d3e117c32a8b7513b1143e0008b7504e2269a22fc00109c209c410786550bdd0ff6000859f1612145c5c5885d16e90f3e000879324c61fda1d8c34517350e1e000838701f90e56000807901fa1c843968387833a0eec0f983bb00ee29143c48a46828f322c2968dbe800b051c3bd400180020012056caef00ee285a002c3870a1e02b400280ed072903e601a80f8826b313409a8cbc872f117c3f84395815a00041bb43938cae21fc57d413b86022bba002c00500f202b41d8813b102a00041c986c714fd0e4e000813b000a05ba1c8c5b504fe02120b2c1af02ca06bc50c434582e2157450c43298bb2179c3374299872a0c02126c607041108be2ba88da841319541e941738506087209dc387000308bc3a98001045d01e60ea819a80ab16ac03c400180aa0004056872280ab143c1b9851d015a0a6439383cf0b7e01542db821517320ca41c8839302e606a40d6820902760d141cb824c8277147410a850f17320ac41fe870102750ca628e8299079e16dc10a85bf0a1e0dcc056800513c636dc7c8836506520d4e50d8a0507c6276a194c1f30b120a641e7851d0b6e08542df850f015a278c7c88db717322e5c5c9837300aa15441d88a41149228dc299816d0dca34fc0d481ad160a082411c83fd1b021c041a683530a5e0ca4213888f106116262c48299079e14742db82150b7e143c05689e303360b846cb877b1f222e6439385510b3e22ec8df8a3b098e27bc8568a568b7f0a6428780050b7e24040ea45bf8a1e24040cd40bb8176066a14cc299000108262a8850f015a17442ed861d041116de00281ed117116ae8cf8077053a2bcc1ef8ab8817702ec4f344df95321e2454a410189be0eea07fc0ff000604022b9cbeb0ce112a62548b4f16a10a062f882750d260a046fd4337866e4a4a280ca790a0217522aac3271a95100e2d784028a5b08f46f14521a47e1c7455e45158eda4962287c74f045d13c61e0916b136d129e03b8a12894728ec45d8a0c88431bfc71a43ff85521c4a1f0cf9109d10f6613f8ab8878326bc03b89ca875f495c1cfc17f0ce50d7e5168aee865b0d7c810431b91fe1dfa016c02d0062329a18cca6313ca07b48964301835e0212177c4db0392125a162c7150f890a961ca83c11401088e1ad822283ab07543c381af14350a4600b84e302aa48e2117c39f0001075650a81af835e031c0ea8a43045e498c05d86cf152a19341df86cd15ce05b43588ed3042a0cb441a8fa5235e1b7a117c1d5018e498c05d86cf035e290c000874713be1c7a0b7d3a109d102ee06381d5035e290c9318781045e02ec4aa8375032e15442d980010cc60f6438f893b0e4e1c443ab8565281e04ee82f8f2c817708bc05d80c703aa2554931878102de2b9c09d8001063105be2a190f10b3e3d44177804f084200041d787568277075406389cb045e02ec09d895524c61e04148866307b200f42ee816f06021bc20b7c4db0b262bcc55c81b70e3a501456f84c103f605ba148c1d5018e272c05d813b15921ee4769422f817604ec06381d5035e290c93187810a1e035455c905915ce08bc2a8854d13961484564422f818e07542878ab9035e290c117878101760a44388852d1f1d0a460df85ff1d3e0fac983422f818e07543c09263035e290c2878ab920b22b9c05d813b01aa0ec428e816d045e206c6f78ed2845f03542c987e510ea411485c40bb835e031c0ea8a430b66255493187810b4208bc28e80bb15921534148864d054a199c330893b0e2218fc24489168523031c33692628177031c931866d045e14740639263035e075452185b312aa2bcc3c0864d054a1c9c3338661127602ec0b782c506361c443178291119a07ec34d89cb0cfe3e6c56f429182de033c06381af03aa290c162851d0762205c14882868637145414b40bb845e031c0ea8af30b6e12f456f842901761194251887711963b4c31982e10d3502ee0d780c703aa290c0738af30b6e498c33089550cce24ec28e864d0f0246e405d904b171a0a4610a8ed283ab06bc03b84a6835f07cc0ea81b5018e498c3c08af315ce1b34878859f1ea2058c0d78adf0cfe0c6c7c48373152a2aa44218ab90e4e1d5c1e78291091e04ea18dc0c722d90bbe30490f0835f031c0d781ef139506be0d780c724c60754573825303ae12f465142538d9a41020eac1b5018e498c27281ef05de04ec0f98af3139607543678a9502da094c56f83ff1592471c5f688831112223442088730fce4ab41b98aa91f862ae41e780fd039e120a0d7c1f1098206ba129c1f3018e498c0ea86cf152a05b435881ef13962bcc177813b0b1e06d4233867f05220dcc554884315720f3c07e81cf04a6141482e429188ce0efc14841d583de031c0f989cb15e60bbc09d858f24c60dcc8928aa903260754282853515920f842788adf0cfe27dc43c831b10f513c606381f303aa14d41ff8ac886373ddc437883d06350f860eb80d504a60f8456f43ff83ae0f862608ca284a7119c33f903713ed075606381f315e607bc4e583731552064c89282ef0276163c26d81b503ae)) (q (ReplayFast.packedGroup 6 0xec319807d173e3e9c7e2816311524e448758a1502d22b9a0f3c3f721121ba40c685df02ee278c184877f0e0641ec101841903120a2a076c3f703420dc40bb80ed1fe21c342d881eb05de079a1f0d1c7080e129a13bc27714210f6623883d909be09fc1f044df94660f64238c077141216d424e43ef904a23da1f0c3ef07c10eae03b8a08871f1f6c19dc60b0cdd0c6619d8f1906310cee18c855d141a0e3c4cb847106ea0c642da8a8d04fe0cea1c7cacb071e28ec5668a3327422ac45508319141a09fc2648acf145e2b0a1c7cacd063216d4506827f071e0da45468a0d03de0dd44e1438f8aba0c6656483ab0f950bbe2bb851480770c644f2838f130a07ec53289b90eee27941c78985097e131452f8a5d0076279426f8759018e0bbc9f98a668eef279426f89b90eee297452d8759018e16d478c8a670e2a0da4528851110e229823bbc9e509be1d6406385b50eee1e44533836906ea29423bbc4bb0a9635b41c7cf190992299c3bb8a5c85df1c542ca846727f20e3c43688e714c2121417786568eef137c4f284cb0986296c52f88e314c9137e13f8a68885f10f423d840724621dda1ddc9bb15010e6e385802e870f162434d82490f6109be1fb8ff70efd081638583868333283c03b8ad4820306647514079804609bc41d87db0e960932011c023020201e47a78a43142a03f43c0890115720ed40f78a9506ea272a011c07902023d3c102802306ea222a011c07902023d3c3f840118e4208440088023041606341ba86cf085e0e6a1c3c5ff0e0a18fc4828756820304049314205862603f41c383b1103a19b410243878f022402102c3870f021c84189818d20321ba41dd87f119460dcc2a8890d040a17fc4c08937177e0f74480932487773d3c1c3c0fd10ea0c4c3c083872726291c0f983ba870f0ec407e410181fa0e1c1ba84df02022bc41e18a1482030e1c080837509be03f443ac3c307750e1e1c387811d39137e26f8a96803712dc00d4573a4e60822000c0010ae50a060008280845f000411744ad800212b2342c0010d09160e00085828953000425441d38002074a02dc00100b5187e000861e84fb000413e435d80020d72286c0010a1921ae0008b14891b0004246422580020892430c00111b511e60008478883f000420f44ab800212aa1eac00107a90b3600082cc88b7000422d4271800209c242ec00112a51406000850090af00044ef471f80021c7a23fc00108fd2156000894c870300041c0432580020c921f4c00107d10a4e00082928657000419540138002004a3b0c0010ec121460008a208043000401046e380021b8a07ec00101f900be000802e8813000420445b9800216e227cc00109f105460008150908b000477d484380022e42341c0010d0520fe0008f328baf00042eb483b80022caa3fbc0010fed20de00089f48b9700042e54835800240ca26cc00109b120ce000897a906300049c2482b8002248a145c00105151e6e000879a90530004998482580024bf2410c00112e1207e00089649037000494247fd800239da3f9c00121091fae0008b248fcf00045ba47e580023bca3d0c0010f411d6e000875a8fc7000463a47e18002428a3eec0011e951f6e000937c8fab00045be47c7800234ea3e2c00111e51ece0008cc08f6300046bb47ad80022e0a3d5c00116691e960008ce68f3f00046eb478f800236a23c4c0011bb51d5e00087568f0f00046724785800234923bbc0011c891dd60008c7a8ee300046fb476d8002385a3b5c0011c851da60008dd48ecf000463f47558002391a3a9c0011b311d3e0008d368e9300046c24747800232ca3a1c0011b4d1cf60008ca48e5300046ad471380022f6a387c0011c611c060008bb68df300045e446f780022f2a37ac0011ac51bc60008c3a8ddf000463946e78002300a36fc0011c1d1b5e0008c788d8f000463e46bf8002386235ac0011c911ab60008e1c8d53000464046a7800236b234dc0011b951a560008d8e8d230004613468f8002357233ac0011a1d19ce0008c528cc700046a0465d8002334a32dc00118d119360008d268c5300046844627800232621d6c00107590e9600083a48c4b000468945558002371a287c0011bf9128e0008c6088e700046194401800234621dcc00119d90e560008e4a83db000472741a9892a00042d081a90d9e07b43ab866d26fa236c1ca84c90ef507b624a800103521e2c1ba866d0e164df43bd83710f2212f40a681450fe226ec2d5840905720ac42c1913101de07b41dc805a87572b2403b8a0c84ef01dc56f41d5800206fc1f583aa835318940ea862503363c64000840104ee189c312866d092a4df401c874b098e053424790f10e161c3411281a90516014c75a818d06ee4c940d884730332065401341a983122c141b981a9063218cc25180010b664f7c91c82a100b5100600082770cda236c0a587f684ef09dc20086250cda00040ea87f68803189c312866d0b421d2c3a282770a1e1554200819a8aab00041928b6f16ae1552287c0010a1e4df213bc77b0cd900e600080390b7209ec13b46279e321172311c0010c4518960008eef0c4712549be461d9116302a16fc2df140118163c88ca28c0314d43ea45f19e32328a2efca0100ee2a522ecd1c5056e42222eac001081e0dc41b0835b14420ec22e1ccf504f638122dfce0904f6) (q (ReplayFast.packedGroup 6 0x255a13bc32305fd00b614d877b029600b2055c163039a13ac5128a7115a500b60168ccd05361a04679860b0e4625ac654820921b21ccc23d8343066233e445a8ce0805b00b440787c305361dec0a28c9b0f4a2c3c61580570e4602ac09280fb03b633bc15c8cf7058e0b3a016c29b0ef61a040a28c9b161e30ac02b896b005a32a439180ab040e33cc1fd879702a609da163c37f04ef0cc4670426ba4261f6a133c4310631096613585068407151c18c41dd858e0aec3ed41c38336285c13f84ee8307060c2c88f53141d06ee106820b036b0bec01d41838e2a35fc7f2417f8a9a4daa07fc4dd00663a2a056c19907c20c6201ed0250076276c65187f1018a00f40568021178502b65258a4319461fc4062878106be1e4c2a886e9015a03fc2608c19063228e429c8be2815b00ec3748ca31486164c3c091bf063213040568a3e81ff031451f86e90b62292c5218ca30fe20b740bf803b10ee03142338a4b1486328c2c982e101fe12144378873114e23bc08e85ed0a0a257c12c40ff8b4a030c0e7818301fe28e20c1d2d3103e1a1c19d417f88ce24ac2c9886d114a239c5f28a6f090a46948f184050186073c5208319282e1cec92b80950d62053c53d84ff104205fc01340ad88ce290c6518593015a21b446588e717ca1a742f692ab0cf222f412c40ad88ce169443b80ad0cf24b4c51c83bd01ff140c0c140ad85f214144fb40218f1602b478c81bb22c23c6406281bb0b260d2c1af878b0f0202b407f83db06ca01541f181b5147e119c33f86ff00420b84101869c804319fc48383190e4e206c4ac80210eb619ac2bb81c10386469452083af1ea1070e3ad82612556119c2a888a5114e4c8c43780f7106627ac3ae821f02022f4a0dac81b0f02130418c863323c622ac46892970cd607040e140ff8dca16a478c80c50376164c1af8781015a154407f846721c219fc7ff91d106321d9487184270a1603dc04a88f9148621bc0da8be511224aac38e814f04b20394130883306ea4c7207fc1bb015a3c6407f8a3f03e62b7a07fc6e51e3203140dd859306be1e04056812506ea4bb4260907f063218cc0ee82590e4e099c5218929125a437429c91e30ab61c6438d8f21114e19e433e886f23a6044c95582610cee20cc16a87c3101e477c07f91991a29099e0c6855103264aac1308267002e003c0ca82cd0b9605640a481b084cf09849558113031a16bc372834b0f0215440e183ad05ea4b2c18686ab06aa177441e8e3511f64e9c16a41c3a556044c2d785510aee070c48186ff029e2304080810c84b304ac55c40c1804e244406041dd81aa409c94b40c19182099c06041bb86963c641af878b0f0202b40628733024a247c48d8a151436276c1a985a50b0a1b940c981bb114a229c45587e910723c7c9a1886f11a23c743b28a110abe15642ad86470cf213040ee83190c6614e48e99297111e09647e387190cfa19dc2e7842d1402282442588d726a21b3c13083c70d76143a12cc1930ef228243e4822d02264aac1e641bb8f0204748f1850506323ffc0d9c4c1142102b678c80c50aa216cc0cb8373053a0dd40c685df015a1e044ad878b0dfe094c3728a330e3e28249f085ab142a1c742b581b30aee15ec0dd858521ba0e8c1d9852f063210cc38183dc84a7286c03b8af2815b3c64062803d142a161405684c11422285c2338a15093a3d3c5048dcd143502b678c8a1506e60a7418c80ad1436008c50b91e3114a21dc78f8deb1f8e09dc7cd8a08818b2b540cc8a6a807b0bcc062825304b211ec01e825901a20bcc1da80c504a62ae439381cf039a0e4c573843b063100f606883b515721c9c1df818d0a9e02540118393007a1b0c04c863f08664cb484391a30cb100f63938393264e02541b9854f01a20efc0e7818d0eae00f481185630aca0c1c9d8840f118200ec6628659185e08f419b8cbc84a7034417983b5039e073412c8593018a01dc0f98a390e4e094c011838514820e4e2cf86cd0ead0e168d288a710de130451f84670909094e011831908f63d0c1298a4085e70964062847b01fa0bcc03b81f307260c641c290f1232a3d421c9c095005d0e162178a4085e7031407e825902760fa40178ae7085e0b7e04a831884b303440628a4b0786096401184ef060200bc40a81f3012a292452383190a720e4a12cc0c5004613bc068817704b200bc04a803b063218cc1ca89371e5909661d883c31f260e12062c47b01a216d485b84cb063209642a584c31e0e031413f819b0a3a0c041b481cd15d6293457140c584fe03bc062425989960c6485b80d109ce09645098a4d0d5d096685b84cb05be130c23d819b139a079c0f7825885bf42dc06884cb0632130c1798f1905bd0bce2da83c304fe0c0216fc9cf15d63e1c57140d19402221c85b8a9305e62a3c068898f09960c6416f89bd1f0e130c54842df89960c6485b8a930b6a2a5c7d184c3181615a45488a992376238c33c9017153503461798a8f1402221c85b8a930b1e136c2da8a9703e20b7c0688a351f722a647e78a89076206dc38b8301280a079c25f8a9085e72804443859909923e8c17943398d961d5a184c4c506310bbe23384290c661e9a101d1e717c9079e13f80ac81db219ca0640ad9dba02b49f784d4815b03b414e83c103223b7413b8f4f00460ce405683d906f20c6426684d503ce) (ReplayFast.packedGroup 6 0x96401281c305ba09541428817119a1954154803b00b603544c34039807600e432a802b004a1dec154805b0766261a01cc03100fe00ac02e84ad0072095c09382590076092c11e84f9010234f431084c10a4e103c2a686ed1d3501fe13a80248063009401882750c4d00c605a802b0e8e00a43c3805d006210f422087a51a7a1ecc11e803a80630964015874700ba0c64265802f0076092c38587a48057086c01282dd042600ac1438817119a017406987b300b200a43c38031024a051431381530f4a0ebc22082450632020c26587a901fa3a5c88f869c8057034c02e8025005601fc0a9877a80ff00a4012877b024a05143c2864d0dba19d2015c02500ba049c01481750056034c111831905e601fc4b590970e4621143e7825d06ea033c4d8407f80ae1104122910f100a1ebc03f81a512d61ca2111c05d024e096401481750c16034c21e84cb098e130401789810ebe1d2c3c5873312d61c8c189822304621b7433186c10f1108c63aa884501dd088e3b487cd0ed505d602e812704b2054e30580d981b20ecc1af40d989960e6a06ac4c709920c6407e85e481a7088c01282a905620e9430584cf001e0034005872317160acc03a821301aa1d7c3f78e9f05c208e40698e9281ab1dec01d81c3045a0b7426384c9063203f431986a1119e201c12740d3a39a071202ec0250d22017420f84a30152034c339896b0de20ad43b386490562088c25186ef0702097c408879d2326425c35440d384360174251841f0d220364377823101a625ac37840d38d521a8c01487750bf2182c1fd803702a60c7c06984eb08f603540ba89810fa21d9c32488b68463017420f90970049036602e85c1083d034e01487750d52049405480371cce217c3de81cb01b102d607b884280bb00943bd802500ba19544c582af130e12f415586d70ece0ab423984b303b6070c51f8eef092101763488025055a11cc05286c70ef60aa409282ab0ce61b5c02e861703b603ec3e18799016a08c402d834d0e460cc437740b5855a443c239402984f200a405a804f1ea102d610d860905023a7c01484dd04f20b8405a80d30d02095c74988dd207e15041f0874b1e7a055c04383271186112c37f93c8864f150426e8f5f0fe206f476a86ff11d50a0613c80d30052182420d84cf035109e6247875e845f1e4c017421b8ef60092069c609004a123c8d640298c1200a4247841c819f01f401d40818aaa09e43d94029816a1824012843d091e260422b875f0fde237474f91ad2506419480782e1120a194c2dc841f001a003c01482570afe033c3a3808102660962040c7470e9202a420f8583004a04940a284ad06ba015c04087a910161efc16780fb06f2075c0e240cf8ebe00948d6841f044a260421e85f70496034c39e80cf024a05141f084ad0e96015c28683270435033e01291ad044a107c12585f70ebe26042c180cf05661ecc4298637100208bc3fa874b26a61432069c225083e1d7c21e80250c3e09e4140850f0e960f8411780d2850309e412593530ff61ebc988862504eb05143bd42578f561c0413c87ac819f210c12c40b58932095c3af87ef122a2374081800507c102c602584990c12468c4da80f3108e02c405a875f0fde24141fe40b788c60c62012c025019e02da0adc1ef1469033e0128f1906d902de002802e804b00943ed80cf1752033c18c8025016e12a402f83cd088209d2067c14f004a033c3ed860b098e132c3f78981087a02dc254812503860a0432d8395021e1f6c3f8927906de1c8a05bc0b7019e131c3af82e10526081205bc0b71e320e6a05bc0250fb6182c342886b019e0a4c3af8983131627fc4fd8493099212f43288e93005e1e4c37e8709176a056c0a780b703c220b40e242758d2209d425143cd8f0e09d43b8435f8fde190a170c59b0e9a00ba012c3cd019e00941e883e5091e131c18c805f06be0b8401d422b8c1619541368993001a2e2c11543e5819e0f3486c83ff03690f4626487910ebd00961e68655019e049401785b50996132418c8e9f0ebe4364304860710761f8c02f83d10d2e00921f0c4cb005d0f662ff84c71d3d0f3606785ff0caa3a7c1d9c4c90735033e12c80cf02720ecc12c40cf8cb61a4417180cf142d0f2e02d803a80bf196c02f86be878304e41d9c1330cb90ebe3c383cb0f490e8e3f5857e872b1afc34d87cd0cb90e1e1a18734870b18c454b437f8c1e0d56303826a86a31bfc38688ea866f2ed43c9414f829e0cda19dc3ff057e0cde2b08258860f185c11f908c85ff17fc20542f98cbe1c2c0a8429f832e0b1a12ec68f0ed613ac35a409f8a8e153c3f840058e160bb400282f880bf11043b6400580be001414f405f8cbe017c0a4898d013e018c01d846102bf16241c3879e827b1fc47708792825b211c079849b0ebe1f9c13887451cbd017e32f803b00be16b40a48259027a04b424a8638827b0b942f584b4825b162437c83510d35017e01f814900bd01a63a583e51206057c1ba81570516187202fc05f0cbe328c66d81bf26ee2a04311405f8cbe04fc096803b00d204f48ea90b1098a0bfc02f406982a2037c12e806922d2188418286ed1e5a16cc7c181a10aee417a17fc25923820b940fc84b484bb054406f806904b9017e37b86f900be301435f8351070d0be632f82f582a200ea179c6730ed211043cf42c7a38a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c86c85d6808f182c00e802504f61d443a680c30b36008c2cf85a10ad646b442a8e0908820c6484787230ef625ac26781450cb2225487781e513b9007600e80470b4203c42cd859f0ad60c5c0a4813f03ca1d341dd91a3004a008c13987f7015a225c84740478b42007407880470e9a0c5c0a485a10632166c01180cd21ae19540e18e9f0bfe01fa066c59b0046409422d40478e9a00742d080f1019a052402340cd8b3e16840259282808f007406685a10b36197c07880230fee211c32a804707b2423c07dc9490fe103362d08316803b03343bd859b0046167c2d08581003a284c5078a15234a229c437848515fe119c0d98318803b033407e81c30b36167c2d080c5039a007421d80fb063249d42d0859b018a0b74011858108ce2f9443788cd23963bbc57940fd829a009207dc59b0b42036e03b805a819b166c01185a10e9a175c86c883a818f134c15682af23d9026e50c8a4b010b021457184c3143209640428ae3018e026c57c80cd01b64cfc9ef8aad157a41fc088408595ea026c04240c78a3a026e50c827f149502162da8a19018e03ec12c810303e2291c04d8a99010a049c1a2409b9432031c57c80fb04b22ab407e8abd0a4206dc7e383df11fa21f409a809b27d62bac262803b0632422c30041358cfe3d4c56c89f70a16125a093c5b5053209840df83eb211220da081ca19018e16d407e810307620212081c0fb04b20dbc04d40fd81f6096404d80fb04b23f3c06640fb943203ec55693a1148e0dcc11b40fb95f2286406380fd139e132456c80fb27da0f6c26590e1063103ee50c84c915b22be40638a47268e03ea07ecaf9143203f4519838a81fb031c290855701f7132c18c40df8b4e3fa428940d9844e065c1cc8027023602348eb82b1029d035625f831881a70a94012401b8b8a006a060c1351b2d02ee0928ca2816b153c18c40a1a69a0b9a040c375072d01fe01d8633015d0176124803a80371f6c2e985db0bce193c05a80810036017403f82d505ae3aec4a281490b621dbc13f870d1c6a41843f8407f8fb604fc040406f81021f6c09f85d30bb6117c02e85b1016a194432787db05aa0b5c75d83ed04fe008c3fb849b09ea397c0e280170471017632787db010204fc16a8495016a178c2f385db00de017404c406f8102070c32787db027e0b540a4849500fe006c05a86530bc6179c28e836d11820394070806f00da046401d80a10b5a132c18c84a10c6602bc2de86ff0a5e17345e840a1899a473c3458377072e0794188854d0aee0d2437d80a080ff005c3ed85db010202d4327813f22cd006e2f385db0fb6006c03f8017008e19440ac82cd02aa020405a864f01760fe493e40bb821e0b1a03fc5db0bce178c3ed801b02ae138c32885b11db6275404c86530afe005c0238159059a09fc2d1817b09e601fc0028bfa8037188c2ed85e70bc6193c05a87db008e02043da82d5003602ec3af88c100de01b42d880470dd21dcc0c38375217502ee3ed809911be017200dc7db008e19442f185e70bb6174c00d809911be117c3f38517105e04b42cd80bb0fed006e040801b0992035200dc01b0c9e1f6c02385e701021ed416a80b50ca6178c2ed85d30ebe0304037806d01a615242d692190f8a0f542bb88d31f65034e32787db008e179c04087b505aa194c00d875f0182038408c806f22ca14743ef80b50bc6176c2e98793045e48643e287a10aee13341cb85d506ea421c3ee80d08037020432787db008e179c3ef80b507f2034c06a8023003503563ed83cf01d101764d4823880371f6c02380b50102193c2f387df07f2034c2d987b505aa08b41ed865301860f3c460916500de08bc03f819d06ea01dc86584dd0baa006c202829d141e120c436886f1072229c284805c81a7193c2f380810f6a0b543ed84c90a921d7c46080e100de2a9c2b5857706a23eca040c0b50ca2178c2f385db0fb6040c06986231406302406c81d5062209fc28e80d501be011c04081871cb6336a06fc5b50fb6037c1a483750e0a08e44c681b481bf4b3c145846881ab14fc06a40d98fb602d4069862306d6280c2f385e30bb6040c12c8651061a11b450183050a96035496790bb051503562d685970821034e3ed85e70bc6176c08186510c9e034c3328ca3079e0fdc5da40d38fb6179c2f185db0206194432780d30f263ff45da40d38ca6193c5f987db016a03542f380230ca2193c2e980d30592251c06c81d51945036612c8055190e04e471040d580461f6c32782d501a61cc401d40b58c9e1f6c05a816101a742c44ce8664816b02d4327816104661fcc2f185db0ba6179c4a587db06e200ec03f802501be0be404c82c90a3a13643ee8a88816b193c3f983710e0a00ec03f8150815f32345838dc08103011c2f185e70bb602bc3da89f1127a396203fc5e30bce176c15080990761017603b85c680b707cc01e403994aa28f2018ca47078a276a015c02502e62022014c90b0631009601485c9004900a601c802b00b61d24103803100ba01fc314812704b2029402b80290e860fec0128081044a1b742fa84410f620c6415a82b1098e132c2c184090ebe245401786490c2a076c3a580fb0d4e1f0c3e088590cee203476886a3059e1d3c3a9808386f21492040c5ff0062017403f802b007218a409380d904b1016e018805d00fe00ac01c8629024e) (ReplayFast.packedGroup 6 0x4e409b8c2c801f11649da4001801e0004023802100460074056883a803b00b4015865504da02f400686710002011c00e8745153a09f41d14021805a00ac023800f000200742d680210e8a264c056827c80430074010800f005600b432a826d1f66151c2a58140805b011c00087db0c1625f4007402b801e02b402380010fb60074010802b005a134c02983eb024200e2016c727003a011c00087db0caa00ac74f86070f221d5a015c047000200ca007c0470002003c3ed8655005a3a7c2ff802a805b003c00087db00420964024802d06550126000800f0067122413e8021237217c2007c0750092003c023800100d21d14012877d0d0a21ac01082590066066c171804d0f02122414b91b9029e4dc40f081330a02331c1be8ab5157e44c499189f880eb0124023800100d201343428021004a11bc8dc82a109761a92034c00f0f22008412c80470002158402980b9093a2622029c021194500ce0268047001e0084000801d0e421e3403c86611946082c30588ff03ce00cc02983ef0455014e0f380330416182c47f85b1004a20c415084e9032e153c297843312da17ba026c60b1d3e194c4c0802100920134269812117e501363c8800e8093003c0108604808f0084243400f8042003c147800f1e32008412c8001003a008c03c812f0eae02e41db400f8002197c00785d6805b02e42b0402180420524010802d008e435c05989a9131219540008e9f0fde17fc0da8f1921320e5a023c495004100b60168047035100b6007804d005a0c64010800101e601243fb870b03860094000809f1ba501360108001001a038c023812d001e1fda023c65f004100b60108001016200b4023865507b1011e0168021112e06a403f402d804212543f7813f211e00040dd84cb004600b40238745120a182c3fb4047804212543f7801d009a00cc023404d804226a409f8001003a06d43f3827113b220bc4a4868b239a08e2016c495211e02cc42383bb0d9203ea010cf19005a00848128722805b00843058001021e25f40a74021800209f43f587db00423c6424e80011e321fc40e1802d0632013401d8f2d0c661f8a026c0010fb609f43f580211e321fc4011883b04d21c9c3f78297007601a419d85e0805b1f6c32a809507b200ae19d81b48043000400e89930e8a11fc007cf1900450006000800f098e1dea007c77b0042070c18c800f062600ac00081a9161e009423d803b12d61a04319802d099209ec0e780231c06318c6a38e09019e216c3a58e068043003c015800103521cac78c901901ce4092007c02b0002032c0d440018042032c000800f1e321332007c02100a61dec0268051001e00343058e9f00ea00745c58e93161e47a4265807f211e25240e1802500020b74777839700460b0c0e28077143e18642dd88ab11a203bc34e407f91ba00741024053953a0082023c04917fe2e2c4ec402185da0004015805309a6011c3a288dd099a0534012803b00fe02041b983750c3a00841df8a04810307542ec80d91dd605f4150407f8056053401280010fe20e5c9d082c300ee3bbc8cf8409057203bc2c140538f22011e01587ef0ef6014c265804680a7008c176848c808f070c01d83191e5a18cc1768224805700ac15682ab1e32007465180398b6642440f483a90a463f8a015cf1900460aac259814d004a052c01c803b0caa0aa41578001003a011c05f91ad130e1334304892705a600ac58187451dde242c28f899307420b2c04080ef077e28d454d83e3150d011e15584b3029a052c01c865505520abc10786670912014c3a2831b008d014e01180250076007401587f10e0a0dd41b987570dc60a842b78478808f00ec15584b3029a009401c82a9055e000438589270fe203bc1ba83bf110d00e686c860b0e460284264808080031dec2e484c30ef6011c3f784c11e5a1dec0e1803b00720b74011804709820c6431986a111aa22b408980010e6608940168e8d0086013430580251d3e26042df827b26521d2c7018c631a8e3ea4703843f019e0744055811d136500e602390d9008e0004006877b0982070c01d83190c660edc01182dd003a01fc91591ad1312053435087570c12009402993db11aa43c40c4861d007222b40108373077e478c503407f8ef60004023800d235a2624304814d00a605f49ed87f0800301fc02380010632070c01d86330fde3cb41768a9d044901fe260877a80030aac10782ad055e11dc000807f0632031e04f81c280030ab4157820f055611dc000807f898212fc6514001808e0abc15482ab055a01fc2bc84ab0ce2000486c82ff0f02083c23b82dd06321dec0a681c309861a8401d80390fe22354169810d115a0cb441591e30efe0c0c1b2409f8c6600ea03fc2ad05560aa4157820f008e16bc00e84b70a3214a428f8439245646b42ff807f0e8a1c4203fc57f12220b6a023c4bd0ef5007600e80c30b3616842b3874d00fe011c04f80ad8c1625f204fc023107621840a680c680ff1d3400e80c30b36008c2cf85a1201e182441d91ad10c1011e00e802505061d443a680c30b36008c2d0856b008e20ec4308c4d1b76195415689871b82110418c908f03ca213c04f8710808f0074012827b0ea21d34061859b00461684399807f008e43643f78e0d1fba25e421e896b06261b046a4407fa1b2170a023c01d0e9a030c2cd80230b42)) (q (ReplayFast.packedGroup 6 0xdcc0bb80bf00d20fb4130883e817f2aa454a83c302ee008c1bc81b705ee1c5c2f6830b11ce1c4c4208363074e2b7c1ed904681130dd40408a430386151426e895500462a5418081a9034a0ed404d80690e4e0dcc0f881db02ce43c41c98f51017a013c007802b017e0384385839f00760614586810081031274040403180ee00c42a28bc0806301dc0f9805b148200e4018806900ee016c2ce81f3125607fc04d83bd02de041c012808907e6042c07181688217008c195839f000a3dfc0c487f6820f41c401180e9017e0224083839f1efe1c0c09e410781d2167483882630b96123c27e40bf94f6042c0a78107004d00c626e807700b6167483881f3125607fc01c809b02de02fc1f687fd032a00c453d80e90216009a0cac59d09ba0fb43fe872d0de616c48388089122220ac1cf8f85032a13ec37491bd0ee505be01182dd03b600ec0e18259004a088c0f040bf8b3a41c4011816704b2009404483f3122205a400287e5017d05a62ce81c50fb5059e01c90710046098407487930b96060409ec6590dea072c1dc409f83fa07ec0f78a43021e05a404d809f008e076c09e829d12aa068c1cb814f00d203940748ee10332094c51781c2827b07bc52181a302dd027e0b481ef1486068c04f816715520fc47858f83211215dc0d3813c82cf027c0d18167034f010c01f800d072e078c0a6832a82cf05a404d809f0b2a07bc52189550346008c1cb8ee100d2094c7e388f911d2490a09ec6ed03420fc42d9895506e225043b089e30e1a018204fc1ef148607ec08781db007601cc0b4809b12aa068c01191cd1376471414e8069033a06440db81c3013e058c5298041044e3b8409e83db04a6404c1ab834111f61f4c2db883d0a12069a04fc1ef1486043c4dd8069239a0a740b4809b12aa008c0b38199145e17b457988e71dba027c770887715be19e480e809082cf05a404d81ef1486043c4dd80690e2e473414e8191033a076c0398955004603a401981d50c662b7c4228fa70aae452c0b38af30f36177c10f8ee082d307bc52181a30046054c03481e3021e473414e826d04a63f1c47d87d702d2097c01d80730322043c8e2800112aa0f5c0d38091011614dc11382c7004e2b9c0ef826301c24af400790f084bf07bc521815300d209b401181a303c6043c8e6829d04a63f1c47c886f04be00040a780c301d20664241840504d200ea136c1ef1e9e290a0b4c16302d23d4457342698b26070c0f78a4302a601a438e81b7004643c457384db0f72125c0888ade84bf00040fd81da84b300041e2809a84af271c0f78a3f03f604ae13f8ae50386043c0958f1913762a945718069145e01d4568425584fe16d418983c30141093e54d867f15210936305817504c9092624780c8848b186c06e4231878a285204ec061013902160ac81ad0666294a034c069010904ae08791cc813f043c10e83f71f1501a603481fb141101a60958ab900d209fc55f4069838627040958ab9013e2adc0348a08813f04ac55c809f156a12ec5598249048a026c3c1871510e2282204fc9c1013e1b94118409f8cfe0214124824501361e0c38a93571fce23f409888d1013e1a7a124c12b1572091404d808504922ad489b83091565092609580d5157109160958f19157104ae0958a08846f043c072814e825701dc0954085810a2ae411b83ab147108de042915a8297052c0124233832e0872042c03b00f201d4559822503a2070c55a827f1e32021455f423186e62a7a115c105058d089631981c28447161c8df410b83b6042c0a74221816a07840d8421d87ee043c0f5421b8a7a01e2109c12114ed08260308096824b04941754207824a3ba209fc125027d025e0928096840b049426941e7824a0ba20f2c1250ef500ce01982588223044412c409181220962045c08b04b1078616f825881d303a412c41dba55609620eac4bd04b107462618258828b051412c4143828609620a6c14d04b105260a482588227044c12c410f821e0962084c10904b1042e0858258820b041412c40e181c20962072c0e504b1038e07182588113022412c4107820e09620e7c5911fe90726399830e838b00042b941bb89ca10ba0d9c00107b906ae154833a8353000414c41a58e660da20cdc04b08490626000824c82eb0004104417380020f9a0b0c00112cd055e00083d281a70004069415580020a920a9c00112ed052e0008220828300043af413f887a135209dc43d083904e621e8422826b105c18c413389720c62097c457063104b622c8318824f104c18c411189820c62048c0910631043622883188207112c18c40fd882a0c6207dc453063103ce320831881e3118418c40e788aa0c62045c08b0631023604683188127024c18c40d9886a0c62067c433063103362a6831881971e0c21540bf800206aa05ec0010dd502660008098817310dc96b408582ca0b1404240b3843a208c125858c816307ec4e340ab8a3e48ea050c3010335025603b85df076a04ea040c3750e3d01e603c831880ff119c2c98715092e4fe40e493e280f3132c12c407589920962034c5b504fe420c288830101360f0c08b405387860e42026cf190135012609986ee808f0f140124031800200c201cc0010cd900c601880248067131c18c402d95520a74301402b80a218448078c4f070e200a00ec01d18d900861e0865a803b) (q (ReplayFast.packedGroup 6 0x2472058c005078d028600280d6813f00145084095800a2852046c005140902260028a0e810f00145094081800a26ba03fc005143501de002891e80d7001448d4067800a276a032c211041e206c03484d900ca0df41bd8df280cb0844107881b00d21d8c26c405b840614fc09c4053800a280498b81d280931f1c35a8d6b064236fa002c05b009201a4002805300ca16d405083b500ce26f40fd807480cf012403280050b6a014c05083b10b32027a024c05300fe0124002809500ca16d4399806b00ee016c0d28067137901de02480950102001402980750e6601ac03285b51f9e021a024c00500a6070c03285b500ee01d402d81af1f9e012404d808783e2072203bc00504fe014c03b807f8072026a03bc065000a16d405083c3038606bc4de807f000a014c0e180650b6a02841e181af0e660d3c04a80770976215c0df83eb04ae093c39780eb01ee402446583850d39019e033807e81030fb44284053800a014c032818d010e019400280530102045c04683b1137a165c29f85ad1d2a06fc0ad4081800a095404d407f83de0722029c05300ca070c040873300d62a3c044805b1526136c54d807f1522019454d8715152621c406a800481130194399808880a70204399806b00ca014c002409f8f223e8a04ac00104b202360328089800a01ac1c8403d812600f2035c55d00090196032806b01120e22035c1f100d502260fd806b80d60206024809a80d7001403a814103a201e40358ad103b6016c399851d00ca28f4002808915a6020435e408995b610a40328a3d09b614d48188371154501ae399800503a201e4035808904fe14740468d5715c9023600281c300f20744035808904fe238c7c3844e8113070c0028add04fe238c576406b800a01d40a0807903a2076c0e1873300ca42dc3c0803b044a0204035821b03de01f451f8fb111c60bbc4318a490cf223a445e85ed00d102062cb853f09fa06049d483870db60d5485080c880d7070c00289c711c609fc4e8406580ca001403a8f191ea6026c0e1827f035e0744095808106e2043c4dd808900d248fc0db83bd0e7e0cbc47384db1e3e3fac035408983b601d429f859724e6022462583470db2006c337408983b601e403a80c90c5a08da040c14100ef01d4002406580ca0dd40fd89c506e226fc0e1805b03f600144e88f19013628bc89b806927b6271a038c06902a6026a033c3eb10a101960028f19000a0dd425d80b10386016c0d7837106ea0014184809b0b2a152403293e9023e058c0fd8913137e274411386e50e2a0f6c1f58e6b176242ac24081b708d501960e1837506e207ec0d789c9137e2744372871501962ec484d806880b709fc00240499e320012023c5d9032e0e64113802702360ac404680d900e100f60468026806318d439c402d84c201a2008cf0b00d100160338373005a02040088005013600c4011888702da0f0c41a87030de9004600880050136019c0118081110e011c01e81f303e2069401980be808f001404d8081110e0f0c01886b9031a058c1a580670046127440a80691d5e3b84119821705ee0104024403d8022290c01e81ff006500460188535000a026c0338023002203dc023811300b62b7c1ba845d0f461d04441855b10ee3eba02dc0050136019c018858f00463c0c453863d0f46027a023c0310a6a001404d8067004607fc0f88a43093a01a477f809e8023019c00881c300ee290c0f8805b018a011c0ea8ade808f01dc52181f1006214d4002809b0046022416e81db008e00ec0398064811301dc52181f100b60314002809b0112011c074814e811310a40188535000a026c039803b0c66111c431863d0f46221c040c37500cd01de002809b00ce00c403b81f301022924221809e810307fc0f9805b018a070c0338005013605bc03b80310b1e008c78188a5114e22a443b88e91f8a02049b080e9029e01cc0ea803b177228fa040c55b0e2e01a41f68bbb0be64ae451f405b88f6036c23d800500ce016c5798375017d016e03380310a6a001404d802320a6027a008c197093a07ac03483f701110016033801100b600140408a42800b025402d803915aa00445798067004607c40e1800506e603445548113268e2b7a002c09500b600e456a81c30062008c039800f007618cc3258f130d62058c0e681cb0376001434140d1812a016c01c8ad5000207c40ed81d70062101c0088af300ce163c0118373029e2aa41b280c30dca49548c0809f86ea221a04ac05b00722b540088af30002019c018858f0046025452181f103b607841b981c315520d94372811115be4d0c0dc846723a221b403480f704c2053c1518832812b019c008808081130dd404a405b80ee00e402d40118e4216c403380310aa200e47a7901912121e2c54193f70dd20dd41b9805b15aa1a1c344801101a20ce41238adf0e2206cc0b68565149a057407d932480cf027c2784031813e13c40188ae701120fa4044837502ee2a542d8854509ba026c1e180bf20e21ba420c80e3256e05e41b981071f260fb4521882b00ce0184080802504c20b440f881da820f2aa454a81770136106407192b7078616544aa802300d23abc0db871705ee41ec5da83db07ee0e34521884103e2239c92181db020d038e2ca895500461ac411a86c5127201a44908bb5036e24bc55440bf8136480c0a08ad50dd2) (ReplayFast.packedGroup 6 0x6c4117817d076100ce00c802500660fdc07f4033803202ec012401d803201840128043003a053c01980f1019201ba00ec019004a0074010c1210175007604780430032003400f8061004a11ec05d80210c4601bc09f82bf003a03c439889ab0181023e00686650526006401280bb03c600841fb8eed03ba15f418d40438032009405d829300320184012802100a2188c049813f00863b84499808e81273b74090808f8f2600ca021c09303c5008600c8025011e070c01d81e305ca08a49ef804307620082047c019020e009203dc33f07ee0192037c0390f25018601c80e6809709fc03f4019804a0c2400c84bb0b32070c01d863300f609fc2a48fb300961c2c2f48c2a80971c2c0e1803b0c6601ec63582bb01ae322200ccc57009616b401c800d0cca16f400c80e7038612ec1848599004a00ec31982e50d422354434809f011e14d409288e1010d006600c893b00c1012e0068309004a012c02182650536070c01d81250c660b948b2824517a1012e02584e109c606b41ba80cb06e60c340e9404b8612079c0124033806634840948cdc806704dc0988c9c803b389409b8cf4801b1254019800d003a01bc028401d801a182c0a580e90002039c01984950526076404b8001092a00cc012879302e612ec06b801c801b02b4074848909260004073849500660094311883b04fa19540b0804b04fa2e2c006804106560e841a4404b97160c4c37f870d009503a6019802501a6055439280db03860b8c34a82150075039e2ae8022819304fc76e80ba80eb127405d403383ca009601c81c3006601d401282dd029a03240ed40258066070c01d8633013601d401181d5004a03a404f809501ce43ac039807d114a053c04087e910ee03dc08793231dce019c03f867906e622f4046931300d1039e011809f012a03b487540258066070c01d863301ce075403a802510ba052407e405180a206d207ec24d0951039e01c80e703b619940ea809b01fa3e7408186230bfe1c2c30941038072026c07e852d006503f631781c300ea008c0ea803301fa025487580d705e103f638585ff01ce03a40ed82930cca01d419a833f204a05da073c62f00ea075401980e71166009601280010386008c04d814b046243ac45588d10d3219e44d680d681cf01bc0e1803300ea0b740a680c9804a0004011809b0076088c118406f8bfe055c0ba806e81570d04153409782ea175a025c0610196025a00fc04b04fe00ec78c801f0096070c03c82e501aa0c2404d804f8112027c980807e809700ec064801f025e04b4015804f05f6012c01180b31606040c07380fd020a123c10286ff015614bc0cb81e2820b0ae407fd2ef03c503f6090848f0409013e025801f041a013c15982b50562032408181e9044e15ec09384b70409032605d804a809f00ac027804b0046070c17280c91b2e078c381832501950326015801f025a04bc02581c305ca054402780c91872078c19080cb86ea036a064c02b003e04b4097804b03860b9400d848f02a2013c1258d4f0642078c06d86090cde3d7c0cd8050809f013c025801f025e040c096802b0196083406481e3161a182409184dd2792006c49d40c9825a04bc02780cb041a0acc15880c8819706d40f180bb017e011a025c01f025e04b4015804b03b606d2036cd7d1a22330c2fd80ee8097007c065813501fa012c01d8033025e040c09680e70056076c00d806d1e7a313c337406d89ba083458680f50522006c02880e1004e01b454540cb803e00cc832801f006604b401581db00a246dc0cd80ff0ba208e400592828097007c019812d005618340658ea503b6012a07fc36706c208842fe40cb803e00cc27b803b025e040c09680e7005613747a8921100461c0c29388192361012e025805183561f6a022cd2f025233ea00fc09d019603fc00f80510056012c02287db0c12123c1039139027605142a18f511e7a43d4245856b096e14ac816401f80a200ac30693b90fb6123c00f40ff813a0114065805101fe076c103813f055a0abc8088fa903c503fe022804b00a2123c0a78207022644e200fc20703b5005600f800d002a078c14f80ba81b307dc03340cb809e0272064c90f01750276304824880a33c640e1805103b6027402882dd080a00ec319807b10ca040204ec27f02c9016e0fa806680a300ac24786090192012c135402b90060dd402d900f0c220144015820b0daa026c06c8081012a14ec3f8809d06e20a7419883870ad215ac81180ff019601fc372818e81ff3a1c137409d8fe2078c1b8809c81f7044404f40f987aa01a204ec3eb0139036602d900f0b2e0e1a04ec1db1f1e043c844819f0c75016e0288611013a016c07d409d86ea1fc404e8289020e03a4028820b01b224d40de81052579036608380f9041601440848b8b00a2184407f820b245e29b40bf9391004e14bc09c80d881f3014428d861101f200ca084c015045502761ba87f1020e03a45c580510c2203fc105817f021602740828935021102760a7809d0065042607f8b8b01d20144308817f0212082c1158a7482130184084814e8217199449d410786ea078a080c4450a0a112207dc30901f304e48fe922f1e7d02660c68098800b00148b840ef800a45ca075c00501f1038e002835281b7001450040d7800a03ba068c00509a1032e002919e818b00141e440bf800a)))) (q (q (ReplayFast.packedGroup 6 0xdcc1ba8045005a05dc00a8046806f002400e8017008204dc713829b051a00e401b80ca8073039c04d87f10072004e009806f00f6154c478401d84fe002400b8041007e007406d83710136164409b80e7011a01fc372871502961ce406b88f1003e3e946258087165e035200ec5ad01ce026c00483130126020413f807f0e2a05ac04390a90b2e007409d403f8012005c020809b0b2209fc1b98375007e032a020c1370d5a1ad43c4829b047e1a9a01fc0e70136011403f808d174e00f40334037809206b40a34017823e0484073809b0012005c005822d0b2209fc006808100fe1c5439c88ed100e04d406a402f826e076a00bc11f0242039c004800b03c600ba005c55106e60dd406582390016005c90a830d0faa1f740298420805f048409b81db01ce002471686ad17ae2f543f887930dfe1c3471a806106e20112013c0e70012481408d8027114e00bc01ac0890076048409b80e70136006c04a812301fa04748f191a50fb21824298808701021f3c1b993f100ea0612017c089001200bc06184ed026e00c600f8c4b010d00be04d859101ce030c06a809f08ce00c438a804a804f030c04d81cf0111004e38b86e101110026073800906860dc438187050df62e2c3838013004e00ec05981211c69009e009800906861c0c37d837517161c1c013803f04120522013c153029a054c16e809b0da60dd40f380810402045404a801981aa0032009c0090daa0d0c1b887030e0a1c1c5ca80131b4200ec60a8b95047e08945d6812100e9004e60a8b1d049600ea004c009004e0064009870501a6076c00f91a1001d009e00486d10e06039c0098019004e457416e86fb0e0e026c06d803b10523bf40978115021203f4044809500fe16440998125013e04342019328801325440044027a2ba2e543738b6b0642036a00cc1370c0e042407e801301ce063438287030d62176c4a281db05ba026c01d80890b2201fc006871508ea1ce447788d101b2089406a8267001e4d9c25b4013826e181c07e801317fe006a009c7070df604dc07387030e0a181c084801f0026026c07e86510caa047c96792f3022a054c8ae8155236646842b5802f008a0064044807f012a3bf4092852f013e12bc0a74013827a2f62007c15b009d002630380fc800f000c02e803b0012001c0018105049a090c0a18d0b05823412004c007018e022c0f08091026e083c07b80790fe2471434640078c5e04dc14a824d051a0142001c137052a0934146862f00a204dc1468003049a007c6c885f5052a031c09b8caf003e364401b81431a0e029405087b710b202440f08079081a008c3f884e51b2e47140c381571a6613ac6ca4003826e0a54146820f0006001c61281430076089411f809103c201e465f87f1057a243a003c137051a000c14a801f19ae1104125918900b2015c65f82bf192d000e00185f7049a04dc146862f003e001c00485f70c5e0344075800505f60c8418a83231872319c637815906b63b7a004c003014a00ec1268137051a18bc12582fb057e30c2003c1510cb6017c3b684d701d5000e09b8295049a0a34001815302ae001c78c8012800f093409b8295051a000c0a9873302ae00d42fb8007014a031409b828d06260c8418a8009028634846808023035a010485b818a8013050c68b81591a01001e09b828d049a0a54001815702a617dc0758005044a08fc189831503c2001c6e880790045001e31783770dda0d6c1b380cd01322f145e3852e800717dc1268137051a18bc00180a501de03ac1898225047e07841bb80cd000e0c8c18a8dcf06b63842003c6f70df2057c08680f4800704dc146800302861002001c137051a003c06780350bee050c68f832304ee00143fc80a30006001c42680091a0202c40208137051a083c1838d0d00c60af40138d1b02b20dec68b41578e96054a067c1431a3902665a180cf0d9e1b0c04c404f82ae007c1338028801b070c006804e82b700341034157801a0812007c00d001d0556006837e82a700341aa414b801a060a0a2c00d04d50506006838e827f0034194413d8432070a09dc00d146104e62b681c2826f00340a0413584a2070a099d1bf038504c69fc81c2825f0034226412d8cae070a095cb9f038504a61ce81c2824f0e0c0e141258fda070a091c00d270504860069210823f0034901411b801a482a08bcdcd0385045600691a6821700348584109801a43d2083c67b0385041634981c282070b940e140ff8cfa070a07ec00d0cdd03b634c81c281d31a740e140d98d42070a038c71d0e2a01c2064c3730101022600680888183036404a40758c56452405b406980ea01a205cc90900d102b61bc814a812f22f4034405586f20152049c3790689023e1bc817080f70de4240406f86f20672032d3db00d101863ca8068808f20fc034404586f20ec2021c82700d100f69ef8068807320c4034403386f24c92012c7e100d100760e0806880330eb4034401587da01a2006c495001a19a401c801900c2009400e8015056e0aec01980bb03c601ec776857d066d00ce00e8015056e006403080250f260194019813f0176078c03a81150bb2089c0cb803c8067005400c80210049005601d81c30032018401280330f260054099846f017218cc06e8044802b007400c8033004a04fc05d89bb238a078c05f8015032e011c01ec0b5007a) (ReplayFast.packedGroup 6 0x15dc9eb400f811200040038023012a161478188a51e3e3f1c007808c802702242c28467022d00060448005002600f43ac8067013600040168015010e162c0038023012a01a48d281390a66076c452809f06e620e4089808d01c61b940c98f210cf20b5411687c8802b001404d8001003e43c2009c0090101003e00480c8801b007c05b400b81121ac436684a5010d00260018f19018202240038023012a14ec08e88a51e3e01c40048131013d0026011933f00ca3f1c14e4007809a00163998003800a182c084813700560a6c12682a30416002c001812101ce026c004800f010e00ec91786b9001a354406580db0ffe1c34040821f06620dc4112807505aa001c19e805a801f001409b802b0c16002491787ce801b0224015820b0d72036c065803b245e0dc410f83310102040c0468191000e0894203849f19e6380c12e913f1c79001e1b88079019a409403a833d05a9001609b801f001e001c00686790016048409b80e70076004c00d8005052a00643c9801501b60dc4812801724f23aea00ac00f0076004c00d800501ce002c00380190f26007404d808f002900760068679026e025a00cc149015d001600d81370fb600b4003800b0006047c04d80050f8e023c041801d0f1d001600d803b0016048406d800502be05441b89148800b036c04d8717003600ec00980030016001c00c800f024204dc07380090e6e01bc04485a5000a00d44528f1f00422e2c003800d0cf2002c09080e71712370438687930dfe0dc481283f71c6a043c16c40218476036c1b89025011a043c7e3806d00fe149c10e4005979e388c6c98cd901b20084002401b801e00ba00cc5fb0bf236e2009c00f001a09fc0e880d6801f001c006800b000604dc073809b0012022403580770076040c06c88cb119a235478f88e9115a003c625827f010e01fc35b86b30d72041c07f812d01b6173c1b88849011a3f1c058400f826e02548d2800e800f004c06d800d001604dc1ba8371003e00ec11280cd020a048404d8075000e020410080190129001e09b800703b6005e00d87da80270034082800b0006047c09b809b00121ae400b8609005200940078013004d00961898009004900a600b86090136000c35c800b026e00240078006802f026c00186b906260034082800b023e04dc00480fd0caa005c0078013004e009602280870a861f3c79b802501f20d6490c4027826e076c34a4013826e1ae40078323063a00a40138012805300bc36f4027810a48641ad83ca801b04dc00f800b000604dc04d8009001a00a406d86b9001d0036017800c8043234423e80a711310036004809b01ce000c005800d026e0a540a28609004e036c010802980520dd401d81e30206089400cc27f003100a61ba837103c6023413f807f0dca04a2010c027000e03b446588d510ee22b44348021234a032c04a808100f2074401d812b013d009e09b86b9001e001c07688cb11aa21dc45680218112021c625809521d643a4088850513ee027a007c0871896150c27f8021001d007618e870e802b002c0a482f4801b1f6c00680150136000c35c83130016047c00480870a86005c27f8f37004e06d400e804501f2010c90c4027829200860d681e2803b002c17a4017826e007a00ac09b00061ae409b80090061003606d800b024204dc073809b001a042430480170112164404487db06ea0dc401d808100364524293862b0052005403e8225013e323458b86ff0e1a096a00dc1490369005e3ed80c301ce002400b801d10de006a00ec0890136164409b883308ce027c1ba80d503c5003604d80890b221f6c061800b026e039c004800d002e006c437883308ca119c04f8267096e0354085800e8037233407481030075005e00b886f119a031c076401781122bfc2418087080a4fc462581e2801b04fc073809b0012003409b80890b22005404f87db01ca038408982d707b6005c436886f1e3e229c96490eb00fe09fc04a4017811202743ed80c3026e2bfc419808708ca046425b817b0a3213fa00ac467203a231c419400d813602242c8800b024204dc088809f08ce007c419886d10ee41e407b8371019a01d416a400b826e048c00592050236006a005c1230c9e179c2ff8121026e026c06e870b128a002c16e81db001a099c06a80212651002e09081230caa193c2f385ff0e1625143228003026e039c04d8009028a15d401587cf010e01ac03b807f0d6e1acc0e38895113603fc33b80a9215d000e01d8089004e048409b80e70012000c09185ff01ba1954327870b183e33fc60e81ed1cae38342ea80a91bd2448c40987bb001637142ba829b1ade38b40819302801708f40788c908007026c2c880e70006040c005827f00fe1c5439c88e70262074404f400b8006040c013813701ce002404a8015002e007c0058de30476090400e8dbf1916129430580ab00271f3c043400b8012039c72a870d18261ad437485b1023e04840058e350fe2004c030401d8d6a040c00a823b048236fc645824d03c200e200bc2dd027e040c08f8121026e04141128243000e03343ed81410c1600ac327894b00ea379a00ac09501ce026c3c9807f1caa049411280fa800704dc0738009002e007400187931caa38b46f4829b047e3712001c009003a005c0208037002a000c01c401381ce004c04d400383c6000a00ac11f026e)) (q (ReplayFast.packedGroup 3 0x39c406f4005800e000403f8009000a02e404d40098112019c011809503ee02042c2800100fe0024781853911523f140058073007608940808407010e0fa41ba809b008a049a005c067012a008c0fb80810aa2000403f86e9017e000c1ba9019001600cc34481b28013019c04a81f70102154405d800100fe02fc0f080ad001a03cc001855106ea4064486803320f500060008007012a004c04f800f0012019c0fc8110801302240008007012a004c04f800f04ce16bc2c28023000602fc00480810eb2065c00a808d00aa1b948498533010e02f43b94015801202040cb8001000e0254009809f001e099c05a85af0426) (q (ReplayFast.packedGroup 2 0xc00280011e9e01fa004c089012a008c000807f10f221dc47488a5234a0474043853b07d2020404d8375008a41b2002c007000a0234004809f04ce022404a858500463c0c4548fc5084e000403f803b044a15c404383e90005002604480950046109c0338193000201fc00183e92032021c33c84db0a66) (ReplayFast.packedGroup 1 0x2019c0038004800302240038003000201fc00883f5274606840f580090cf203dc83c84b1013d00160eb82fd0007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33913 : (runProg 6 (evenMask 217) (s33913,get4 s33913 0) p33913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z795 16),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6597,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z7611,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z163,Z3688,Z163,Z163⟩,⟨Z1109,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1109,Z1109⟩,⟨(R Z1965 u40 40),Z6854,(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z325 u23 23),Z3886,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1287,Z5970,Z1287,Z1287⟩,⟨Z2206,Z7041,Z2206,Z2206⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z501,(R Z4768 u84 84),Z501,Z501⟩,⟨Z1477,Z6314,Z1477,Z1477⟩,⟨Z2329,Z7410,Z2329,Z2329⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,(R Z5167 u78 78),Z927,Z927⟩,⟨Z1780,Z6713,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7666,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3741,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u118 Z1139 118),(R (R Z5663 u32 32) u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2015,Z6903,Z2015,Z2015⟩,(R (R Z2866 u40 40) u54 54)⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1324,Z6034,Z1324,Z1324⟩,⟨(R u107 Z2233 107),Z7117,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1509,Z6368,Z1509,Z1509⟩,⟨(R u109 Z2363 109),Z7442,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,(R (R Z5271 u32 32) u96 96),Z995,Z995⟩,⟨Z1853,Z6782,Z1853,Z1853⟩,⟨(R u124 Z2668 124),Z7775,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨(R u87 Z1187 87),Z5745,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u104 Z2082 104),Z6950,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R Z2972 u60 60)⟩,⟨⟨Z385,(R (R Z4476 u32 32) u96 96),Z385,Z385⟩,⟨(R u92 Z1347 92),Z6102,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2270 107),Z7206,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3183 u54 54)⟩,⟨⟨(R u109 Z663 109),(R (R Z5002 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1537,Z6442,Z1537,Z1537⟩,⟨(R u49 Z2490 49),Z7482,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u104 Z1882 104),Z6809,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u118 Z2768 118)⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨Z1214,(R (R (R Z5770 u32 32) u96 96) u120 120),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6987,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z455,(R (R Z4584 u32 32) u96 96),Z455,Z455⟩,⟨(R u92 Z1391 92),Z6202,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2312 45),Z7263,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3234⟩,⟨⟨Z764,(R (R Z5076 u78 78) u84 84),Z764,Z764⟩,⟨Z1588,Z6500,Z1588,Z1588⟩,⟨(R u113 Z2514 113),Z7558,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1743,Z6610,Z1743,Z1743⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7626,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1122,(R (R Z5598 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u118 (R u104 Z1972 104) 118),Z6875,(R u118 (R u104 Z1972 104) 118),(R u118 (R u104 Z1972 104) 118)⟩,(R u87 Z2831 87)⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,⟨Z1301,Z5978,Z1301,Z1301⟩,⟨(R u43 Z2214 43),Z7073,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z508 u78 78),(R (R Z4795 u84 84) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1483,Z6330,Z1483,Z1483⟩,⟨(R u45 Z2333 45),Z7418,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3278⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R Z933 u84 84),(R Z5178 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1789 43),Z6724,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z7681,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1175 87),(R (R Z5667 u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2021 u40 40),Z6912,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z355 16),(R (R Z4213 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1328 u28 28),Z6050,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2238 107),Z7142,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u92 Z594 92),Z4888,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1515,Z6384,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7456,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R (R Z5276 u32 32) u96 96),Z1002,Z1002⟩,⟨(R Z1863 u40 40),Z6788,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2694 49),Z7789,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z256,Z3825,Z256,Z256⟩,⟨(R u87 Z1191 87),(R (R Z5756 u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u104 Z2090 104),Z6962,(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z2978⟩,⟨⟨(R u104 Z392 104),(R (R Z4556 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7226,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u118 Z3193 118)⟩,⟨⟨Z679,(R (R Z5015 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1545 u32 32),Z6458,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u49 Z2495 49),Z7500,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5381 u32 32) u84 84) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1899 45),Z6820,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u118 Z2778 118)⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R (R Z5775 u32 32) u96 96) u120 120),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2174,Z7006,Z2174,Z2174⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z472,(R (R Z4741 u32 32) u96 96),Z472,Z472⟩,⟨(R u92 Z1395 92),Z6226,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2316 109),Z7271,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3239⟩,⟨⟨(R Z774 u80 80),(R (R Z5082 u78 78) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1611,Z6522,Z1611,Z1611⟩,⟨(R u113 Z2518 113),Z7566,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,Z6652,Z1768,Z1768⟩,⟨(R u113 Z2558 113),Z7641,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨(R u118 Z1128 118),(R (R Z5610 u32 32) u96 96),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u104 Z1982 104),Z6883,(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2845⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨Z1306,Z5996,Z1306,Z1306⟩,⟨(R u43 Z2224 43),Z7090,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u43 Z522 43),(R (R Z4839 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,Z6344,Z1493,Z1493⟩,⟨(R u45 Z2337 45),Z7427,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z962 u23 23),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1815 107),Z6736,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2635,Z7700,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1179 87),(R (R Z5708 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u104 Z2032 104),Z6935,(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2946⟩,⟨⟨(R u16 Z361 16),Z4236,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1335 92),Z6058,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2242,Z7189,Z2242,Z2242⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z613 u80 80),(R Z4915 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1519,Z6404,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7461,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u28 28),(R (R (R Z5342 u32 32) u84 84) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u104 Z1870 104),Z6795,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7817,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨(R u87 Z1195 87),(R (R Z5761 u32 32) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R u104 Z2098 104) u120 120),Z6970,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z406,(R (R Z4568 u32 32) u96 96),Z406,Z406⟩,⟨Z1373,Z6150,Z1373,Z1373⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7237,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u118 Z3201 118)⟩,⟨⟨Z688,(R (R Z5020 u32 32) u96 96),Z688,Z688⟩,⟨Z1563,Z6474,Z1563,Z1563⟩,⟨(R u113 Z2506 113),Z7511,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3420⟩⟩,⟨⟨⟨Z139,Z3674,Z139,Z139⟩,⟨Z1096,Z5443,Z1096,Z1096⟩,⟨(R u109 Z1924 109),Z6828,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u118 Z2782 118) u120 120)⟩,⟨⟨(R Z297 u78 78),Z3878,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1230 87),(R (R Z5781 u32 32) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2178,Z7014,Z2178,Z2178⟩,(R u107 Z3041 107)⟩,⟨⟨Z481,(R Z4756 u78 78),Z481,Z481⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6296,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2321 109),Z7398,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨(R u16 Z779 16),(R (R Z5087 u78 78) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u87 Z1615 87),Z6532,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2522,Z7577,Z2522,Z2522⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R (R (R Z5155 u32 32) u78 78) u96 96),Z906,Z906⟩,⟨Z1774,Z6702,Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z7655,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨Z1133,(R (R Z5615 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u118 Z1988 118),Z6892,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R (R Z2861 u40 40) u54 54)⟩,⟨⟨(R u87 Z342 87),(R Z4148 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1314,Z6012,Z1314,Z1314⟩,⟨(R u107 Z2228 107),Z7109,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z547 107),(R (R Z4860 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1498,Z6348,Z1498,Z1498⟩,⟨(R u109 Z2357 109),Z7435,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u84 84),(R (R Z5258 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1828 107),Z6752,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2652 u60 60),Z7710,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1183 87),(R (R Z5712 u32 32) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u104 Z2076 104),Z6941,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2965⟩,⟨⟨(R u16 Z370 16),(R (R Z4332 u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1342,Z6072,Z1342,Z1342⟩,⟨(R u43 Z2247 43),Z7194,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1527,Z6418,Z1527,Z1527⟩,⟨(R u16 Z2454 16),Z7469,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R (R (R Z5363 u32 32) u84 84) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u104 Z1876 104),Z6803,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z269,Z3847,Z269,Z269⟩,⟨(R u87 Z1199 87),(R (R Z5766 u32 32) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2102,Z6977,Z2102,Z2102⟩,Z2991⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1387 92),Z6182,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2307 45),Z7247,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨(R u16 Z726 16),(R Z5058 u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6492,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2510 113),Z7536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3436⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨Z1101,(R (R Z5465 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1939,Z6848,Z1939,Z1939⟩,Z2787⟩,⟨⟨Z309,Z3882,Z309,Z309⟩,⟨Z1267,(R (R Z5788 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2202,Z7029,Z2202,Z2202⟩,(R u124 Z3079 124)⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨Z1466,Z6304,Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z7403,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3260⟩,⟨⟨(R u16 Z786 16),(R Z5096 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1621 u96 96),Z6582,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2530 49),Z7600,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5127 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6598,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z7613,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,Z3707,Z164,Z164⟩,⟨Z1112,(R (R Z5471 u32 32) u96 96),Z1112,Z1112⟩,⟨(R (R Z1966 u40 40) u54 54),Z6855,(R (R Z1966 u40 40) u54 54),(R (R Z1966 u40 40) u54 54)⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z326 u23 23),Z3976,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1292,Z5972,Z1292,Z1292⟩,⟨(R u43 Z2210 43),Z7044,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨Z505,(R (R Z4774 u32 32) u96 96),Z505,Z505⟩,⟨Z1478,Z6316,Z1478,Z1478⟩,⟨(R u45 Z2330 45),Z7411,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),(R (R Z5168 u78 78) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1781,Z6718,Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z7668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R u118 Z1140 118),(R (R Z5664 u32 32) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2017 u40 40),Z6905,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u49 Z2902 49)⟩,⟨⟨Z348,(R Z4169 u78 78),Z348,Z348⟩,⟨Z1325,Z6042,Z1325,Z1325⟩,⟨(R u107 Z2234 107),Z7119,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z565,(R (R Z4866 u32 32) u96 96),Z565,Z565⟩,⟨Z1510,Z6370,Z1510,Z1510⟩,⟨(R Z2381 u78 78),Z7443,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,(R (R Z5272 u32 32) u96 96),Z996,Z996⟩,⟨(R Z1858 u40 40),Z6784,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7777,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R u87 Z1188 87),(R (R Z5753 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u104 Z2084 104),Z6954,(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u104 Z386 104),(R (R Z4514 u32 32) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1348 92),Z6110,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7215,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u109 Z664 109),(R (R Z5012 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1538,Z6446,Z1538,Z1538⟩,⟨(R u49 Z2491 49),Z7487,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z5377 u32 32) u84 84) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1887,Z6813,Z1887,Z1887⟩,(R u118 Z2769 118)⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1217,(R (R Z5772 u32 32) u96 96),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7001,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z459,(R (R Z4586 u32 32) u96 96),Z459,Z459⟩,⟨(R u92 Z1392 92),Z6204,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2313 109),Z7264,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3235⟩,⟨⟨Z767,(R (R Z5077 u78 78) u84 84),Z767,Z767⟩,⟨Z1591,Z6502,Z1591,Z1591⟩,⟨(R u113 Z2515 113),Z7559,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5142 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z6622,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7631,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z1124,Z5603,Z1124,Z1124⟩,⟨(R u118 Z1975 118),Z6876,(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u87 Z332 87),Z4008,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1302,Z5982,Z1302,Z1302⟩,⟨(R u43 Z2216 43),Z7079,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z509,(R Z4798 u84 84),Z509,Z509⟩,⟨Z1484,Z6332,Z1484,Z1484⟩,⟨(R u45 Z2334 45),Z7420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R Z5182 u78 78),Z934,Z934⟩,⟨(R u43 Z1792 43),Z6726,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),Z7686,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1176 87),(R (R (R Z5668 u32 32) u96 96) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u104 Z2025 104),Z6916,(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z356,(R (R Z4214 u32 32) u96 96),Z356,Z356⟩,⟨(R Z1330 u28 28),Z6052,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2239 107),Z7143,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u92 Z599 92),(R Z4894 u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1516,Z6394,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7458,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3601,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z5297,Z1005,Z1005⟩,⟨(R u104 Z1864 104),Z6790,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u49 Z2699 49),Z7790,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z257,Z3826,Z257,Z257⟩,⟨(R u87 Z1192 87),(R (R (R Z5757 u32 32) u96 96) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u104 Z2093 104),Z6963,(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u104 Z395 104),(R (R Z4557 u32 32) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1360,Z6134,Z1360,Z1360⟩,⟨(R u107 Z2275 107),Z7229,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u118 Z3195 118)⟩,⟨⟨(R u16 Z682 16),(R (R Z5016 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,Z6460,Z1550,Z1550⟩,⟨(R u49 Z2499 49),Z7503,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R Z5384 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1904 45),Z6824,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u118 Z2779 118)⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1224 u23 23),(R (R Z5777 u32 32) u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2175,Z7007,Z2175,Z2175⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z475,(R Z4747 u120 120),Z475,Z475⟩,⟨Z1397,Z6230,Z1397,Z1397⟩,⟨(R u109 Z2317 109),Z7285,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3241⟩,⟨⟨(R Z775 u80 80),(R (R Z5083 u78 78) u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1612 87),Z6526,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2519 113),Z7569,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R (R Z5151 u32 32) u78 78) u96 96),Z883,Z883⟩,⟨Z1770,Z6682,Z1770,Z1770⟩,⟨Z2575,Z7642,Z2575,Z2575⟩⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨(R u118 Z1130 118),(R (R Z5611 u32 32) u96 96),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 (R u104 Z1983 104) 118),Z6886,(R u118 (R u104 Z1983 104) 118),(R u118 (R u104 Z1983 104) 118)⟩,Z2847⟩,⟨⟨(R u87 Z336 87),(R (R Z4082 u32 32) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1307,Z5998,Z1307,Z1307⟩,⟨(R u43 Z2225 43),Z7098,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩,⟨⟨(R u43 Z531 43),Z4844,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1494,Z6345,Z1494,Z1494⟩,⟨(R u45 Z2338 45),Z7429,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z979 87),(R (R Z5212 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1818 107),Z6739,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z7702,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1180 87),(R (R Z5709 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6937,Z2038,Z2038⟩,Z2952⟩,⟨⟨(R u16 Z364 16),(R Z4262 u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1336 92),Z6066,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2243 43),Z7190,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3158⟩,⟨⟨Z618,(R Z4916 u78 78),Z618,Z618⟩,⟨Z1524,Z6406,Z1524,Z1524⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7463,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨(R Z1015 u28 28),(R Z5343 u84 84),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1873,Z6797,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7831,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R u87 Z1196 87),(R (R Z5762 u32 32) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R (R u104 Z2099 104) u120 120),Z6973,(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4569 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,Z6162,Z1377,Z1377⟩,⟨(R u45 Z2299 45),Z7239,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u118 Z3202 118)⟩,⟨⟨Z689,Z5023,Z689,Z689⟩,⟨(R (R Z1566 u78 78) u96 96),Z6476,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2507 113),Z7517,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1097,(R (R Z5444 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u109 Z1925 109),Z6830,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u118 Z2783 118) u120 120)⟩,⟨⟨(R Z298 u78 78),Z3879,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5782 u32 32) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2194,Z7017,Z2194,Z2194⟩,(R u107 Z3042 107)⟩,⟨⟨Z483,(R Z4757 u78 78),Z483,Z483⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6298,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2322 109),Z7399,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3252⟩,⟨⟨(R u16 Z781 16),(R Z5089 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u87 Z1616 87),Z6570,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2524 49),Z7587,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R (R Z5156 u32 32) u78 78) u96 96),Z907,Z907⟩,⟨Z1775,Z6708,Z1775,Z1775⟩,⟨(R u113 Z2602 113),Z7657,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u118 Z1134 118),(R (R Z5616 u32 32) u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1989 118),Z6896,(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R (R Z2863 u40 40) u54 54)⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,Z6022,Z1315,Z1315⟩,⟨(R u107 Z2229 107),Z7110,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z548 107),(R (R Z4861 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1499,Z6350,Z1499,Z1499⟩,⟨(R u109 Z2358 109),Z7436,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5268 u32 32) u96 96),Z990,Z990⟩,⟨Z1833,Z6755,Z1833,Z1833⟩,⟨(R Z2653 u60 60),Z7711,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z5713 u32 32) u96 96) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u104 Z2077 104),Z6943,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z376 u40 40),(R (R Z4430 u32 32) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u92 Z1344 92),Z6074,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2249 43),Z7197,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u109 Z657 109),(R (R Z4956 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1528,Z6422,Z1528,Z1528⟩,⟨(R Z2456 u40 40),Z7473,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1065 u23 23),(R (R (R Z5373 u32 32) u84 84) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,Z6804,Z1879,Z1879⟩,(R u113 Z2720 113)⟩,⟨⟨Z270,Z3848,Z270,Z270⟩,⟨(R u87 Z1200 87),(R (R Z5767 u32 32) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6979,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2992⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4575 u32 32) u96 96) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u92 Z1388 92),Z6186,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2309 45),Z7258,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3216⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1572,Z6497,Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z7537,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z1103,(R (R Z5466 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1943,Z6849,Z1943,Z1943⟩,Z2789⟩,⟨⟨(R Z321 u23 23),Z3883,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1275,Z5895,Z1275,Z1275⟩,⟨Z2203,Z7030,Z2203,Z2203⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z495,(R Z4763 u78 78),Z495,Z495⟩,⟨Z1467,Z6306,Z1467,Z1467⟩,⟨(R u109 Z2326 109),Z7404,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3261⟩,⟨⟨(R u16 Z788 16),(R Z5097 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6590,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z7602,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z6599,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z7617,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z166,Z3708,Z166,Z166⟩,⟨(R Z1117 u54 54),(R (R Z5472 u32 32) u96 96),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R Z1967 u40 40) u54 54),Z6858,(R (R Z1967 u40 40) u54 54),(R (R Z1967 u40 40) u54 54)⟩,(R Z2813 u23 23)⟩,⟨⟨Z328,(R Z3978 u78 78),Z328,Z328⟩,⟨Z1293,Z5974,Z1293,Z1293⟩,⟨(R u43 Z2212 43),Z7068,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4789 u32 32) u84 84) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1479,Z6318,Z1479,Z1479⟩,⟨(R u45 Z2331 45),Z7414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),(R Z5170 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1782,Z6719,Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z7672,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1141 118),(R (R Z5665 u32 32) u96 96),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2018 u40 40),Z6908,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z353,(R Z4171 u78 78),Z353,Z353⟩,⟨Z1326,Z6044,Z1326,Z1326⟩,⟨(R u107 Z2235 107),Z7138,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u16 Z576 16),(R (R Z4867 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1513,Z6374,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7453,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R (R Z5273 u32 32) u96 96) u120 120),Z999,Z999⟩,⟨(R Z1860 u40 40),Z6785,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2681,Z7781,Z2681,Z2681⟩⟩,⟨⟨Z251,Z3821,Z251,Z251⟩,⟨(R u87 Z1189 87),(R (R Z5754 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u104 Z2086 104),Z6958,(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u104 Z389 104),(R (R Z4516 u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1352,Z6114,Z1352,Z1352⟩,⟨(R u107 Z2272 107),Z7218,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u118 Z3186 118)⟩,⟨⟨(R Z665 u78 78),(R (R Z5013 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1539,Z6450,Z1539,Z1539⟩,⟨(R u49 Z2492 49),Z7488,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,Z6817,Z1890,Z1890⟩,(R u118 Z2770 118)⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1220,(R (R Z5773 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2155,Z7002,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨Z469,(R (R Z4588 u32 32) u96 96),Z469,Z469⟩,⟨(R u92 Z1393 92),Z6214,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2314 109),Z7269,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3236⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1609 87),Z6506,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2516 113),Z7560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6634,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7632,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,⟨(R u118 Z1125 118),(R (R Z5608 u32 32) u96 96),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1979 118),Z6877,(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u87 Z2833 87)⟩,⟨⟨Z333,(R (R Z4010 u32 32) u96 96),Z333,Z333⟩,⟨Z1304,Z5984,Z1304,Z1304⟩,⟨(R u43 Z2217 43),Z7083,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z4803 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1489,Z6338,Z1489,Z1489⟩,⟨(R u45 Z2335 45),Z7422,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5183 u78 78) u120 120),Z936,Z936⟩,⟨(R u43 Z1793 43),Z6728,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2626,Z7687,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1177 87),(R (R Z5670 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z2028 104),Z6933,(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 Z358 16),(R (R Z4215 u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1333 u28 28),Z6054,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2240 107),Z7144,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u92 Z605 92),(R (R Z4905 u78 78) u84 84),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1517,Z6398,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7459,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,Z5302,Z1008,Z1008⟩,⟨Z1867,Z6792,Z1867,Z1867⟩,⟨(R u49 Z2700 49),Z7795,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z260,Z3827,Z260,Z260⟩,⟨(R u87 Z1193 87),(R (R Z5759 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R u104 Z2096 104) u120 120),Z6966,(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u104 Z398 104),(R (R Z4560 u32 32) u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1371,Z6136,Z1371,Z1371⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7230,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u118 Z3198 118)⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5017 u32 32) u96 96) u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,Z6466,Z1552,Z1552⟩,⟨(R u49 Z2500 49),Z7507,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z5404 u84 84) u120 120),Z1093,Z1093⟩,⟨Z1913,Z6826,Z1913,Z1913⟩,(R u118 Z2780 118)⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R Z5778 u32 32) u96 96),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2176,Z7008,Z2176,Z2176⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z478,(R (R Z4752 u78 78) u84 84),Z478,Z478⟩,⟨Z1412,Z6232,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7291,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨Z776,(R (R (R Z5084 u78 78) u84 84) u120 120),Z776,Z776⟩,⟨(R u87 Z1613 87),Z6528,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2520 113),Z7570,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,(R (R (R Z5152 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨Z1771,Z6686,Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z7652,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3722,Z185,Z185⟩,⟨(R u118 Z1131 118),(R (R Z5612 u32 32) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 (R u104 Z1985 104) 118),Z6888,(R u118 (R u104 Z1985 104) 118),(R u118 (R u104 Z1985 104) 118)⟩,Z2849⟩,⟨⟨(R u87 Z340 87),(R (R Z4084 u32 32) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1312,Z6002,Z1312,Z1312⟩,⟨(R u107 Z2226 107),Z7102,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z4849 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1495,Z6346,Z1495,Z1495⟩,⟨(R u45 Z2339 45),Z7432,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z980 87),(R (R Z5237 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1819 107),Z6743,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u60 60),Z7703,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1181 87),(R (R Z5710 u32 32) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2041,Z6938,Z2041,Z2041⟩,Z2956⟩,⟨⟨Z365,(R (R (R Z4274 u32 32) u84 84) u96 96),Z365,Z365⟩,⟨(R u92 Z1337 92),Z6068,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2244 43),Z7191,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3171⟩,⟨⟨(R u45 Z622 45),(R (R Z4917 u78 78) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1525,Z6414,Z1525,Z1525⟩,⟨Z2435,Z7466,Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z1042,(R Z5346 u84 84),Z1042,Z1042⟩,⟨(R u104 Z1874 104),Z6798,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7848,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨(R u87 Z1197 87),(R (R Z5763 u32 32) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R u104 Z2100 104) u120 120),Z6974,(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4570 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u28 28),Z6174,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),Z7240,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u118 Z3204 118)⟩,⟨⟨Z696,(R Z5047 u120 120),Z696,Z696⟩,⟨(R (R Z1568 u78 78) u96 96),Z6486,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2508 113),Z7532,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩⟩,⟨⟨⟨Z151,Z3677,Z151,Z151⟩,⟨Z1098,(R (R Z5454 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z6834,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R u118 Z2784 118) u120 120)⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R (R (R Z5784 u32 32) u96 96) u120 120),Z1254,Z1254⟩,⟨Z2197,Z7021,Z2197,Z2197⟩,(R u107 Z3044 107)⟩,⟨⟨Z484,(R (R (R Z4758 u32 32) u78 78) u96 96),Z484,Z484⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6300,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2323 109),Z7400,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3255⟩,⟨⟨(R u16 Z782 16),(R Z5090 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1617,Z6572,Z1617,Z1617⟩,⟨(R u49 Z2525 49),Z7597,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5159 u78 78),Z908,Z908⟩,⟨Z1778,Z6710,Z1778,Z1778⟩,⟨(R u113 Z2603 113),Z7658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3738,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u118 Z1136 118),Z5645,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1996,Z6900,Z1996,Z1996⟩,(R (R Z2864 u40 40) u54 54)⟩,⟨⟨Z344,(R (R (R Z4150 u32 32) u78 78) u96 96),Z344,Z344⟩,⟨Z1316,Z6026,Z1316,Z1316⟩,⟨(R u107 Z2230 107),Z7111,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z551 107),(R (R Z4862 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,Z6358,Z1506,Z1506⟩,⟨(R u109 Z2360 109),Z7437,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R (R Z5269 u32 32) u96 96),Z992,Z992⟩,⟨Z1837,Z6779,Z1837,Z1837⟩,⟨(R Z2654 u60 60),Z7713,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),(R (R Z5715 u32 32) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u104 Z2079 104),Z6945,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z380,(R (R Z4432 u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1345 92),Z6090,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2251 43),Z7200,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3181⟩,⟨⟨(R u109 Z659 109),(R (R Z4981 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1529,Z6430,Z1529,Z1529⟩,⟨(R u104 Z2478 104),Z7480,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1067,Z1067⟩,⟨(R u104 Z1880 104),Z6805,(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u113 Z2725 113)⟩,⟨⟨Z272,Z3849,Z272,Z272⟩,⟨Z1201,(R (R Z5768 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6981,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2997⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1389 92),Z6190,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2310 45),Z7260,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3220⟩,⟨⟨Z750,(R Z5067 u78 78),Z750,Z750⟩,⟨Z1584,Z6498,Z1584,Z1584⟩,⟨(R u113 Z2512 113),Z7538,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z1106,(R (R Z5467 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1950,Z6851,Z1950,Z1950⟩,Z2792⟩,⟨⟨(R Z323 u23 23),Z3884,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1278,Z5954,Z1278,Z1278⟩,⟨Z2204,Z7035,Z2204,Z2204⟩,(R u124 Z3083 124)⟩,⟨⟨Z499,(R (R Z4764 u78 78) u120 120),Z499,Z499⟩,⟨Z1468,Z6308,Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z7406,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3262⟩,⟨⟨(R u16 Z790 16),(R Z5101 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6594,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),Z7603,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z6600,Z1742,Z1742⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7625,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z167,Z3710,Z167,Z167⟩,⟨(R Z1121 u54 54),(R (R Z5588 u32 32) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1969 u40 40) u54 54),Z6862,(R (R Z1969 u40 40) u54 54),(R (R Z1969 u40 40) u54 54)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z329 87),(R Z3980 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1299,Z5976,Z1299,Z1299⟩,⟨(R u43 Z2213 43),Z7070,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R Z507 u78 78),(R Z4794 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1480,Z6322,Z1480,Z1480⟩,⟨(R u45 Z2332 45),Z7415,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),(R Z5172 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1784,Z6722,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3759,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1142,(R (R Z5666 u32 32) u96 96),Z1142,Z1142⟩,⟨(R Z2020 u40 40),Z6910,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u113 Z2924 113)⟩,⟨⟨Z354,(R Z4172 u78 78),Z354,Z354⟩,⟨Z1327,Z6046,Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z7140,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z589 u28 28),(R Z4879 u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1514,Z6382,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7454,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R (R Z5275 u32 32) u96 96),Z1001,Z1001⟩,⟨(R Z1862 u40 40),Z6786,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2692 49),Z7788,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z255,Z3823,Z255,Z255⟩,⟨(R u87 Z1190 87),(R (R Z5755 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u104 Z2088 104),Z6959,(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u124 Z2976 124)⟩,⟨⟨Z391,(R (R Z4554 u32 32) u96 96),Z391,Z391⟩,⟨Z1353,Z6118,Z1353,Z1353⟩,⟨(R u107 Z2273 107),Z7222,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u118 Z3189 118)⟩,⟨⟨Z676,(R (R Z5014 u32 32) u96 96),Z676,Z676⟩,⟨(R Z1540 u32 32),Z6452,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u49 Z2493 49),Z7492,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1076,Z1076⟩,⟨(R u45 Z1892 45),Z6818,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u118 Z2777 118)⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z5774 u32 32) u96 96),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2171,Z7004,Z2171,Z2171⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z471,(R Z4733 u78 78),Z471,Z471⟩,⟨(R u92 Z1394 92),Z6222,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2315 109),Z7270,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R Z773 u80 80),(R (R Z5079 u78 78) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1610,Z6514,Z1610,Z1610⟩,⟨(R u113 Z2517 113),Z7564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6650,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7634,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z1127,(R (R Z5609 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u118 (R u104 Z1981 104) 118),Z6882,(R u118 (R u104 Z1981 104) 118),(R u118 (R u104 Z1981 104) 118)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u87 Z334 87),(R (R Z4012 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1305,Z5994,Z1305,Z1305⟩,⟨(R u43 Z2222 43),Z7086,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z4828 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1490,Z6342,Z1490,Z1490⟩,⟨(R u45 Z2336 45),Z7425,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u23 23),(R Z5196 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1801 43),Z6730,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2628,Z7697,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1178 87),(R (R Z5671 u32 32) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 Z2029 104),Z6934,(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2942⟩,⟨⟨Z359,(R (R Z4216 u32 32) u96 96),Z359,Z359⟩,⟨(R u92 Z1334 92),Z6056,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2241 107),Z7166,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1518,Z6402,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7460,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1011 u28 28),(R (R (R Z5317 u32 32) u84 84) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u104 Z1869 104),Z6794,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7796,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z261,Z3828,Z261,Z261⟩,⟨(R u87 Z1194 87),(R (R Z5760 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u104 Z2097 104),Z6968,(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z400 u80 80),(R (R Z4564 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1372,Z6138,Z1372,Z1372⟩,⟨(R u107 Z2277 107),Z7233,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u118 Z3199 118)⟩,⟨⟨(R u16 Z685 16),(R (R Z5019 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1554,Z6473,Z1554,Z1554⟩,⟨(R u49 Z2505 49),Z7510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5433 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u109 Z1918 109),Z6827,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u118 Z2781 118) u120 120)⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (R Z5779 u32 32) u96 96) u120 120),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2177,Z7011,Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨Z480,(R Z4753 u78 78),Z480,Z480⟩,⟨(R u92 Z1442 92),Z6294,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2320 109),Z7292,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3244⟩,⟨⟨(R u16 Z778 16),(R (R Z5086 u78 78) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1614,Z6530,Z1614,Z1614⟩,⟨(R u113 Z2521 113),Z7573,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z904,Z904⟩,⟨Z1772,Z6688,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z7653,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3733,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1132,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1132,Z1132⟩,⟨(R u118 Z1986 118),Z6889,(R u118 Z1986 118),(R u118 Z1986 118)⟩,Z2858⟩,⟨⟨Z341,(R Z4124 u78 78),Z341,Z341⟩,⟨Z1313,Z6010,Z1313,Z1313⟩,⟨(R u107 Z2227 107),Z7107,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z545 107),(R (R Z4859 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1496,Z6347,Z1496,Z1496⟩,⟨(R u109 Z2356 109),Z7433,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z981 87),(R (R Z5248 u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1827 107),Z6747,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z7704,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1182 87),(R (R Z5711 u32 32) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2048,Z6939,Z2048,Z2048⟩,Z2963⟩,⟨⟨(R u16 Z367 16),(R (R Z4330 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,⟨(R u43 Z2246 43),Z7193,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3177⟩,⟨⟨(R u45 Z628 45),(R (R Z4927 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1526,Z6416,Z1526,Z1526⟩,⟨(R u16 Z2451 16),Z7467,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z5353 u32 32) u84 84) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u104 Z1875 104),Z6801,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2718 113),Z7852,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z268,Z3842,Z268,Z268⟩,⟨(R u87 Z1198 87),(R (R (R Z5764 u32 32) u96 96) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R u104 Z2101 104) u120 120),Z6975,(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,Z2989⟩,⟨⟨(R u65 Z437 65),(R (R Z4572 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1385 u28 28),Z6178,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),Z7246,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3207⟩,⟨⟨Z724,(R (R Z5057 u78 78) u84 84),Z724,Z724⟩,⟨(R (R Z1569 u78 78) u96 96),Z6488,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2509 113),Z7534,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z1100,(R (R Z5464 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z6838,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u118 Z2786 118) u120 120)⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1255,(R (R (R Z5785 u32 32) u96 96) u120 120),Z1255,Z1255⟩,⟨Z2201,Z7028,Z2201,Z2201⟩,(R u107 Z3045 107)⟩,⟨⟨Z485,(R Z4759 u78 78),Z485,Z485⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6302,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2324 109),Z7402,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3258⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1618 87),Z6574,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),Z7598,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5166 u78 78),Z926,Z926⟩,⟨Z1779,Z6712,Z1779,Z1779⟩,⟨(R u113 Z2604 113),Z7659,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u118 Z1137 118),(R (R Z5653 u32 32) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2012,Z6902,Z2012,Z2012⟩,(R Z2865 u40 40)⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,Z6028,Z1317,Z1317⟩,⟨(R u107 Z2232 107),Z7116,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z4863 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,Z6366,Z1507,Z1507⟩,⟨(R u109 Z2361 109),Z7439,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R (R Z5270 u32 32) u96 96),Z993,Z993⟩,⟨Z1852,Z6781,Z1852,Z1852⟩,⟨(R u124 Z2662 124),Z7732,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R (R Z5716 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u104 Z2080 104),Z6947,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2971⟩,⟨⟨(R u104 Z383 104),(R (R Z4474 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1346 92),Z6094,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2269 107),Z7201,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u109 Z660 109),(R (R Z4992 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,Z6438,Z1536,Z1536⟩,⟨(R Z2484 u80 80),Z7481,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5375 u32 32) u84 84) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z1881 104),Z6806,(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u113 Z2726 113)⟩,⟨⟨Z273,Z3854,Z273,Z273⟩,⟨Z1213,(R (R Z5769 u32 32) u96 96),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6983,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R u65 Z449 65),(R (R Z4582 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1390 92),Z6198,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2311 45),Z7262,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3232⟩,⟨⟨Z762,(R (R Z5075 u78 78) u84 84),Z762,Z762⟩,⟨Z1585,Z6499,Z1585,Z1585⟩,⟨(R u113 Z2513 113),Z7541,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩,⟨⟨⟨Z162,Z3686,Z162,Z162⟩,⟨Z1107,(R (R Z5468 u32 32) u96 96),Z1107,Z1107⟩,⟨(R (R Z1964 u40 40) u54 54),Z6853,(R (R Z1964 u40 40) u54 54),(R (R Z1964 u40 40) u54 54)⟩,Z2795⟩,⟨⟨(R Z324 u23 23),Z3885,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1279,Z5962,Z1279,Z1279⟩,⟨Z2205,Z7036,Z2205,Z2205⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z500,(R Z4767 u78 78),Z500,Z500⟩,⟨Z1471,Z6313,Z1471,Z1471⟩,⟨(R u109 Z2328 109),Z7408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R u16 Z792 16),(R Z5116 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6596,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7604,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33913 ok33913)
