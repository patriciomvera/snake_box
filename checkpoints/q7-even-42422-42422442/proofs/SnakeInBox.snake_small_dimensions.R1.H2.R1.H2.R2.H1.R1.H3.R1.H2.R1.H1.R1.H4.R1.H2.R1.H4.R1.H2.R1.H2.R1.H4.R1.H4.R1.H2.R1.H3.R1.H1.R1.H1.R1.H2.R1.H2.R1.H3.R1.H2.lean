import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212584779800) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 16107372568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 139651802185806) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 7231790286609372577804) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 40134926082057) (lf 13087752250) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653541) (lf 1966108) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092016033906830) (lf 1080980471284400186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523833403) (lf 792714906062684180) (lf 8523833403) (lf 8523833403))) (node (node (lf 113810124972175) (lf 954873085252239432) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225610018867) (lf 9297978755151535980574) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510288981) (lf 950349690724188172) (lf 6510288981) (lf 6510288981)) (node (lf 3408159) (lf 7674611236765148987428) (lf 3408159) (lf 3408159))) (node (node (lf 954846693886673028) (lf 1080962876279521296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980074677) (lf 1144046258022760488) (lf 16980074677) (lf 16980074677)) (node (lf 876647) (lf 950357389721616432) (lf 876647) (lf 876647)) (lf 3440993))) (node (node (node (lf 1335435) (lf 102265520603164) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 9297996766251510611992) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 8264979113515059462196) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 6567779557548658819084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379382255801213173892) (lf 16912769148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 138546787123228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595529) (lf 131955220398144) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484317) (lf 90170691846180) (lf 16980484317) (lf 16980484317))) (node (node (lf 44533509398541) (lf 1008922877850550356) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 1080973872335487006) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1004407180440879124) (lf 2056413) (lf 2056413)) (node (lf 3195179) (lf 8781587017975575740452) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 1080976070419251216) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 102266661453876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 130856849883240) (lf 1990851) (lf 1990851)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1080987066072563736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796814) (lf 792710508016173068) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624500363) (lf 900819991971561526) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 6641584558137745408030) (lf 95119232770189) (lf 95119232770189)) (node (lf 942163) (lf 9371954907919625748556) (lf 942163) (lf 942163)) (node (lf 139654890127584) (lf 93469226729514) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 97317584773261) (lf 7822104113566684741648) (lf 97317584773261) (lf 97317584773261)) (node (lf 12282388647) (lf 100066832859176) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 122608298491966) (lf 6510321693) (lf 6510321693)) (node (lf 3506491) (lf 8707655929791062081578) (lf 3506491) (lf 3506491))) (node (node (lf 10268876937) (lf 954846689523630104) (lf 10268876937) (lf 10268876937)) (node (lf 21475369008) (lf 138550679928886) (lf 21475369008) (lf 21475369008)) (node (lf 129757741613220) (lf 792721504474628104) (lf 129757741613220) (lf 129757741613220)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 92363272028188) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 8265060179407863906358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329415221) (lf 747685509006147604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112711552868493) (lf 954870335869190202) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 123155906297886) (lf 35737416605713) (lf 35737416605713)) (node (lf 729159) (lf 950340894362599432) (lf 729159) (lf 729159)) (node (lf 3293453) (lf 1071961175657136190) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 9371657637358869921808) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9371783751342576058408) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 116009483436068) (lf 778271) (lf 778271)) (node (lf 3424585) (lf 97864320352306) (lf 3424585) (lf 3424585))) (node (node (lf 1279038238836817932) (lf 92369177608216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289221) (lf 16912449600) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 7010555456314998652936) (lf 1925227) (lf 1925227)) (lf 1144003925214478352)))) (node (node (node (node (lf 548871) (lf 131954482806808) (lf 548871) (lf 548871)) (node (lf 1008894837821472912) (lf 1080962876816392216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429720636300764741676) (lf 765699906978791436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79791760605869320014209028) (lf 1597504) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 792726454291169416) (lf 1144013269854748700) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523155985) (lf 9371954898024021098554) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980598971) (lf 936830093333495828) (lf 16980598971) (lf 16980598971))) (node (node (lf 927820697673220230) (lf 1144024267454660680) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619602099) (lf 8264979101420431556638) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510288921) (lf 950367282910494732) (lf 6510288921) (lf 6510288921)) (node (lf 3522847) (lf 7674638258362913259556) (lf 3522847) (lf 3522847))) (node (node (lf 954862087250813060) (lf 819734301314039824) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16912957620) (lf 11543248940) (lf 16912957620) (lf 16912957620)) (node (lf 1892581) (lf 122607358607408) (lf 1892581) (lf 1892581)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 109962102112284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 7822320290746845429784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679437) (lf 7527172400960118521908) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 819754099167117364) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 927853678659469340) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178579145) (lf 7822338331533634011208) (lf 132505178579145) (lf 132505178579145)) (node (lf 14093884496544365527102) (lf 855775199403425830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520417992845) (lf 131956429316192) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148170901) (lf 9298077834343338311710) (lf 12148170901) (lf 12148170901)) (node (lf 1826971) (lf 116008409792532) (lf 1826971) (lf 1826971)) (node (lf 3178801) (lf 765703203903062054) (lf 3178801) (lf 3178801))) (node (node (lf 6715326495144419672198) (lf 1080987065535692816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 123157382692916) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 6493884492663606050824) (lf 7852597349) (lf 7852597349)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 819741998096760862) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764834) (lf 1144046256949018648) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306960629957) (lf 7379535399074901999670) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194321) (lf 936825696092291084) (lf 16175194321) (lf 16175194321))) (node (node (lf 24740957921293) (lf 954863187500105782) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686309) (lf 7600815249972386922526) (lf 11879686309) (lf 11879686309)) (node (lf 1728659) (lf 9371900865823608832078) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 936845490254381104) (lf 3252619) (lf 3252619))) (node (node (lf 114910844559497) (lf 711647907975233552) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282290327) (lf 123156577386536) (lf 12282290327) (lf 12282290327)) (node (lf 8389369933) (lf 129756533358700) (lf 8389369933) (lf 8389369933)) (node (lf 3375425) (lf 93466273841194) (lf 3375425) (lf 3375425))) (node (node (lf 2080612379) (lf 6198817661073102192664) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 112162668904506) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 87970057977864) (lf 7449927751) (lf 7449927751)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 918841537642201128) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 1134999473395925020) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 8265096208204882935862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 64328208916533) (lf 855771900063236116) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 918828891648401546) (lf 109962102112320) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390276241) (lf 6715425577628246376478) (lf 97318390276241) (lf 97318390276241)) (node (lf 679959) (lf 1004393985495842824) (lf 679959) (lf 679959)) (node (lf 3277077) (lf 114359947558992) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 7527046280379342618640) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325107) (lf 954855485616947240) (lf 12819325107) (lf 12819325107)) (node (lf 1826975) (lf 950352991003951142) (lf 1826975) (lf 1826975)) (lf 3457359)) (node (node (lf 1302559) (lf 1080956279746527256) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 138551887888456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 7674647250169005228040) (lf 7449960491) (lf 7449960491)) (lf 878288798956634136)))) (node (node (node (node (lf 1204357) (lf 1144021517937393688) (lf 1204357) (lf 1204357)) (node (lf 123156108083344) (lf 8264961083723387158552) (lf 123156108083344) (lf 123156108083344)) (node (lf 936859236700815496) (lf 16913399932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 882793497290637324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110511187370119) (lf 14227767331) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 1144014369366392860) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 954873077803057216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250171) (lf 792723705108496420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 954875284275494988) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 918821190502973470) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883)) (node (lf 3260709) (lf 792723702155706404) (lf 3260709) (lf 3260709))) (node (node (lf 1677910023) (lf 9371783738148436525072) (lf 1677910023) (lf 1677910023)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 122608298033214) (lf 1876131) (lf 1876131)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 116561319460892) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 9298077831044803428376) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 8265060178308352278580) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7231871351402665394188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9597722763) (lf 918833290969448500) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 1144027563506122780) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 9298086864632337252424) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089213) (lf 1071947981517602854) (lf 2089213) (lf 2089213))) (node (node (lf 97316511015049) (lf 1144037463741677664) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482901) (lf 1080980469405351966) (lf 1482901) (lf 1482901)) (node (lf 2056395) (lf 122606687879206) (lf 2056395) (lf 2056395)) (node (lf 3162419) (lf 792724801667334182) (lf 3162419) (lf 3162419))) (node (node (lf 1261056275853262868) (lf 9372080975723843518480) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015844192414) (lf 102266795671606) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693637) (lf 720654014831771656) (lf 7315693637) (lf 7315693637)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 918841536971112478) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 837756396002066460) (lf 127004935774343) (lf 127004935774343)) (node (lf 8117504253868195217548) (lf 9297996782744185028662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177905) (lf 747685508603494414) (lf 16175177905) (lf 16175177905))) (node (node (lf 80999653353768227677749252) (lf 1135014320695902262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185293) (lf 9371702681051725103134) (lf 11611185293) (lf 11611185293)) (node (lf 102762089264516544363790356) (lf 9298167936022699835476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3350935) (lf 96767761612848) (lf 3350935) (lf 3350935))) (node (node (lf 7674638247921714299016) (lf 79169132396560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499317) (lf 810740296198815784) (lf 1499317) (lf 1499317)) (node (lf 15101305037) (lf 14966587508) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 936845486496284720) (lf 3522881) (lf 3522881))) (node (node (lf 2080595987) (lf 711652308303462424) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 138550948364346) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 738665112659066888) (lf 15503777959) (lf 15503777959)) (lf 3539327))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 12214255644) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 9372080996614564446262) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523800691) (lf 87970863284244) (lf 8523800691) (lf 8523800691))) (node (node (lf 43432789811215) (lf 123156241842240) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318323159184) (lf 9371756724247253647390) (lf 97318323159184) (lf 97318323159184)) (node (lf 974871) (lf 1004407179635572744) (lf 974871) (lf 974871)) (node (lf 3424537) (lf 129753110446188) (lf 3424537) (lf 3424537))) (node (node (lf 83418980840614172431630340) (lf 109960827043856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824091) (lf 7822320299542938452008) (lf 12550824091) (lf 12550824091)) (node (lf 1585320401457348696) (lf 950357389318963242) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133)) (node (node (lf 10551960982613777367054) (lf 100065759117336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 123158993305676) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059)) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 1597468) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7379535382582227583000) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7822239241346715402292) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 87970326413324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92919001391241) (lf 1966115) (lf 92919001391241) (lf 92919001391241)) (node (lf 837764100167843978) (lf 113254932676636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396576851988690042896) (lf 927853678659469376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436586065690716) (lf 936838893184614436) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 26939175854089) (lf 1135019267223158860) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 1134993975837982750) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 950349691261059092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559))) (node (node (lf 10671562903) (lf 1134986279256588304) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 7527172396562072010796) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 1062965523690389572) (lf 1892515) (lf 1892515)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 138549404860444) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8265096191712208519192) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344237589254090412032012) (lf 9298113875234985246772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735759) (lf 8707628891700623392780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403045515) (lf 837769597188259894) (lf 10403045515) (lf 10403045515)) (node (lf 11068262641749675245580) (lf 1135030259721961500) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8855446076609906966672) (lf 1144046260170244168) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2072817) (lf 882798996190953514) (lf 2072817) (lf 2072817))) (node (node (lf 114910844559503) (lf 5829855753602429288464) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307680295) (lf 9371954882630858309662) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 122607358967856) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 1071947978162110502) (lf 3391797) (lf 3391797))) (node (node (lf 10805780631) (lf 810731499300290584) (lf 10805780631) (lf 10805780631)) (node (lf 139650796011678) (lf 113261912113206) (lf 139650796011678) (lf 139650796011678)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 1008913529518686238) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 131951998779420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 927841584031465526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 882793497424855054) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743115) (lf 102265520652346) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 100066161770526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990909030104334484) (lf 9372081013107238862932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326217) (lf 1071954578587369522) (lf 3326217) (lf 3326217))) (node (node (lf 3422724115) (lf 6715326490739862650896) (lf 3422724115) (lf 3422724115)) (node (lf 1482921) (lf 9371756729744811786280) (lf 1482921) (lf 1482921)) (node (lf 1135030266232471756) (lf 1004399484933111844) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227973) (lf 1071953476122951728) (lf 3227973) (lf 3227973))) (node (node (lf 12550660251) (lf 8264852997332330070040) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 13825065024) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 747672311913824264) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878288798419763216))) (node (node (node (lf 40133852209157) (lf 12215148598) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 13690830876) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 954865381221597242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523849851) (lf 7674584206371291693076) (lf 8523849851) (lf 8523849851))) (node (node (lf 87420906365067) (lf 139651063988288) (lf 87420906365067) (lf 87420906365067)) (node (lf 131953274978448) (lf 7527091324072197799966) (lf 131953274978448) (lf 131953274978448)) (node (lf 1827015) (lf 122604674154504) (lf 1827015) (lf 1827015)) (node (lf 3440925) (lf 747687705076613156) (lf 3440925) (lf 3440925))) (node (node (lf 117108257235077) (lf 16107307024) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1080980470076440616) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101206689) (lf 116009886089258) (lf 15101206689) (lf 15101206689)) (lf 3539291)) (node (node (lf 8191075032088930599054) (lf 112160387203096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 116562057658446) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 720654015100207116) (lf 16846250155) (lf 16846250155)) (lf 837759151089598488))))) (node (node (node (node (node (lf 90117) (lf 900827138058944536) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 138548666662936) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 7674512144379207122956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79790579942186610048679940) (lf 524323) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 16912449564) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 9371900854828492554298) (lf 1712209) (lf 1712209)) (node (lf 17114833147) (lf 7010564470111323176980) (lf 17114833147) (lf 17114833147))) (node (node (lf 113810124955787) (lf 1008916278633300040) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319406406334308386) (lf 9371765731446508404766) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5973385289) (lf 950352989259120652) (lf 5973385289) (lf 5973385289)) (node (lf 3440927) (lf 765702103586127908) (lf 3440927) (lf 3440927))) (node (node (lf 954862087250813074) (lf 9297969740255699828752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980074669) (lf 9372080988917983051816) (lf 16980074669) (lf 16980074669)) (node (lf 942183) (lf 1004400585250062384) (lf 942183) (lf 942183)) (lf 3473761))) (node (node (node (lf 1597579) (lf 107214866432028) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9371783742546483036184) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 9371783757939645825076) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368015970476) (lf 7231862344203410636812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7379454313395251101828) (lf 16913031292) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 139646432968732) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 131955623100480) (lf 114912858284177) (lf 114912858284177)) (node (lf 2089087) (lf 765703206855852070) (lf 2089087) (lf 2089087))) (node (node (lf 44533509398537) (lf 131955624009812) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387137825643986964) (lf 9298059819944828796958) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810587) (lf 950373880517230612) (lf 1810587) (lf 1810587)) (node (lf 3244331) (lf 936838890231824420) (lf 3244331) (lf 3244331))) (node (node (lf 10671546503) (lf 9371864802941729341456) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 12080119860) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 14160920680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309933))) (node (node (node (lf 10000343173) (lf 878300893987373086) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 9298167903037351002136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1135039059573309492) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983758) (lf 801717706465624076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 6715371534432717832222) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 1135039061183922252) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 801737501433020464) (lf 3187075) (lf 3187075))) (node (node (lf 114910844559501) (lf 1080947483116503056) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388631) (lf 102265856147496) (lf 12282388631) (lf 12282388631)) (node (lf 6241820749) (lf 116012436684880) (lf 6241820749) (lf 6241820749)) (node (lf 3162431) (lf 792727000690589738) (lf 3162431) (lf 3162431))) (node (node (lf 10805780617) (lf 1008889885857382424) (lf 10805780617) (lf 10805780617)) (node (lf 1597507) (lf 139650191573046) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 801728703729385480) (lf 1892455) (lf 1892455)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 837761900606865448) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 900812289282998300) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 9298077847537477845046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 64329148440629) (lf 765699907515662356) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 774698310208405636) (lf 1008908582051905594) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 16107421726) (lf 35737416572945) (lf 35737416572945)) (node (lf 974937) (lf 122606285029384) (lf 974937) (lf 974937)) (node (lf 3326223) (lf 104464343007294) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 756683906530738192) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 900812289283194920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 122606553202724) (lf 1843423) (lf 1843423)) (node (lf 3391821) (lf 114356994768976) (lf 3391821) (lf 3391821))) (node (node (lf 1279072873654468628) (lf 6715371531134182948888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172896167502018) (lf 17046683712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 7674638242969750470664) (lf 7449976939) (lf 7449976939)) (lf 1144021517400522768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134996726496591896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132504) (lf 9371756720948718764056) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455614601) (lf 16107962464) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016824868412175078228012) (lf 792721504743063564) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84122371432583) (lf 13423370312) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 100059853537308) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1135039059975962682) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114816747) (lf 936830094138802196) (lf 17114816747) (lf 17114816747))) (node (node (lf 927828394321764490) (lf 1144024269602144328) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619585683) (lf 1080966175753977886) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973286937) (lf 950373879980359692) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 792723701350400036) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 9297978747454954586128) (lf 1237015) (lf 1237015)) (node (lf 16912957612) (lf 112161729380396) (lf 16912957612) (lf 16912957612)) (node (lf 1925349) (lf 1004407182454145074) (lf 1925349) (lf 1925349)) (lf 3162467))) (node (node (node (lf 1089541) (lf 109964249595932) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 9298059816646293913624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 7822320306140008218676) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324303) (lf 8781388846397831544844) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739467) (lf 837768497676632116) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 954875276826345500) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 1080976074177347656) (lf 114912724066449) (lf 114912724066449)) (node (lf 14093884494345342271550) (lf 936839992696242214) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 97316511015053) (lf 1135030262339436640) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170917) (lf 9371864810638310735902) (lf 12148170917) (lf 12148170917)) (node (lf 1728715) (lf 116009483894820) (lf 1728715) (lf 1728715)) (node (lf 3211569) (lf 6567833615037838524454) (lf 3211569) (lf 3211569))) (node (node (lf 1253401) (lf 9371954874934276915216) (lf 1253401) (lf 1253401)) (node (lf 140200551866551) (lf 16107601972) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258181) (lf 6567671468958578475016) (lf 7047258181) (lf 7047258181)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 878301993499017246) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 9372080980121890029592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 7527109351664846848054) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194289) (lf 76973599424524) (lf 16175194289) (lf 16175194289))) (node (node (lf 42333143965709) (lf 954870335600754742) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686285) (lf 7822176178857304195102) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 1080987069696442446) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 96767761514544) (lf 3285391) (lf 3285391))) (node (node (lf 114910844690577) (lf 756683904920027152) (lf 114910844690577) (lf 114910844690577)) (node (lf 855784546461073558) (lf 16107503656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241755165) (lf 129757338665068) (lf 6241755165) (lf 6241755165)) (node (lf 3408193) (lf 801737497674924080) (lf 3408193) (lf 3408193))) (node (node (lf 1946378259) (lf 86871619387416) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 116560715481146) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1008898686447255592) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 1144006672784883740) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 9298113876334496874550) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798452) (lf 936836693356052500) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918828891447050372) (lf 112161125400640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 7822230222052832739358) (lf 132503030833321) (lf 132503030833321)) (node (lf 778263) (lf 950352988990685192) (lf 778263) (lf 778263)) (node (lf 3293461) (lf 114359947657296) (lf 3293461) (lf 3293461))) (node (node (lf 46731190542357) (lf 98965710602256) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325099) (lf 1008898681950699560) (lf 12819325099) (lf 12819325099)) (node (lf 1843297) (lf 1004399485067329574) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 10551960965571011592206) (lf 9297915701458217795608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 139651399532616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 7674701293364533772296) (lf 16040960235) (lf 16040960235)) (lf 756694357796782104)))) (node (node (node (node (lf 1335429) (lf 107212987154460) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 9297978751853001097240) (lf 303139) (lf 303139)) (node (lf 110514207752328) (lf 17047617662) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057823949) (lf 936836692819181580) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 102258876825628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388905489) (lf 131954817695808) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372081034555501134010) (lf 801730904363253796) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 9346855575561) (lf 1008918477656555596) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 927828389891932190) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1007699) (lf 122605076807694) (lf 1007699) (lf 1007699)) (node (lf 3309861) (lf 7010564478907416199204) (lf 3309861) (lf 3309861))) (node (node (lf 3691192343) (lf 900799095143661584) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244535) (lf 7527082324569524437036) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 1062972120357503038) (lf 1925351) (lf 1925351)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 123156241842204) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 9371864807339775852568) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162573) (lf 9371864822732938641460) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090831) (lf 747674511742386188) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403029131) (lf 1008905283517022260) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 1008922871206674460) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085524113) (lf 9371873840927309676616) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114833137) (lf 91270203473958) (lf 17114833137) (lf 17114833137))) (node (node (lf 114908697059465) (lf 138554572824700) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148056213) (lf 9298113863140357341214) (lf 12148056213) (lf 12148056213)) (node (lf 1663131) (lf 116009886548010) (lf 1663131) (lf 1663131)) (node (lf 3195187) (lf 801732000116785190) (lf 3195187) (lf 3195187))) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 139650796044470) (lf 12214337590) (lf 139650796044470) (lf 139650796044470)) (node (lf 7315693605) (lf 6493893499862860808200) (lf 7315693605) (lf 7315693605)) (lf 3309941))) (node (node (node (lf 13221798021) (lf 954849988058570782) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 86865713807388) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707800064226900869260) (lf 9371783759039157452854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 765699907113009166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81000834017446539126980612) (lf 1144014371850010678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218149) (lf 6862963501421172195358) (lf 15906218149) (lf 15906218149)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3547567) (lf 855781796473192498) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252850316) (lf 900799095143366672) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282306713) (lf 7527082322370501181480) (lf 12282306713) (lf 12282306713)) (node (lf 14832804045) (lf 1004393987374891044) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 936845487301591088) (lf 3547567) (lf 3547567))) (node (node (lf 3959676955) (lf 7379409281792660979736) (lf 3959676955) (lf 3959676955)) (node (lf 55530505183301) (lf 139650460008506) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857387475110) (lf 8781388844198808289288) (lf 130857387475110) (lf 130857387475110)) (lf 107213658325027))) (node (node (node (lf 13745036271623) (lf 918828892922937388) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128457) (lf 12482723868) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 900822184887844922) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 43432789794827) (lf 16107462720) (lf 43432789794827) (lf 43432789794827)) (node (lf 131953275011240) (lf 6863008537417445982238) (lf 131953275011240) (lf 131953275011240)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3522841) (lf 6272640672762163413028) (lf 3522841) (lf 3522841))) (node (node (lf 83418980840616371454885892) (lf 112159850332176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16845856947) (lf 7822338313941447966760) (lf 16845856947) (lf 16845856947)) (node (lf 1585320401457348688) (lf 1004407181917274154) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359063)) (node (node (lf 88521357582479) (lf 102264782405656) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 16107798604) (lf 15503794375) (lf 15503794375)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987)) (lf 810737553325326360)))) (node (node (node (node (lf 1335431) (lf 98966985670684) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7527109335172172431384) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 6125057699778824273932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110511187435657) (lf 1966147) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 116553870213148) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858317001) (lf 131955086164032) (lf 114912858317001) (lf 114912858317001)) (node (lf 2072827) (lf 90170691747876) (lf 2072827) (lf 2072827))) (node (node (lf 44531361898505) (lf 1144026466477916236) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 1144001175226941470) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 950350790772703252) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 8781532974780047196196) (lf 3227943) (lf 3227943))) (node (node (lf 10268893319) (lf 7822320286348798918672) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 1062965524495695952) (lf 1990891) (lf 1990891)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 138551552344092) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 1080980469002698776) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939107644646129676) (lf 9371900851529957670964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485263) (lf 765688910251900940) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476787339) (lf 100059853537315) (lf 11476787339) (lf 11476787339)) (node (lf 11879686315) (lf 1144037459110920220) (lf 11879686315) (lf 11879686315)) (node (lf 8855446076609906933904) (lf 1080977173957427276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2072801) (lf 936842191719497770) (lf 2072801) (lf 2072801))) (node (node (lf 88520417976457) (lf 83572547584016) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512784544503578646) (lf 1144046257351671838) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 116010423418930) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 91267250585638) (lf 3359031) (lf 3359031))) (node (node (lf 10268893321) (lf 819738698689249304) (lf 10268893321) (lf 10268893321)) (node (lf 21475369022) (lf 116560447045686) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 738678308946083848) (lf 15906676933) (lf 15906676933)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 131954482855966) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 1134993975837704220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806735) (lf 954863182198341686) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846315699) (lf 936836692953399310) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787531) (lf 102259078201402) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 120960574963860) (lf 1144046261780856928) (lf 120960574963860) (lf 120960574963860)) (node (lf 3178765) (lf 97867273240626) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 711647910256951312) (lf 10134659219) (lf 10134659219)) (node (lf 1482905) (lf 1080963977401778216) (lf 1482905) (lf 1482905)) (node (lf 794719) (lf 950357388916310052) (lf 794719) (lf 794719)) (node (lf 3260741) (lf 855781793520402482) (lf 3260741) (lf 3260741))) (node (node (lf 12550627475) (lf 1080950782188306456) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 14227767360) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 8781397851398063046664) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 13087408144))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653543) (lf 13825064988) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 1144016568389730362) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389615723) (lf 7674611227969055965204) (lf 8389615723) (lf 8389615723))) (node (node (lf 113809185431691) (lf 918844288233209928) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961228892078224) (lf 7600878300367170224158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1826967) (lf 1062972116733624328) (lf 1826967) (lf 1826967)) (node (lf 3490077) (lf 8781397866791225835556) (lf 3490077) (lf 3490077))) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610987) (lf 1080987067146305576) (lf 138001528610987) (lf 138001528610987)) (node (lf 1013431976714698912) (lf 1062965521945559082) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 113259898847256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 123159127523406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 6567680478356856487948) (lf 15772246187) (lf 15772246187)) (lf 83567178965016))))) (node (node (node (node (node (lf 90119) (lf 1008895936929988632) (lf 90119) (lf 90119)) (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874249) (lf 16107864148) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590604) (lf 738678309214519308) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79791760605864921497911300) (lf 1335360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 17046683676) (lf 11342749833) (lf 11342749833)) (node (lf 44535523156041) (lf 1080987068354265146) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980599027) (lf 7674647256766074994708) (lf 16980599027) (lf 16980599027))) (node (node (lf 711647915559436422) (lf 1135017068199903304) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 837756396404949022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385241) (lf 950363984375562252) (lf 5973385241) (lf 5973385241)) (node (lf 3473695) (lf 8707628904894762926116) (lf 3473695) (lf 3473695))) (node (node (lf 7822230218758660702340) (lf 9371756716550672252944) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980025517) (lf 98967589650476) (lf 16980025517) (lf 16980025517)) (node (lf 942187) (lf 1004407182319927344) (lf 942187) (lf 942187)) (lf 3490145))) (node (node (node (lf 1335443) (lf 10939269148) (lf 1335443) (lf 1335443)) (node (lf 24741763391493) (lf 900803493190172696) (lf 24741763391493) (lf 24741763391493)) (node (lf 13893197963) (lf 900818886352961588) (lf 13893197963) (lf 13893197963)) (node (lf 9298226494919463764140) (lf 7674584201973245181964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7379454317793297612932) (lf 17046986878) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 954873077803057180) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573265) (lf 1144030862041055296) (lf 123709085573265) (lf 123709085573265)) (node (lf 14093884496544902529118) (lf 792724804620124198) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10035244958226898321416) (lf 1135023667417153620) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482931) (lf 9371846796239801221150) (lf 1482931) (lf 1482931)) (node (lf 1827019) (lf 116008409694228) (lf 1827019) (lf 1827019)) (node (lf 3326251) (lf 1071946878650482724) (lf 3326251) (lf 3326251))) (node (node (lf 12282224791) (lf 1080977169930895376) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 112162266251316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 14966227048) (lf 1876069) (lf 1876069)) (lf 3342701))) (node (node (node (lf 11074084997) (lf 819741997224189982) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9371954879332323426328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 9372080995515052818484) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194349) (lf 8781451896792614846476) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 918834390481076278) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 6862945487022662680606) (lf 15906218155) (lf 15906218155)) (node (lf 1728707) (lf 1144046260438679628) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 855780696961564720) (lf 3219847) (lf 3219847))) (node (node (lf 97317584773257) (lf 9297843639466133225488) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819292327) (lf 11274813480) (lf 12819292327) (lf 12819292327)) (node (lf 8389369941) (lf 122609506451536) (lf 8389369941) (lf 8389369941)) (node (lf 3244351) (lf 801734199140040746) (lf 3244351) (lf 3244351))) (node (node (lf 720660063086346376) (lf 1134990677302804504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 12482773050) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 936836692550746120) (lf 7449944167) (lf 7449944167)) (lf 3506557))) (node (node (node (lf 10134610055) (lf 92369916002344) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 918826688060915740) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 9371864823832450269238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300565) (lf 792721505279934484) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 918813498284261508) (lf 1135014320964337722) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474381414440) (lf 138549069316126) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 729111) (lf 950349690455752712) (lf 729111) (lf 729111)) (node (lf 3522833) (lf 107762877792324) (lf 3522833) (lf 3522833))) (node (node (lf 7748434236364146507923) (lf 7379454313390888255504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 918826688061112360) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 1071972720797663268) (lf 1827023) (lf 1827023)) (node (lf 3490125) (lf 130849669234792) (lf 3490125) (lf 3490125))) (node (node (lf 1279072873654468620) (lf 756688304577249304) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742795) (lf 792708308187611144) (lf 7315742795) (lf 7315742795)) (lf 89620398440472)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 123156108132496) (lf 819738699360550936) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455598217) (lf 138553498501216) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944442740780) (lf 801728703997820940) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 92918464454791) (lf 13691805772) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994520700901422022666) (lf 1008906378532012060) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523123217) (lf 1144046259230720058) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114816699) (lf 747687708834709540) (lf 17114816699) (lf 17114816699))) (node (node (lf 927828394321764486) (lf 927853686511222860) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213631667) (lf 9371783745845017919518) (lf 133603213631667) (lf 133603213631667)) (node (lf 761931) (lf 1062965519932293132) (lf 761931) (lf 761931)) (node (lf 3195173) (lf 8707655926492527198244) (lf 3195173) (lf 3195173))) (node (node (lf 1677910035) (lf 9371765723749927010320) (lf 1677910035) (lf 1677910035)) (node (lf 138550948823212) (lf 16107536428) (lf 138550948823212) (lf 138550948823212)) (node (lf 1990885) (lf 116010422960178) (lf 1990885) (lf 1990885)) (lf 3195235))) (node (node (node (lf 872488965) (lf 112161125400604) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 9371846792941266337816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710733) (lf 9371846808334429126708) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291535) (lf 738667312487628812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885787659) (lf 98966985769012) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 1144026463994478620) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 9298077857433082495048) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718399) (lf 91270203375654) (lf 17114718399) (lf 17114718399))) (node (node (lf 114908697059469) (lf 1135030264486920288) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170901) (lf 1080977170870419486) (lf 12148170901) (lf 12148170901)) (node (lf 2056403) (lf 122606553661476) (lf 2056403) (lf 2056403)) (node (lf 3244337) (lf 7674638259462424887334) (lf 3244337) (lf 3244337))) (node (node (lf 1261021641035644936) (lf 1135039057157390352) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551866527) (lf 138550545711156) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 107212987432990) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 756691601501437980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 7600896327959819272246) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 720657313769357326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 42334217707533) (lf 1008906383028650038) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906250925) (lf 8264898036627138740254) (lf 15906250925) (lf 15906250925)) (node (lf 64327403610133) (lf 1144046260572897358) (lf 64327403610133) (lf 64327403610133)) (node (lf 3293443) (lf 1062946279820984368) (lf 3293443) (lf 3293443))) (node (node (lf 6493974569610265067656) (lf 9663905808) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12282405033) (lf 139649252048936) (lf 12282405033) (lf 12282405033)) (node (lf 8389369885) (lf 130856850292846) (lf 8389369885) (lf 8389369885)) (node (lf 3440961) (lf 8781451916583824146480) (lf 3440961) (lf 3440961))) (node (node (lf 1946378251) (lf 6641539518842936737816) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 123157785346106) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1144006675268616232) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 11543085084) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967751) (lf 9298167919530025418806) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724904574675183108148) (lf 87970863185940) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918828891648401540) (lf 116559171977280) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 8264952079822667284510) (lf 132503030833297) (lf 132503030833297)) (node (lf 974919) (lf 950356287525617672) (lf 974919) (lf 974919)) (node (lf 3375385) (lf 129753110380648) (lf 3375385) (lf 3375385))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845889723) (lf 131952670146600) (lf 16845889723) (lf 16845889723)) (node (lf 12986944728738600517712) (lf 122606687420454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 9371702677753190219800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 113263388508236) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603)) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 92369915805724) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 9371765728147973521432) (lf 319523) (lf 319523)) (node (lf 114362699792520) (lf 139654889193596) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507057823917) (lf 87970326315020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 109955995140124) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395921) (lf 1135017065582231616) (lf 53331750395921) (lf 53331750395921)) (node (lf 2072701) (lf 855774099891798052) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854093) (lf 1008918479804039244) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 954849988058808350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 614427) (lf 116009215361044) (lf 614427) (lf 614427)) (node (lf 3326245) (lf 7674647265562168016932) (lf 3326245) (lf 3326245))) (node (node (lf 3691241495) (lf 918813493921579024) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 1080962878158569516) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 122608298131518) (lf 1990887) (lf 1990887)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 123158389325852) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 1080977170467766296) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 6494019602851450667020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11476770955) (lf 1144013272338382900) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 1144030862041055260) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178546321) (lf 1080987069293789256) (lf 132505178546321) (lf 132505178546321)) (node (lf 2089201) (lf 792727003643379754) (lf 2089201) (lf 2089201))) (node (node (lf 97317584773263) (lf 139654084190334) (lf 97317584773263) (lf 97317584773263)) (node (lf 12148056213) (lf 9371900839435329765406) (lf 12148056213) (lf 12148056213)) (node (lf 2056347) (lf 122606956314666) (lf 2056347) (lf 2056347)) (node (lf 3277107) (lf 8781451911086266007590) (lf 3277107) (lf 3277107))) (node (node (lf 1261056275853246472) (lf 756688302966538264) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1144019321196298398) (lf 109963377180726) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 7674485120582419595272) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 954849988058832926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 954849988058529820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854109071898132620) (lf 900819985864589366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174948529) (lf 792721504877281294) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000834017453136196747268) (lf 1144021519950659638) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1135039061720793172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 936846589766008882) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850312) (lf 6198817656675055681552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499305) (lf 7822230227550390878248) (lf 1499305) (lf 1499305)) (node (lf 16980353237) (lf 950352990869733412) (lf 16980353237) (lf 16980353237)) (node (lf 3178821) (lf 1062946276331290672) (lf 3178821) (lf 3178821))) (node (node (lf 10671579283) (lf 7526983234382605828120) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 13422362688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 6494001586253917896712) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1597475))) (node (node (node (lf 22541129293831) (lf 1144008874291871788) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318121824421) (lf 524316) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532717199) (lf 918836583665762362) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523800631) (lf 7010501419716539875348) (lf 8523800631) (lf 8523800631))) (node (node (lf 43432789794823) (lf 138551552344128) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080961228892078224) (lf 819741997895434270) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728711) (lf 1004417075240370184) (lf 1728711) (lf 1728711)) (node (lf 3375389) (lf 6494001601647080685604) (lf 3375389) (lf 3375389))) (node (node (lf 83418980840616371656237060) (lf 116557896908816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550758555) (lf 9371864816135868874792) (lf 12550758555) (lf 12550758555)) (node (lf 1585320401457315920) (lf 950367284923760682) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 105014166282391) (lf 10201071640) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 138552156323916) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 936823497069035528) (lf 16040943819) (lf 16040943819)) (lf 819744752580083736)))) (node (node (node (node (lf 1597575) (lf 100066497314844) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 7822257240352062128152) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 9297978767246163886132) (lf 7181295691) (lf 7181295691)) (node (lf 130307497500845) (lf 6272631652368769122316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110512261177481) (lf 1966275) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 123151745286172) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595533) (lf 1135019264605519936) (lf 132505178595533) (lf 132505178595533)) (node (lf 2072813) (lf 1062939682751217700) (lf 2072813) (lf 2072813))) (node (node (lf 26939175837705) (lf 1144026468625399884) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 7527172388865490616350) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 950352989795991572) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 882795694703280164) (lf 3326247) (lf 3326247))) (node (node (lf 12282175639) (lf 9371846788543219826704) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956063) (lf 7822338316140471222316) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 1062972121565462608) (lf 1925315) (lf 1925315)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 139648916504604) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 9298113859841822457880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323595) (lf 1080987067951611956) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 6567833600744187363340) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624270987) (lf 100066497396790) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 1144052852273938460) (lf 130304007577771) (lf 130304007577771)) (node (lf 8855446076609772716176) (lf 1080987069562224716) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980517089) (lf 93469226631210) (lf 16980517089) (lf 16980517089))) (node (node (lf 97316510998665) (lf 684626312492679184) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544503480342) (lf 9372080983420424912926) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321741) (lf 122607493185586) (lf 6510321741) (lf 6510321741)) (node (lf 3359035) (lf 1071947978564812838) (lf 3359035) (lf 3359035))) (node (node (lf 88520954912905) (lf 83567178907672) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 747685508200841224) (lf 15906676901) (lf 15906676901)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 1134996726899245086) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1144001175226662940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556239) (lf 1144014369366474806) (lf 61028197556239) (lf 61028197556239)) (node (lf 137455262646450) (lf 87970460631054) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 95117487743109) (lf 918841538850160698) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 10603724830) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112082825364) (lf 9372081019704308629600) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195149) (lf 882809991307231294) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 1080950781651435536) (lf 10403094675) (lf 10403094675)) (node (lf 1384601) (lf 9371765736944066543656) (lf 1384601) (lf 1384601)) (node (lf 778319) (lf 1004407181514620964) (lf 778319) (lf 778319)) (node (lf 3293509) (lf 936846586813218866) (lf 3293509) (lf 3293509))) (node (node (lf 12550627467) (lf 9297870665461944008728) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 15033172032) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059530792) (lf 7674611221371986198536) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 107212047908880))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 14227767324) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 9371864826031473524794) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389615675) (lf 6567833605142233874452) (lf 8389615675) (lf 8389615675))) (node (node (lf 87420906365063) (lf 927851487487967304) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 7822239229252087496734) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 950340894631034892) (lf 1630359) (lf 1630359)) (node (lf 3522845) (lf 6494019616045590200356) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 9298167911833444024360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1071972721200316458) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 8191210140627843104910) (lf 116558433779736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 16107814990) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 720657313635139596) (lf 1941613) (lf 1941613)) (lf 89620398735384))))) (node (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 8264952076524132401176) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788191944845590572) (lf 747685508469276684) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79791760605869320014209030) (lf 548928) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879653513) (lf 819754091852234780) (lf 11879653513) (lf 11879653513)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980599019) (lf 855765300845985812) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600770206283894702214) (lf 1135017070347386952) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319405306755432466) (lf 7822257243650597011486) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288969) (lf 1004407179904008204) (lf 6510288969) (lf 6510288969)) (node (lf 3490079) (lf 6567833613938326896676) (lf 3490079) (lf 3490079))) (node (node (lf 954862087049461892) (lf 6863008529720864587792) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12483723436) (lf 100067101294636) (lf 12483723436) (lf 12483723436)) (node (lf 106994141370981130044981282) (lf 122607358509104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795))) (node (node (node (lf 1597587) (lf 13086752796) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 954846689523925016) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634004080183119200394) (lf 918833285130879028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007367613317292) (lf 738667311682322444) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7379454317793767399558) (lf 17047249022) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1144024264971190300) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595473) (lf 131956428505152) (lf 132505178595473) (lf 132505178595473)) (node (lf 14093884496544902398014) (lf 801732003874881574) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170917) (lf 1080976071358775326) (lf 12148170917) (lf 12148170917)) (node (lf 2056415) (lf 1062965520469164052) (lf 2056415) (lf 2056415)) (node (lf 3391789) (lf 6567806593440074252326) (lf 3391789) (lf 3391789))) (node (node (lf 12282159239) (lf 9371873810140984098832) (lf 12282159239) (lf 12282159239)) (node (lf 11732696719070832541726) (lf 116560312827956) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7315726437) (lf 720652915320127496) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 10846928731713944436742) (lf 1135039057694261272) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306960662733) (lf 837769590544482358) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192107217) (lf 882782500563746828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944059559941) (lf 918841538581725238) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 756691603112132638) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 9372081008709192351820) (lf 1990867) (lf 1990867)) (node (lf 3227907) (lf 882802294725836848) (lf 3227907) (lf 3227907))) (node (node (lf 114909770817673) (lf 9371630615761105649680) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819292311) (lf 109962437656616) (lf 12819292311) (lf 12819292311)) (node (lf 6241820701) (lf 14966587496) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 936842188766707754) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1143997876691763224) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 109963645616186) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 87970057879560) (lf 7047274535) (lf 7047274535)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 131952669949980) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 9371873831031705026614) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 801728704534691860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7527046280383705464964) (lf 1144016570873266234) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227708629008) (lf 139648580960286) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 974931) (lf 1004392885984198664) (lf 974931) (lf 974931)) (node (lf 3178773) (lf 1062957274937262148) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 7822176171160722800656) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 927833887450071080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089183) (lf 116009483534372) (lf 2089183) (lf 2089183)) (lf 3359055)) (node (node (lf 1279072873654419468) (lf 7822176175558769311768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 792708308992917512) (lf 7315742763) (lf 7315742763)) (lf 107212584484888)))) (node (node (node (node (lf 1138821) (lf 1144003925751349272) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 7822239225953552613400) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362699792580) (lf 139653010145376) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507057873069) (lf 855771899526365196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110510650499207) (lf 13826023502) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 1135007169977434140) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750412305) (lf 9372080998813587701818) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 765702107344224292) (lf 16846315707) (lf 16846315707))) (node (node (lf 927828394254614662) (lf 954875282128011340) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 900806791725056030) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007709) (lf 122606285078542) (lf 1007709) (lf 1007709)) (node (lf 3227941) (lf 8781442902787499622436) (lf 3227941) (lf 3227941))) (node (node (lf 2080579607) (lf 837748699823554576) (lf 2080579607) (lf 2080579607)) (node (lf 16912908460) (lf 138550008840236) (lf 16912908460) (lf 16912908460)) (node (lf 1876163) (lf 122607492726834) (lf 1876163) (lf 1876163)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 116559171977244) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 1080976070956122136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318350) (lf 6567788564747913576460) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2885804043) (lf 900818892459933748) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 131955220398108) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 9371864833728054919240) (lf 123709085556881) (lf 123709085556881)) (node (lf 1148555359906676926) (lf 1062940782262845478) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88520417992841) (lf 1144037461594194016) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482917) (lf 8265096195010743402526) (lf 1482917) (lf 1482917)) (node (lf 1728667) (lf 116009618112550) (lf 1728667) (lf 1728667)) (node (lf 3326257) (lf 792724800862027814) (lf 3326257) (lf 3326257))) (node (node (lf 10330573011789929414664) (lf 1144046256412147728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833759) (lf 139650057355316) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852630117) (lf 630578722407284744) (lf 7852630117) (lf 7852630117)) (lf 3195253))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 10603446300) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 8264979114614571089974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 738678309348737038) (lf 16175177937) (lf 16175177937))) (node (node (lf 42334217805837) (lf 1008913531129298998) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 1080956280149180446) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 1080987070099095636) (lf 64327135043605) (lf 64327135043605)) (node (lf 3318163) (lf 1071953479075741744) (lf 3318163) (lf 3318163))) (node (node (lf 7674566190327676371080) (lf 837748699420655632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282405017) (lf 6715425583125804515368) (lf 12282405017) (lf 12282405017)) (node (lf 15101305045) (lf 14161281140) (lf 15101305045) (lf 15101305045)) (node (lf 3506497) (lf 801737498480230448) (lf 3506497) (lf 3506497))) (node (node (lf 3959660571) (lf 6715326495137909162008) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 16107651130) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7674584199774221926408) (lf 16040911015) (lf 16040911015)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 1144021519011135528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 12080021532) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 9371954895824997842998) (lf 131405666967695) (lf 131405666967695)) (node (lf 112434676543674628493180980) (lf 1062937482922655764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 116561319460928) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 1080962877219045406) (lf 132503030800529) (lf 132503030800529)) (node (lf 581655) (lf 1004399483054063624) (lf 581655) (lf 581655)) (node (lf 3408153) (lf 10738368616) (lf 3408153) (lf 3408153))) (node (node (lf 46732801187861) (lf 9664200720) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824107) (lf 1144006672785080360) (lf 12550824107) (lf 12550824107)) (node (lf 12986944728738600517712) (lf 950356289807319082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 98966247473176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 116561923440716) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 936823496263729160) (lf 15906726091) (lf 15906726091)) (lf 10201096216)))) (node (node (node (node (lf 1138823) (lf 1335324) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 837753097870065688) (lf 352291) (lf 352291)) (node (lf 114362699776136) (lf 6863008549512073887796) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104396091597) (lf 1062937482385784844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110510650499205) (lf 15033983072) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815948431499) (lf 112155286831132) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750363153) (lf 1144024264971190336) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711436586065756252) (lf 882795697656070180) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 44531361898509) (lf 131955087138892) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 1008893184392560670) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1007643) (lf 122606285127700) (lf 1007643) (lf 1007643)) (node (lf 3162407) (lf 855774096939008036) (lf 3162407) (lf 3162407))) (node (node (lf 10268893331) (lf 131951059533840) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 9371783753541599313964) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 950373883738456132) (lf 1892547) (lf 1892547)) (lf 3211625))) (node (node (node (lf 2483134469) (lf 16107724828) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130181) (lf 9371873814539030609944) (lf 125905424130181) (lf 125905424130181)) (node (lf 100344827939109294114947140) (lf 1080980470881746996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058063) (lf 6567806579146423091212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13624254603) (lf 837769590141796387) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 131956428505116) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609906966728) (lf 9298167929425630068808) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2089185) (lf 801734202898137130) (lf 2089185) (lf 2089185))) (node (node (lf 114909770817679) (lf 1144052856904466556) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 116010289201200) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309875) (lf 936839988938145830) (lf 3309875) (lf 3309875))) (node (node (lf 10268893333) (lf 10200776728) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044446) (lf 112162400469046) (lf 139650796044446) (lf 139650796044446)) (node (lf 7852564517) (lf 720657313366704136) (lf 7852564517) (lf 7852564517)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 1008893184392282140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8707854107422429315212) (lf 918834384642506806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 855771899660582926) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017453136398098436) (lf 102258876825635) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218125) (lf 98966650126366) (lf 15906218125) (lf 15906218125)) (node (lf 120960574963908) (lf 1144046260975550548) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293449) (lf 97867273142322) (lf 3293449) (lf 3293449))) (node (node (lf 7674638256168252833928) (lf 86871082516496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499289) (lf 9297969753449839362088) (lf 1499289) (lf 1499289)) (node (lf 16980353229) (lf 950356289404665892) (lf 16980353229) (lf 16980353229)) (node (lf 3195205) (lf 96764808724528) (lf 3195205) (lf 3195205))) (node (node (lf 10671579275) (lf 7822131139562495524888) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 13690830912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760168) (lf 7674593206973476683784) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 878285499884830736))) (node (node (node (lf 22541666164743) (lf 12214255651) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 13422362652) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 927843783054721082) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 7231862348601457147924) (lf 2056315) (lf 2056315))) (node (node (lf 9961593089371192508422) (lf 139648916504640) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131953275011216) (lf 7379517371482252951582) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728663) (lf 116007604387848) (lf 1728663) (lf 1728663)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773))) (node (node (lf 117108257235091) (lf 123154966773776) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845856939) (lf 8265096200508301541416) (lf 16845856939) (lf 16845856939)) (node (lf 15101304993) (lf 950373881993625642) (lf 15101304993) (lf 15101304993)) (lf 3391835)) (node (node (lf 105014166282383) (lf 109961363914776) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 139651667968076) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 1071931485487693832) (lf 16040943787) (lf 16040943787)) (lf 878301993096364056)))) (node (node (node (node (lf 1204363) (lf 107214597963804) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 1080966175351324696) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 9371765743541136310324) (lf 13893214411) (lf 13893214411)) (node (lf 9298240007368016167116) (lf 6493992581253686394892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6198790635083801870468) (lf 16912449571) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 16106651676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858316945) (lf 1144026463994478656) (lf 114912858316945) (lf 114912858316945)) (node (lf 2072797) (lf 1071946882005975076) (lf 2072797) (lf 2072797))) (node (node (lf 44531361882121) (lf 1008922875703066708) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 7600959365160463040542) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 950356288330924052) (lf 1810635) (lf 1810635)) (node (lf 3162411) (lf 936838889426518052) (lf 3162411) (lf 3162411))) (node (node (lf 10671546515) (lf 8265060158517142978576) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 100067638165556) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 129757338239080) (lf 1925283) (lf 1925283)) (lf 3178861))) (node (node (node (lf 4630814725) (lf 139651063988252) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 9371900836136794882072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871749) (lf 9298167918430513791028) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374758) (lf 8707655913298387664908) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11476885643) (lf 100060054945846) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 92369580261406) (lf 11611234469) (lf 11611234469)) (node (lf 696403) (lf 9298167931624653324364) (lf 696403) (lf 696403)) (node (lf 1974497) (lf 1062942981286101034) (lf 1974497) (lf 1974497))) (node (node (lf 114908697043081) (lf 7526956208386795044880) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819292339) (lf 94569274638376) (lf 12819292339) (lf 12819292339)) (node (lf 8389402717) (lf 116011228725310) (lf 8389402717) (lf 8389402717)) (node (lf 3391803) (lf 6567833617236861780010) (lf 3391803) (lf 3391803))) (node (node (lf 10805780629) (lf 900803493189877784) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 16107618358) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 765699906710355976) (lf 15369543845) (lf 15369543845)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1135014319085289502) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 11274616860) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 9371846809433940754486) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329415253) (lf 738678309751390228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112709673787525) (lf 954865386523361338) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055115281) (lf 116558836432926) (lf 26941055115281) (lf 26941055115281)) (node (lf 729171) (lf 1144052859924365436) (lf 729171) (lf 729171)) (node (lf 3244301) (lf 104464342908990) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 9297870661063897497616) (lf 12013707411) (lf 12013707411)) (node (lf 100067639099544) (lf 837761893963087912) (lf 100067639099544) (lf 100067639099544)) (node (lf 1040479) (lf 1004417077119418404) (lf 1040479) (lf 1040479)) (node (lf 3342661) (lf 1071954575231877170) (lf 3342661) (lf 3342661))) (node (node (lf 837756402512576650) (lf 9371657641756916432920) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 1966144) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353596925313064) (lf 6567833598545164107784) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 1008913528579162128))) (node (node (node (lf 40134926016521) (lf 12483584058) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 15033171996) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125265038) (lf 8265096210403906191418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523833451) (lf 7674638249566820237332) (lf 8523833451) (lf 8523833451))) (node (node (lf 113809185431687) (lf 954873083104755784) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 8264961087021922041886) (lf 32439284441139) (lf 32439284441139)) (node (lf 122059885166742) (lf 122606285062156) (lf 122059885166742) (lf 122059885166742)) (node (lf 3359007) (lf 7231889378995314442276) (lf 3359007) (lf 3359007))) (node (node (lf 810731505810817156) (lf 810727102059282448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840493) (lf 9371954888128416448552) (lf 12550840493) (lf 12550840493)) (node (lf 876645) (lf 116009886187562) (lf 876645) (lf 876645)) (lf 3408225)) (node (node (lf 8191210140627843072142) (lf 123155503644696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874309) (lf 138552290541646) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797)) (lf 83567380529176))))))
set_option maxRecDepth 524288 in
private def p23434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c01e8fcd88522e4c1ec4fc38f721cc2379c1b30da71b4c37947b38cde05cc367c6cf0f653eb61e483ea9ef301b427f47b18f4e1ec21c6c32f07192e4e32c87938eb61b2c3d8866c871b37d411b89691bda16d43c985bd1be22e2c6d68453086a2e4c15f838d1bb92e2e10d804b05a208f21c6c5e7042e0e323c9cdf512d237b42da83c5043608fc12182bf05a20b4c015804f1bba36b46f88db9042e02b42f38435099e0a441ec871f0f721d5238dc06704b11b7636e87bb0e5508de6fa8319046e086c5c58243009e36e40258dad00561e4c15189691bda0f147d685b5057e0b4c6ee8df10e3602b421a82911f7203525c5c7931be61e4c15182370b7a2e2c6ee8df10e36169418c89691bda3eb41c6c0ad086a0e323c9c237063208ec6f1821b047e08f42de804b1be23de43c9423786323f0c7d6823706c20e1a7e1c25f1f5a0a8c15f8ddd04ee375c6f785c705a20b4c6d68df1015a179c2d38fd505213eee1698df0871b18243cf86c307191e9623b84fe8da31b443d247178f721c5a7d6c2171bba0afc10c8de9042e3eec6ee4b8b857e1e4a11bc3190476378c10d823717160a8c11f823d0b7a012c6f88f79856a36b25c5c319046e086c5c585bd05a608fa5c5c2371bea1e4c15f8ddd0e3637c42d7831912d237b45c58df385a236b25c5c0ad086a3eac14949698436014c2df82428f2737c418c821b1f6608f46f6804b12d236b238dcdf10632086c2f085e71bba0afc7bc823c846f1c6c15f823686031e7c30442378e3637cc6f782771bae171c11b8de904be37747e68fcf06021c843628719049600245c58df10b4e1e4a5c5c2d30e3708dc6f48fd90e3525a6229843517151c6e6f98def04ee375c2e382371bd2097c18c823b1bc6086c122858b0b4a16f42df8df11bda37d41e286590f26377443980b5053e038c1b581111bd60b9c19c872d04921b26364871a90e7086c12285bf1bda16f46f8823b1bc636b4229843510e625a23c9cf690bce1c942c386d10f2537ce18c823b1bc6086c1518df31f5a37726f9c2a31bde09dc6eb85c7046e37a412f831904363f447eb8df31fb609142c585a50b7a16fc14f8df11bda37d42f183c50cb2161c1b5878d1bd61b1419c8fc29fb708dc6f48fd9809e36e418f8df49faf0c647e882a304363eba7e8c2a30476378c10d800f016a09146d685bd056a37c27e5c3cb00d211dc2e683fa9ed3179c1474237846e36e410d8319009e3f44122858d1ed20cdc0af831706de3f2c6ee4fd184be0afc7eb8ddc8bdf187c2f6c5ed0bde14da7e7c2a304763f3c6f14fcd9bba0a8c12f823b1fa2378a11bc2371bba0afc7ddc31904363eec2c5858d06de0c5c00f829e9f770c6410d8245001e00441b783170b360a7a7d8c04b1b5a003c11d8de304360ad46f8836f1f7508de18c823b1bc6086c7ec82371f5b0a9c1548dad1be2012c2de8244846f0c647e683371fb237bc11d82771bae097c6f1821b1f6216342de85bf046e3eb418a8df11bda10a400f85e7086a0a3c6d6871f01ce1b0c088872905cd3ec618c8df50b52171c10d8245002200ac0258053062a36b46f6859b078a3ec421484351be21a743124fd984be3f5e15182771bae37bc2e382d31be2179c2d3828f1fab1c7c3618fd38f2a175a7e6c25f0476378c7e682a31fa309dc6eb8def0b8e092438c86c50e423f3e7e4828f1b5a179c16a8df09f9b0c647e5c25f0476378c10d82771bae37bc2e382490e321b143908fc91b5a012c12285bd1be2179c154828e9f9302b4153828c84770b2411d4fc78e323f163dd87209f871c641244fc19f721b6a7dfc3c900a616fc1f34fbd8792014c2df83e89f7717c414f46eb82e21b3e36786ea9f731ee438f4459816a0a72229c4590a3e114a7dbc42308a91b863bd86e08eb31b7c305c7b50eb10e3638f829084770a0410d8fb31bda3edc11d832f047d08ee0278db9009636b4015800f078a086c2c585a50b7a08ec6f88df5086a133c1ec87550eb21b0c364871f0f420a746ee82170bce02b415782930c160d8434a838c9f6f0a047dac21b065e08f27d9c21b00a616fc120470f8f6a1c3a439c0bb10e609142c5829c9f6302b406a86c30e2e1c7c124828d066e0bfc1b083111bd1035636d875501aa05bc1ec4faf8bee0a727d6c5a50b7a37c42f3828f1f57182438f87b90f3d25a66d682db1b6a054408a89688c4f153c2bd46238c46162c3134fa9842e016c125410d8f961bfa085c10b002e04327d3c0590b8e092a7d2c0c10a6d3e8e05e85369f43158c7cfc4c309fd374613482611ba1341e2fb86409a0b341468384fe9f3b1a4434785a29f373dd41008f9983ae00a27cbc5f50be614da7cac77f0bbf1f043b645dd8bbe15f42ee4f9383ae030a7c8c76f0f6e1be27c7c6f71f1b1f043bf4439883610e27c5ce9705023b1a5f5ce050502382a5e3cbc7075a2faa7c4c3a9177913ae27884eb0d4d3e1e2b283f1083e126c23d4f858bee0a827c1c6ff0f961bb27c0c6a71eff1c1c3c387ce86c7073c1b14f7d8bf614da7bdc0bf053e0ddc29b40bf86ea02fc14f4f79801e0a727bbc5c50bd218ba7bac19f03aa08027b9c56103923dba7b8c1d903f50cee1c982ff06753dbe1cc8f6a9edb156c280853b0ae13dae0ca81ec8adb14f424a8438816f14242b640b3816602dc29b4f6982be0c527b3c2130455) (q (ReplayFast.packedGroup 6 0x1bbc0d84f818abe3e027ddc55f1f7540ce2b481a503b20802818c1cf203940be20f8536a04f156c29f8679204d40b637d87870f893e067c081ec9fa315a47e847078e0e07b2045c093011600a239fc7c10e7d1cee3e5873a8ee70fbc279c7cb0ee613ca3d5c5171fa91d463a987508ed31eac3b4502b80fa06ca814c16b03613dfe2b083a51efd11262618448a04f1a9c7ee8570a04b0e4c1dd42ff85fe0d8a811c569075a3dc226dc17b09b540862638536a03f129c23f501d82d2078a80dc07d035d3dfe33c8f7f1ed53fc628384970add3f3e2a08fce8dff1d243a787cb0f0e1bfc3c28ff103d91b9e26186e6a0333f3c0c7878903da1c263a98708a02f1544257857aa02b15042848fcf0362404e3c090118f6e1bc26dcc7cb1b713dfe7bf8fd490e721cc0f647bf8f821efc34c500f8cf23e92806c6811f49402e3a4874f0f961e1c37f878503da14442b84fa587363e947ec4ff98abe15047fc4feb9fd61bfa804c46f0c813f86024817f003e03aa26ec4c309b91c1e3838fe10779401e2b3868d075a1aba802c10108f5400e261855309b5400626184da89af0f6c26b4fff80e206ca7fec4c309ad3fee3c387849ff314247fbcfe50ae13fd60e781e29fe7078c377cb850ddd1d760e4818f0eba07b27c1cf83036102a60c78df0814f029c00680a89fe313942b84fef82d636d625f8db49fdb19f434b4fe98abe3fa27f5c7cb0ef936e62af8db89fd315c43be87cb1b731bfc3e48db883af075c07c81f89baf141425f8dd69fcf3db47f2c3bb1fc71e147f0c7870e9d3f5e29d8fd69fbf19e47b68fd51fbb1df47edc7cb0f913f662af867507361a9a7ebc16d1bc53f562af8675074a1a9a7e8c3a9034a3dc27e7c5090ae13eee3538fa58f921f2c3a483ba9f2b0e742b0853f0f3237743df84e30f821dfc2b84f8d8cea0e6c6ee4f7b87e210526facdad0d2d37ce3e087be9be315841ca81d303d937be3e1876f09a537b63bf8f6c9bd71dc43c387c50d2d37a634b8dad1ed91dbe3db876e9bc712fc28084d31f2a3db26eec55f0cf21e6435387bf0f821f326ebc4d303621db63b687c10ddd36e60f684f10d4d36d6269876f0f6e1be40f14dad9f1a1efa67ac309071d33ce3c3870697273e3c0f14b858f821bda4b5c3991ee621ce1dd879f8dfe1f2c3a447998cf21a5a3c7c1c91ee61d760f187358dfe1f2c37a473383323dc2313c5630c4d1c860eb81fa845700fc115471f8aa60f6c26c46cb843a13fc2e886ca817f087c05f8fa505390b1e02480ea853f04ac07140ed8be202d4163829e81d303a400780ec8e3302bc14846e78a9e136a365c06d04b11b2605d829c8d8b14dc059844101d51b0e7dc870a8bef1dec3ae45e18e2e1c2a22cc4410a6d0fd62e385da871b0fd40144303878a133c1eb42c38bc6181a068c0ab022a034214dc213054a0a3214cc5d109fd08de1c68277046d07763da879883b707740ed8028846f0b0c1c6829b1bba085c6eb825f1bde171c14c87210d8a1c641258005046d0a66161829b1bba0a640568df285330a6c6ee821705320a442f38fba84771c8c3648fa8846f0e346f78231053608ec6ee82170532097c11b8de305a20b4c6d68df10bce169c148871f0d861ca43cf82e70c12032c53742c3853208dc1978b848543019c14e859304b90a6e10d830306c20b0c2fb82a108b20b0416185f7053602ec3994459858617dc14d830306c20a6410d829f001e02d443942c3865e0b0a14dc303071a08c41b0821b05350c0e1818de9064e1164161c6e705861cd222cc3031bd20c9c22c86e705821cca22cc5f7043602ec22c43038bc21b2c37382c30e6a0b0418187328e6b08ec11b865717551cce6d682370476378c6da8151022a25aa181c38d04ee375c18183391bd60cdc35683b903ee3712373c299046e2e12365c38d04ee375c10a8237066637d46dc865902b20c1a181c5e1071a09dc6eb8215046e0c0c32c8df48bc337d41c682771bae1ccc3628719042a097c6f785c70496016c6da80bb00121cd4365878f043616a432c85870bc2116615f829c853308ec6f1821b05460a642c585bd1be20ad41548dad08b237722fcc5c50bad0a6615187311b720a6401a8fce85330a8c3988db90476378c10d86e71be20ad41548dad1bba012c05a824501d60cac6f48df5016a086c6798cf50bf2133c14c45f9885237c42d780b5046e086c6798cf517261ecc14ccded089611047bd85f90a6e0dd414c46e785461b9c7e7cdad1f9b012c7d8c21b065e09121f5c3c9089a0faa3d9c3c50b6a133c1ec46e785461cc46dc86e71be91cc610d804f066a0912373c2a30476378c1538ddd043617c405f823719e633d40b386e7048a0cac6f487311bda3ec43d9843e9f630f241f586250893155426d443f889210fc29b47b38be2086c1bb829a8e63056432c82a3078a16d42678b9307b210a406786250d2a1eca373c23b1bc60a9c6ee82a3046e086c00780531f620a7c6f68de906c20f142da84cf043219640ac83070e621b0c373875502e6033c1ec438d846e08ec6f1821b071a0a8c7d98ded078a3f3c120823f001e00ac025804f1b5a36e415382b51bba37c47d885f1053e37a41c08df50c4a16d42678fcc9f9f0e341518fb31bda0f1411b823b1bc616942de8df11bea0ad41548dad1bba012c5c580b5066a0cac6dc8de901d6) (ReplayFast.packedGroup 6 0x40f2878c16b0a8e07245c9cb931f9d43be7c78fcea1db1eac3be506f80c241ba875c3cd0a6d43a629d856ea1cf18e423c50e59fd63db2871c5fb01820a72870c1d307461a047f450df809609123acc75907a942f607890bd08c907ae07881eaa1bb18f431d85a2a1b707240f650d987f613fa86bc3911ee143568668f8f0ae1434e7fd857081c702c407150d18d1a1aba867c3f108f142465c28df3212143360e481e2a1973fec2b950c9809a0f9284bc53b0a0212441e89096a133426426943018b0e0c022f2c5e50ee9431e186865ca18b19d484950c38b7e3eb2860cee91d56099474c47838ed21e0a80fc487203d42fe1cf81d320f942f628a81eaa1770fc425c50b9875e07ea85bc3db1fe142d602683e6a1671d8420450b1808e0282857c3af0d5d42b602e80a0a1570284854c01902fd429e3b487048edb1db40d64dd38a2e1a9a3d5c10d1fb61eac6e950a583b20802851c01f02fd3ebe05d8fae88eb3e5c23a8426a143064c0d9509f87de118a3bbc5d70eee1e5a6f1c04707c9069e0d38de2a13b15042b881c921371df408681eaa133177c3bf8570a12f414c2ef877f0add42560cf8028a12719e43535091a0861a5a847c0c300511f0e3e18696a11b107c23c508b8836118a844c51508c5421e0cf8164a10b1b343bc50838a9a3fb2840c361071541de02985bf0489407e20d8460a03b3ff4800817d07cd405602883e68dbf1b7c069500b883e11ea21ec43d0a6d1b7e00586de9fe30fc42074fef82ce400a7e4c0a50086011c26e4fa78086011c26c4f9b834e018e03184fe9ed30f7c7fe4de982ce13726f1c1a1005103561e280d49ba3157483b4db58a8e36d23e5c53f1bd11f062ad90148ebb156c80545618ac21d723ddc5471fdd1bfe2ad86fe8f7315a47cd47b58a76378a3d7c54d20391ea62b2901e8f4f156c7f845b985ba2e32115c5b904550a8610f82a08587169c1614719842a1c623cec2671ba11e461358fa68f1b085c7e44787842e3da20f7c56103dd091e10a82468aeb156c2ba430584320c12183c219060d092e10a824a849308541244291842e0a42146c21705190a4e10b8292851f085c1474295842e0a521eac3c507a90f5e1e283d687b30f141ec4229842608a2117c213045d118e2ae846289a712fc26945738ab615ca353c55f0d4d07ae2b081ea83e315840f846a98abe1aa2352c55f0d4911a62ae846888cf157423344618aba1182232c55d08c908b6109822c8df71e1c37d400b8f6a002a3bbc7bb0eed1e2e3dd87ae8eaf1eec3ab470d8f761c32363c7c10d8d1d8e3e087628e731f0439c47278f821c9a3bac7cb0ee91cf63e5873c8e8f1d1c3d4477b8e8e1e723afc7470ebd1b5e3bd86d68dd31e9c37445878f72161a3a1c7b90e85161e3c585868ef31e442c347778f1a161a28cc7790a311dd63ba85188d8f1ddc28c400b8d8e002a83fc5c7049b0854126507d832a07b62b081ec8adf156c2b744d78aa6135a355c55f0d553dbe2b08f6ea02f158c80b47218ad21c82399c5690e651ece01e87b28d93087c364471b843a1c6a7c2c5cf1a0d373e10f8f84848b086c12242438436090a1f1c3c907c50fa61e483e88cbb131c32e41658992059211fc21b047d090610d8240847b086c11e425b843a096a12ec21d04b915ee2b1857a84b3087412c4257843a095a12ac21d04a9136626184d8884f0f3421343e587920f921f3c3c907cd11ee2b2847a87f70f2c1fd429d843e0a7223ec56508f911e62b2847888ff159423f44818aca1202357c5670d5d08de11b8dce862f088418b431584420c52188c22106210c4e110831283ff15a40ff41f98ad207e27b8c5691ee107ee2b481fa83fb15a40fe5033875240ca076c21f01d93dd62b48f74a0f7065c0e242018ad2080283cc3f309fd41de0f5851508c541d600c8184816f14242ad81b3202602da839c5090de63db2838c41f08a91bce3798788a0df010404f506d8aca0fc427f41d78ad2075a6f7c6671bdd40f62ad903ca0d715347fa50638cce418a834c1c91efd1d963e287870ec937be25f854d1bdd419e3b887c49bdf1a5c0b78dee9f9f156c7e7506581f203f401450638a9a36d2811c199204515c62ad8570a0c33fcc0d6505f840a3f4282ec563040a1cca7c8c33106bd1ede2b0818f03d91a1e2a3816b1fe91a1634386850b451d863db876089a312fc0b58ff51f22134282dd01303591bc637887b70e9a0eea3a9c3970d023fdc2718fba8dfb1d4c37e50598332080c04d81c48f931f2c2af87c90d4d3fde2a0855b072e3fda82bc6810abe0e8433a86a69fd33fa482ac4e509c63e02802c68107420bfa251c56907e2128c80240df81be00a2829c4bf09a1414606581e48e0f1584383504f8a5613fa826cb850e951bde1dd88730e9613c43e08fbb0dee410a6dac16f1b69412e0b781e2a0930c7c0f146cd80161dec36650478a82072480cc56120313ebe10f8faea08b063c0d84f6b873a0eea6edc16703c5374e2b083a51ed51dc63c387708dcb1d4c37247679bee374c1328dda836b1f2c3b341ad836a13940d650438a2e143c0f15041836240fe808874c89af130c26b471f89861c7a81ec193202940a6282902889b7130c2aa84daa0771ae45c647858f0a1e1c3a783c0a07305ac0f148738ac221ca81bc395031e1e7e1dd879f1be140d62a68169203a))) (q (ReplayFast.packedGroup 6 0x320c1a7c7851ed903b6076838520760e2a076c32f01a246346ae80ed1b0a2dbc0a08d4081db0acc1528d9301da35ca15ecd2d1a960acc69c40d181a2158c2b482bd16ce343a184c5670ad20c2456a8395172d0c261ce839715a50af61c28b05065e0af41a6834f0bc2468c2948527061236548ba837c8bc313e42b184fb0ad235046828d5d2326083c6788135188e17846c24c4784e2364215ed17b064a0cbc58285290a4e33fc6968d41188e0e8415b82b106fa352c15e8d38a32b196418351938ac615a40e1812f041d17861588b3e81a345ec06842478bc2091a6c3c1d30f6d35362eb91330459026604c820a8a4b021436b871281a346b467f80d10a4a361c1c091948a4b33fc2b285250ace158c28d86c12352464c32584551a8a352c6a6845b08662fb28d6ccff188f0c642b38569065e0cc41928d2d1a2e34f46a880370b6e08bc0ac86590e163f0c1828307066e0d841c98c4681a334e467f83850632159c2b4832f06620c946968d171a7a354401b82b10b6e08bc0ac86590e161c4c7e186e1060a0c1c068896b201a2b528d5c2a70e5546a62b385630caa1b028cad1a31a81464e2b385630ca21b026c3c3850ace15a46c38381076d361e2b3856307161b041b586511a6a0abc6a54cef8c960bda63dc4351731317662e8cf904da358a62ec26f2351311e1da8d4095eb356467782711b0d0e862b38569232a2bd41d08c7b16352bd68ca85670ad22bd462e83a3188d365627d83250695362e32c8159060913362f38290870b15a42b3837f076e0e141518319065e0cc419284cd1a43468c8c944cd8a3640042b385691aba36546908d8b0b6e00ec32c8159045e1c2c7e18305060e13348068ae712d62a12266c5670ac615a45ed8be117ba2f8c56e8545099a43b28d4c27319cd2c162b385691609469e0338254a34b2b745ec80f112dd468e2b3856923462f4c1ce8adaa347159c2b491a1872a0e5c573519f8ac615a4105519d80c209526b5cd6b233a354c1378d6ca33b09a41308d629ad735646c382651ad5466e02b8084a333044c02b808296df2dbc6a04c918a0e3242335c5b70cb219aa8cac569232a465e1ce839b072e2bca8cac5670ad22b9c1cc8bc296df158c2b4820c960b0d441dc4ad18a82141c8764ac58ace15a456285670ad22b4456383a316dd2b462b38569072a0e5c56843a1874a0e8458251938ace15a45e2919195ba0e8c5f1518580b2461263dc39f18f5463e2e78258a31b159c2b483b6a31710142ec51898bd20a425b0c5c50bb12d7e1a283b880b7016c8c24ac596be2b141ce8b60a30f016c125428f8e163ee414751858b96092a8c1c405168d184630885a2a303158c2b4820b1a5945fe2e3824a9b9f02ec6e750e98a0243a28bec6750a02409a8bdc5630ad22d9e1ad820a96cb2dac5b3848716c945e62ec877b0e3945de2e7871aa2eb15942b480bb00ce043a364c0311ecd17c6036806708f50af62f882bd0d9144d62e291348e5702b439551358b5a44d48b950098bd6173c3239008a2e700dc7b3472b8bd20b9c39582908dbb0b9c36e80d28afb15f42c086088ebf021436cc75f0db145c6056829092230fbc2458462921f24444878028a2df17ac30f516d8aaa3ff28b5c63707ee11e2309c553083e127430983df089d040e0818f92a2d318a424051678a0e122c2b751498a0e45228adc5070ae9024e0498179038937562a08fe50ae10b06160804b01d5372e6ea826f04d209cc6e54dd5a2b609c41328dd4a2b7456c6e651659b8e3ab41318e9aa2c7010c05251619d263a9c1328ed6a2bf16f41204e01807600fc01b8e008f931f24380515d855a39ba8adc26b1de940c68779030a2b30a0c11e5157820219020f3c5bd047d07860f0851103cd4556286856ea2a714f42b75151809a02c4072514f81de062c0fc514d809e014c26c514b8b2e16743204095812a0a2402581569f8b3f14876d0ed0ae1452629f856ea28f3f6c35251439ffa450c8005145a0023ff40af914380a205fa8a0c4b5082944fe14c825c8f733dd489e82010f7214cc1fc847aa27b13f40d1847b084a00a2832c47f08fa13f429982009f3344bc832912f03fe07f40d18f98a27702540468028a27314242b85137813a055289ac5d922671dec38a50e583b207f283ed0e520f903fe1fc80ff08f544c633a9026a25f07540cf81faa25b199c3da50998a764262843c1d5210d44ae0c790f8a253063c3e051278bb2021436b879aa24b064c87c512383aa14da890c46f0971447e02080e488cb121c20d84649baf05b46eb5095834642527c1c16b0a0a07247c15005a00a1cfc3e69056a23b12cc20a47738aba1dca88dc1c90f6d375e2a28dd69f0706547c1907c9bd737ac269468b8d161aba88cc6030d31445e0ad81a8a0eb003483a5115831e3e0c3db51138a1e15c27eec6ab1fba15ba888c53b09a51d063a0856ea21f064c0d8510d87a2414a833d0670f313f16288850f1f011cae7e2872aa217073c2a681e49bf337e46d8811d1ca944261f884a1082943362a090cca20f0e640ca875d077544160b481b08f932e140f247418f921df237dc6fb0e8137b65c28dec8313155c30b844e830706240088182a20705ac3e051018f06119a87fc62d0ef143f600780a0a1f71dd437a50f982d21f02150c0bb054143de23784baa1eb19e46f750f382d6) (q (ReplayFast.packedGroup 6 0x3f8c2ba50eb81e618b48424c938e5e0b9a342c4c521d50fde1fb8684932f265c64951eb8b9a19024cbc497132d47a629f87989b5b36b434c51c78dd21d6a8b5c395238d455625486568c27130c2b2841f093a45ac309502f8aca40ba85ec3e109b140863ab87968ed303c485e84ef08cd18f620f863d20411c16382810d0ed21df48aa8462999315948b590208ecb32cc38f8cc88c27184c3b250218b463e7481051e787ee1ea2859c48b2166459a8f2c78322cd478e1fb84fea3c305ac26951df82d643328eec013004a05fa8edc0b301d5465e04e82e9232d47662488bd49f5b16ec7d651d79f7647268e483baa3ab013c0c351d38efa04347b989f0a3a30adc76651cf8b7e0fa238ec7470e39407e1f7915b0efa06d480f4feba1a61d3a6c3c3951fd6361a6edcddb20014736110821d0695472e2aa84c30d120dc422c8ffc829b05340ab80ef0906118a8e4c74b170a410a8e3c39917612c361ce8b0ca38b1bfc1dd5115839205a488a518584ce46126c2c2ef1b09470e544816d1569465e25591969f0b0eac868834b1f0a0df28e0cd93005146fe2dd8ffca37b026c4fa502d8a9a180c8d8902d0d31127e24f900aa37743bc8854b6f8a8a2dba80cc53f203146e6328862280bb017401451b7877a41340f251b5806208b28d9c445219146c62a580cf03c946be25884528dd7056437543df87be1362375c6eb0e6d46b606481e4a35302740ab51a385c60f028cfc4f50a6d46761ed8416a32f03840ab44b38966189a8c9c96905b142ce8598780a31b14fc2b84d4d831e3532236c46d09fd46062168698a2f7297c171894ca2eb3f2c27f5171873a2eba845c487211545be32290d0a1ab106c86a515f981618e45fd515985c62d2289bc3ab21a144362dd83e2a20b152488c50e7873a28122fdc5fb084d10e624484388ecb3e7429b443b8eca10ea86ac48908c50e361e5838ca1771d341df4b6f82da2dba85cc39d073231ba83dc39d181d41be1cc8bbc80df0fe4037506382ae11bc0a6505185da0b643278156890309741fb85cf09012d6e2d0859d079a2d6a31fc597079616741e6863e93cf0174082494193ce01fc4a04fed80a6430a1b3c21704320d9a7f4c04f1bdd3f1612a825700d60a627aac15f06520c5279cc5bd04853cbe07884629df7017404f4ef988561dd2733c67d0cf2323230fc58d0b36187a6fbc48722a537be2de82449bd725a420b4de5894e11f21f8c56507e23e7a6ecc5bf21bd375e6d68fec9b97183c2d14ca1890e32826d0c4132176105a345d16f0d16187a6cfc29d0d4d2c361cc839518a520c68cb883116193676006800f0209365606c80dd0051364e0bb907a9abf193c7aa4165832e0592418c3951abd20be25f85430d8d207e41788310051022640f881d0051021e043800101113646423884b0051217642e885f0051361625a91369ae712942bd4d6d8a6607e26b1c5432219357e1c983971605354e2a090ec9a9b199c6eb4d4b8a96414268bc19322091f2e33387ca9a270a9c8b84d058ace2e5a184c6791fb10b0613e83088207109408140b5816a0b0267fc04522b133ee0d290b88457084c115465b8b361654320865b0d5d338e0b78ce299f319e41ce8fe888c3122c1f7846088eb14dc05e847499e3418c28b8dee99d307642b486890aae14da673c1d903f1338e29d850121a9311e20d8910972f13141e584fe9703043c0a94b7b896211425b7c6671bd52d1e2a78ffc8ecf2d1c3b3826b04e23bea5b3c4ab15a52d6e34985368c7f18fc2404b479bee3ce41318f24914312d4569479d9b9622843ce8ef904da37621d1c3a316131a9c583c4f103d92c16258818886f30de429b4af5893a0622486c4830f76062447ec90d090e124447e490d921a122c47d418987920f340c44ad387920f2c04d841093d30f341e590e692cb12d404f48a19b96379478582631e5d1eee1e483cb081d1e4626283cb033b067427f459382de151c3c7444d9cce0c7472f40fb81f6109423d43eb89423fc21c2c5050f750a7628785172031085602685bb07d504fe45088a30b45016e1ac805a81a308543c8405b827e03441c2805b02820bc202dc13f01a20e1402d80ed827a0bc202dc0ed027e03441c284f905e60bc40a1812b065e0a7420a86510c96113402d8d6319ce460c6af405b89f2105418c85b31a8a338c018822d0e161c5c5a384051ada344c02d8da0889b13e420a8d9f1b3a460c67d429d853a354c6b1826b19cd0a7614e8ce904ca33e214ec26304e235b2076c0ed070a14a429385670ad20d441dc825704aa164c00b829d064a0df2184c13d20dd0af6030809e827f03441c284f915a60d6c1a88af513d21ae415e804100c2029404f825b027e16242c985cf081e195c2268624857b2bd41ad835113d22b4c1978385167e13e48cf8d39057a0c246a38ce305c2193c8ba8d45082a0554202896495eb2b4c1978351233a2b5662e8af495a72b4c1978d6a95a70d6c18c832f0662467c8c08d171a62351c2d6803b0b8e3532567d1330bad27a62b385630ad22d6c4f48b7b159e2e040c98509073a19d47e24ac5802603aa2f0c04b22bd0e8628090ec861334b469c82a51a6903b61c285630ad2146c198900101da0c241d0834d158a0b742f08ad3072e2c241a78b0695a7159c2b1856916720d3c59a45e18ace158c1ce83951912) (ReplayFast.packedGroup 6 0x3aa6f7c2ad056e38241598eb50b6637bc1908ec09bdf013401882a31bde08b2761c2711d7937be38986d719fe020c6a4c111009a03a407184451ca6046c75d4cff80ae394c14fc0b1053d1e2e3c58e9699473b041568ef0955734cc1568d488f173b9c1568eb88d43457473146259d7a0ab477641238c4a048c151878b055a0a8c07486a11c2d1e2e0748e088eb70cbc67f462582460a8c312875b055e0aac3508e9c8eb7189409182a31d1e0adc75f86a18d3a46e2312c12305460a04178432b8b8e483a091c2a32482490c06686250b7a0cac3988053008a048c1538e631d7236fc08e8ec1099e13744ba4123a486386492180cd0c4a0cac0228da700a6384415192410b7a1cc46fe84cf0d4225d417081231c26193c65146a18b7a1cc402984dc8c4b189470482a51c09189615882a71d1d0cae92082a324890336921924105463ad470582ab1d2216f455586a10c4a17ac7678ed1019a3efc7d9805321860ff412f8def09963b2c18c832b0b52171476185d90cb21e5c3c5866c819b0a8c1558e910b7a1cc473280350d421894768859b1d8e133c9238975019203343d9875b0dd2492412281e7185e004418f8ec306aa0c52924c319065605cc0ac8ec2a48f0aac74882a30b7a1cc426e5021a0421772555ce0b05563a4415185bd0e6239945559245865e37ba555ced1229a014c76384cf12ea03240668aaaa4870a8c074524185463b34074923e9d9b3b3415a82af1d693b3675f82a71d9948fe7058e170552382291ec6e101a542ee1038fd09f0342ec0d64b07873a2c1a274c4e909ce3e0291dc7cd0e021a042758df0a15f019c084453599f614d48575239842208340cc90a49f070e647c152378a8e05ac1ca8560a46b425427f446787de123423351198a9a4462919c16b20a548c61ce9046a3c343bc7fa51b1a362145c88247c38a8e47823b7c76f0a2e1f0a917c169245e078437c8b8520221d2c0d68123078148be090811f207f0f0481f81ac8873152c0658438a1f7157c2a384bf039e1a1c34090faa45b072467c46a78dea2e147ed877f0d4e138c2b8522b83b2066410181faa45306641018ce6a1b707241ce81e50dea04347ed90db09e2424a913c0ef022a08041c883bca44b04741e052238bea109a85dd011217544f62d5913c8523172c2f48290a443154c1ed844ea0b7416c2b8521f9fca3f3a25dc4b909ae12ea90ec4230211486e110821f06f902f605e8108a433382c0898dc0a2d745ac56c839315b506762b3819c8337066c0315217855e3bf28dac5b723690e7e5e28add073e2eca8f5c4ff1f2e47aa90ac39d039219e47dd84f110e52e3635f8b8c9bd712d46f5879ca097151c82552138406408a908c02f0b52100c26783d7241f40842ed520d837213fa904c2c919fd434e9048fc4a16716cc15b9172840b06641028ce6a0ab010c0c343638cfa0d8a7f1cfeb0779374e27190d294530e5c1dd499b8cea0e6c8eb475d8a7e14247f590248dff1d243ae86ff1fb6138c6e943a3a0aa0e8c3be49678a123f8c1dd47198a0e0fbc859423b84761c624a0c94112ce020403d899a92832504514520b885e10041ea4793899e1e4c181449988b61262750c31b063e3a826a0cd411a7e13fa904c3490d95471e30d8452a057005c00780a2860b19641824d738b6e0c8401d822c8523092c00282908823142c8154091871a00a404884108edb07540fc45038eda140a252c4a51ae51b3e0cd820301fa07e20b8c159099e19640b886cf0cdd0f660b891c707b136866d084bca137006400f81089f8f14ec29e8541155532fe0e4909b0ae51c1e33387068db3152c2a68cbe851b2e143bf8572810f16ac20180870db20f52124c28d1f8e0922903cf8f20d5481626484c3030d480e02b802d02260212900c5a70b8e462a8ffc2870386027a6a2c48f1e5d350e6a18d450a6d47f62a290a6a3f72e1483591f982ce1b9a73bc47908fa0fe40824e0184de45ca6ffce011cee37fc01e8e229cef00d401c8e76a3ef0a6486c433d8cea0cf27f8c1690ac1126e24d8ff0a3eb14f424a857282bb05740bf4ff78a123fda6b9c1011ae6081c28f852308f647ce27e81f8a3e300b42d38435227b100c1ea4db58222265e4cb8ca68e0f073c6da4195873206540e487069bbb138c6ee51118a8215c2853c16b0ac107c61ce81f0a1130d5c45e505583a61a0482a857483e33f6c08681f08ed306d408687689e5f14fc2b941efa1121df40f74831961a20c26b9c2071ae5358e28091108a07140c6b140d58072035267cc53f19f1375e0cf913c9ba314fc6eb918c8c7b01c4209450d8a7e36b21d1c1d31fb6043434083a289c3159c31e41ef81e2123c6e885750a22143427081ef214e3cba8f7c7ab23dd36e61ce8db883e307bc0f8851709d5444e24b915a9ba3123c2b990890ef91c1624780f10a0e1e9c1f7877d0e0a06d46e84b07821a3f6c35486ab0a2e2c1a3aec39d0e921d3c3ae8fdb1ff6444c27551ef8efa15ca4b3c96700fa2dc21efc3df048947b633c8698a20f132426383148f6f142488346ed8dda404408687810f6d43b603d81b299e73fec67987b7a27214443db508d8a12063c1d2867521da0a742888f808ef3432c3e746918cbe19943bc46338d2218cc8465089836a043407881f103de13bc844519f8a124632846c565083e12748cf908c9fc7)))) (q (q (ReplayFast.packedGroup 6 0x163219dc33b23e9181606591f51f1e07820bdc17b09b917560bd90028b1b3ebc67a837c8b070e74075450382da411222dc50b203511662a39038888b152c06581c90f923dba1efcf7923ed07b60e490cd0e6a07b21ecc4c922450cee7c78d4a85eb3df41be42f18e760cea163c04321550a7e0c982958d0e1bbc8144283806644f213ec16d0a0509e62848d1684b714240c990ec849b154c30941278a9a3fc2091c023004e077c34240f78942433a075c547214d03a60e4818f2069039e809910e819b0da41928312815f39dc085404d809a1b12041c0cd049a0abc1548083054602bc0738e1117d63eca073c32f21be2e2c2df8f8a815f039c7488e051d2e03dc0578e99088a03a2057c0f7015e048c6dd40af81ee169c20280af1c9e03ac0938e8d047e33bc74f423f8b8a116209ec71701a1049e13d827481d7097c13a40af80e203bc0578057023603aa07bc5a7022204f409581431b76393c74c80af00ae03ae0758e9f08b63ddc09380f681d736ec727840501d63a340b8c27b0c960bca075c5c704d603aa073c0e71d35049e3a386e281cf0cbc0738ec71bb2382a066c24d055e0aa404180cd1d363b2c073c32f05022e2c70a40e3899e16c40ac81710c060f62066c24d055e0aa404182a3019a100c1ff80e3065e039c5c5823d008a369a073c281050a3702071ce911c0a36ec091813d02863712066c24d055e0aa404180cd01c63a447058b8b06320cd476883df1cc9038e066824d01c60abc15180e704b608f4904823f001a369c2c48259024e381a12dc319066a37f41ef8e1881cf0cbc5c540e3819a09341578083054638140718e8d04f2039c12c85cf04b5039e1e7800d002e018407381431d32105c2178be484b709f474f825b085e3a640a1865505e9096e2d8825b07a909f60198dbb027a03a212dc5c50bee096a13cc429049a020c15180cd055e381413a8e4f015e16c42f38279027a36ec019913d0eaa17dc7dc87a30c0a1a541c58361052909e615180cd05e109d609582f081c7020c0718dbb024f09ac2c140e3810609341578e05019a0a8c07640cd8b62093415780830546097c066802b0066049c13e85c704ea38146dd813d01c603ac7274275824e09f42e3825f0b620abc154828301d60a7a093c25f0b620abc1548e911b8209e40938ea50b8e03ae8bc8fa8819b09341548083019a171c0758281010603342e385d481d73a4413b8ea4819b097c2d8824d055e0aa404182a3019a03ac7488e0b024e012c14f8ed12422176c7328797066a0b1a075c0cd0b1a097c2d8824d055e0a8c31282751c0e39442ed804b016204ac3cb80e70eae03aa312c083019a16342eac27b1d19033612f85d50b620934157808305463ea431287970f361d5c36b83d50852033413e8057010a0444335827501d23812335c0e91c0d033612f824d0552020c7488ea5019a09e4088919b1b81189612f85b10bb509f613e8dbd04ea36ea13ec27d05063a322eac5b122f1163612f8583049a0abc154808305460a7c09382831c0a393c020813d01c5049e1518e911c1639540228126853f0a8c6dd8dc11b4e36c4025829e8b07171c20185b108b345e406843df807a16c418187930bee160c12dc79b0ba9093622c8eb90b620f7c0418e8f0bfa0a8c197824d050a0a046df8ecd1d7a189491f86a10cd50936760832f0b620ff411e8b8b047e0034008804f008a38242c4858d1cc636fc21a8ebd099e0c0c3aa87171f860934760873104d63a8c12d83370682362c75b473196a6135c5aa46a18f2e398c02582c6860700f4181445981063a3c02982a30b7e3ec21efc0831d1e0f7c1408458858f1d5c16344599d7a020c74782a308b21a7e02783350479116622c8dbf01063a3c1518fb31d72100c731869f1c1210d48f887550e2e3ed4008832f047e3b042c684cf0d42093618f8eb7062a0cdc1a08ea300b2171c135824c8d4330ac614855322991a7e0258fb487bf020c74785fd05463b3491f804b1f6a0a8c0418e8f0bfa3b3491f804b1d8216bc22c8dbf04be0f7c39883350b7e3af475c840320420b1e019840307ae44f42658429030e007c16343df8546020c74785fd1d9a48fc02584591b7e398c3128eb91f7e473c225832f07bd18960418e8f1d8216bc31285f70f3619ae12f82771d463af42e384030bb118960178ec10b5e0c0c2018ebc88b3020c74785fd0546011475e85a708b23b3491f862504be09e475185c70bae1e5438b91871ca6049e09380e28c4b0a8c0228fb488b3020c74782a30eb5020e15182b3055a0adc75a8e09010636fc09e8123850e0bc2075c42907a9020e2fe822301061e2c01882ad056e38241598eb50b661894138840301d61164214812288b3100c13880310b6640841ea40eb822204ac0a18e531d76015c3af920a81070a8c2fe82ad1d86020c3508ca3064235cc38587111f861ec407583251d6e02cc1b0838b0d2a19aa075cd730e163f0c19082ad056e38240268d350bfa2aac151838f070e0d8434480b31d6e0dc434f86c4816705648ca4083854617f455582ad056e38247618083035634d40268331071e0e1c0c1815d1fc21a2426a845881070ab415b8e09009a00c41598eb50b6617f41518def1cc63524059822d0e261b5c67f80828167013469a8aab05460c64651831d1d6e057c1c78387030e155434480b32396) (q (ReplayFast.packedGroup 6 0x676384856b111e00540138023003a0624406819d076a20fc04483a50cea0e8433c87410a0e1f9a1d0c56b03120e84677419d901a15ac0c48709111e2044413819d11a22c1440148278392235449b907d073223e2401c56b03122efc0cec1c9074a354c3d5908d20fa141c3be880316ce0672408c80d03921c244538f7f10f92036384841b002a009c011801d10c236444268675073620345b3884f0a0e409c42f8b0510b5203640987e9100e064c8818856900f0f24400c5531ff91c2635a889c8837106c555870911111f9e415850916ce1f9a384cfd110fa0f342628ce90ef2403c453441b8b3a165c20d87090c82401a384c41b0ad60f342628ce90d81106e35a84b10792080c2b58189079a1314674888f083623e4413880111ea19e441d877f170a37cc34c85fd235e113c062855303c205ac477441b8d6a0f2425682030ad606241e684c519d2223c40391af0e1217f441a883b0efe1e045c28df3202220348f686991022106c821480d901a2494284816b221e0e3c1a888d090773f3c40148358ad6062441d83b5107e3cbc417c6791b59201e35a82030ad606241e684c519d200540138023003a031409490330fee201c41d8089201e20fa3fbc80d10061fdc408877d1fb60c22403cfcf0efe2e140f0816702d6106c8018925201e232a3ecc023003a1e7e08490328f23150481c47798b3a16842cb858f027d1c261e483cd0aa62dea349c77f1bed13a68778686895b12c407091c6815302a4444441b8792059c0b584dd124d0ed6245882b0f1620da1d1c75f10f9077e08e91aa83a71de482b4189831220d42a68547124106761e4890122da241a0c4c53f17d5048e1039016815302a40c486bb0d7e24ca054c18901521f640c4890d095a223c09185630f220d8400a8027004600740ef80890a9a1adc33e86950ac6074c1b0855d098a2d6c46a855109d2106c463412383122434256888f02460d84013802303be1afc0ce43958cfa1534885906b0d3200d405680d31f8213320cec6950ac60d8426289170aa21e7a091c67d03a6157420d8123105e1c047b741238d2a158c1b0859d0b421adc35f86931246153c0914189921a12b41d180a9111e13141e5880703120e54498819d076a233a2a1c1670f1d0ed64b58834872b1a0420d81d30aba0e54490854909d10e56340841b03a615742a184e883130e8c48a83a31252243425683a3106a02a4403839506c2223c011801d0312083408387df01e2395c68787910d6a0ed20c4c3c9079a13141e584b1031224b42a68709119e06743c889310a36114406290da8e13062449690bf0e121f4418486b51261210e3338f8c90132e147fa47d98d7e20223cfc6b716b512b61d188590d7e216a1d1c88f121a30a43cf83a310be1ae442d43a3911e2434614879f07920e8c3ec8d05031637c4086877d1eda12b44d6916d0d66248a256c54119dd0e8e1ca888f121a30a43cf83a321c2214429d84ac8fb30e547f389368f3f14fc3cf839503a647123cfc79f0cfa0f2400a8027004600743ec88610efa3f6c82b8d910f22146c02d8ffd10861f2c42b479f9a0a062c1e584c5033a00540138023003a1e7c6c883931fca1f6629f91670ae63514427848315a61f623cfc3950f3d200e8b388030ae530a605487f09007200c24187ba97d7150429d8cee935b223c8b389070ae6120c247885115a626b2486c0a90fe221762b48199172d2146447848b090624343dd8906895b0f24491916d126502a605484ad111d13a61cb923b09d21b1a3c5c4b50f7512b681b881910ba12b43c589370d0221447fb8920926f0f24493916d126d24861e489208f171414343816b0df22e14808877f221e3f3c514893111aa06943c54a298d0e2e143a58a2890bb12b41e48015004e008c00e881310c221741cb916d10ae1a1c5c28b478e960eea256c4ad17d6204c65188570efe2d1c7e7885897d719f42b488510eae00540138023003a2fac1e4854d185230ac6f488ca9853403c3ae893090a32d1c3af89271f4a232a256c8190cfa2d4c2a28505097e16841b0859d0d2a1a4c2ae81cf0d0e05ac37a86f9170a1bf43ba90110efe1f1c20d910f1f9e1a642fe8851095a1d7c61544ad87920f343af88c70aa2113c256875f177d2146421885110b2016c2a88122815330a405488130d62217c651877f1f9e1adc42c4ca387922e14343906b1bd2215a054c3c9072a328c35b80a919de411c490c92d22da2482677c3c9002a009c011801d103e45b441d40a9815204343be923719dd328e35b81d3072a40640548701170a0f2441a868720d637a44904c2998521adc67a8ca30d0e2e143bf8f6d0d6224b267ac6b71852141440c8687170a1dfc8c6889699df3db441a4ca38d6220ea614c8950792137435b875f0ace2e5c0c58167079245b47fe8539185630a449687c1107530ae00a80270046007446791e1011130a63ae88351fea41348124beb906a1d740444b4787922d1a5f2c1c916ab3fcc82247938d121e4a5a9c50516dd2aae80386b522951f261cd91308f2715a40ec86848f17158c5cb475f8ad21d5e0d28b968e8b14b429384fe8017002c3a247478c2a372a39ac5a908060c0a398c1151b4d1bbe3338d628dc71dfc5c2910a8d8b463427190928d43196c18a466b808a0292312c5c70491184e7d3809e8b1b40cc0ec91370d1a) (ReplayFast.packedGroup 6 0x85434a838f064a0cc46b8868f1a39085626182151aea0d3419283311ae2347432c84cf0cdd0d3626182151aea126468e84cf0d3a30e2114cd6f0daa2cfc16182291af10b0e2618319063a0c846b88d1d220e0d4c0c142298b6e35bc36a82290e2a1dec36887110f622cfc3058b8f0d3a35ec11184c30586181c3068d7d0b02161421485d90cde0ff41e88d7507ca43241f18de3001a340c2c48289086635dc3248b95069a097236ac26f1af1182e34a860a8d1f4204059460b9af209bc59f8359071d16c6261803f006e35d410a8d028b4317ac320459d9aee165e0a58d328b1f176432a8577880a35da2bac6d50e1a46d46bf450d87fa100c2028d75236635da250c0570232021224cc04924090cb626384c906d20cb418b405d8082131426480b100b9009e08d842f004d11ce23982b1056a0a9c782447388e638a41528e3888e70aa41598e1c88bb15dc10644399f7e3ff2200c4351b2d0dee2198d9886f3125c65541f18aca13d4239853683d3006400f8104827f0dec1bc4107805a047c04240278b621004305876b0931008e2868574803b227435c889d020e228c4448027112e227400a813f0942222c2838483093a22348a9877d1fb6129c2b2830910fa00743ab8840803b00541e683cb004600740f48b07020a45a209fc027112e22742ce85a10b2e163c0f887bb1116125c24887db111a1a3c21c813e83e322742d0858f0b3a165c0f886b9027d07c644e845d114e009c44b8889002a0f2c1e6847b01de15943dd888b22921df47ed81f1061221043ab887c8d1f00541e683cb08f60404420889d08ba229c23c862901de009c44b86790f76222c2838819222242743be84f1228d11be058812d08de42ba338c39d0dfd0e7e8b5839e810f00cc043463f805a466207ac50101e918f62a691ec8c77141491945b18b62482a2fdc14523fd17861588e0081670c7c05940cd867e03322b7c5050f850c0e2da83028a27150436c44e18c7e005216ac2d50bc1030606085fa88bf154c7b4445d93d2005221ccaf5002910de31d84e088371a347c24411813a4502027c335009e05fa203c1c305110f4e0e491ac878706640498f988747282c0b58a88848f1a3c8634005800a000c1238f66874316cc7b3429d85660ad470242098aa642f20f7c1ef04123c241348f1e841309941308f5083df3cdc796826f1ded07ae2b4853709ee07ea0d9c487134906762d986c8831313742ac41818c3612c432b40f582d64262079c5550f2503c691c90e4816f151442140a18d7e01e68078bbe802b0054013c6bf1139005644b8079002a0e8455588a6802b0e8400a802700f2223444783a30cea02dc243853d0aba03c428481930ade1d043be851309e60fbc05040f181e2141c243853d0ade1df40da8c4701de48a43f840f18fe22274450888a816f1d7c43e839b11110286384888a80f32274420888f002a009c3c588fd01e21ad403c88a7002a009c3c588fd014223ec461853d23dd02863c588fd22b61df43d5887c80f31ad43c583c3030214240c78889016e097c453862d0c560e7414e857519e61bb43be877f0f021f3c0f88db90ec61d846cf80f508be117428881d10ce2222c3ea888d0366028403c840707a643aa05bc18f01e62474485886f0a7a020405b40f3831e14241e1862d0c560e7414e857519e61bb43be877f0f021f3c0f88db90ec61d846cf80f501e6117c22e851103a219c40c4886910ce1f4c05081b300f242141e98406831306cc040888a83030d5c3f840f181e2407c44640f18f16222a013c88f0fb6009c44e80f1020f1ad445340f1891e21040f7839d111102a62b586c0804f227435c8015004e1de2050c7770b56169c21b4027913a222434a888f01521f6c013853f091e1ad42b987d90f0240441e483cb10ba1fdc28480a111aa064c20881b30c7a242a050c48f0a7e15cc3be8fdb061221f2013c53f11ba106c3bf8b850ec637cc41183c9019610e46a581e10a2e059c34b84cf09ba238200ac19d0fb600540ce80270ad62174106402790ba223c050818b004e123c2b58841031232fc40c40a1911e2174013801d033a008c0838d0f172d02263f4890a804f03c442040158fe208240ce801d074207ac011879f111e201c0ce8015004e060400e80a10ad6008c38288c30112232c03e816b042236da382c509091e15ac0c4856f0f0240443be855d002a009c011801d03261c1440f882b106e12fc1f786b509e619d441f470583261424887816b08222402104c1eb0a12223c247856b07920f2c3f4875f0312201c2b78781202220dc5df8209032618f40d742098a120f241e5816b1196064c7ff841283d706742b5888f002a009c011801d020e0624403820903021c143f4885b0a12123c2b581890ade1df408683c9002a009c011801d01e2063c0f58e591c9a072440f84cf1cb91c16284848f0ade1df40868015004e06042b58209003a02843f3818f03d61c140e4882a8fcf213c409885700fa1f9a20dc48f0792351420d47e989521eea3f3c16b1b6d106e87488e522da23820cec19d074302a4440419d833a0d5c447856b03120e8440c883b0efe2e14403841a8e131e2c44e441b839222543c887f08743106c0ce888f002a009c40983a106ae1fa44038857030205ac42d878b0962213c2458e6a876b122c6a143a1883606742b583570415))) (q (ReplayFast.packedGroup 6 0x33ac0038d55065e41dc6ba8403005e35bc13984c3099e1cd45b8875504ee04f202ec02f1ade33ac13980071aaa0cbc02582d101da2e2c24c824520ee09dc68e85a51afe35d46b4832b0e69015e26184c923a900be0038d550592001c6aa8d7f005e0a04003869f1aa900be6bc8d1d000e35541408fb31aea133c02b8ceb005e130c27a84f70806104c5cd805d035607140308d0300960b5411e8d7b06320c9c0718d7080c3130c5cd852b0a3a03140308ca908a2115c0a5865305f501860678aa480bb13d402b841319d635d4201852b098614744a08d330282052c6818d7708a210c46544057800e35543ad800705923552003c00701a2347201fc27f0579001e6bf8057000e00fc0978d32807f001c01f82a3007635e42d68321045e1c4c2fb8057015601746ba830307fe35dc0a38d3280bb015c01f852f0a561314264804700ba35a410e80611b2a423a055c0070156015a003c03f054600ec6bc85ad064208bc385871700ae001c6ba811b1ad2017414380b280bb35e42e3826500ae011c38a877b0e161c5c01f82230986461c688805d07d20ff4083405d8b2216ec02e82d8816735e42e382650166461c68840b380ae011c059411b80ae011c13f80610452027a083c5ad04ca0fd2003c03f054600ec6bc85ad064208bc38985f70e221ba4385871700ae131c26184c9099e1ecc181897507fa041c12f827f1ad2171c8c38d11023642b40208d03019605cc003815920fe35c419b83250629046e02b827f050e088c2038d32820f10a42618975014e40ac0d581750196447c68140d18506015a059c2291df502ae0a28d3280af03446b78ceb006235e42d6827102921c4c38a86d70ef6015c05580ed00fa340c31f8d110bae170c2e380b31ad102ae6bc8ceb006209c40a487150ef616b40838d7701562d846be410780ae33ac018827102921c543bd85ad01a235bc01f811f0236340c68882cf1af6480408340b384f61c6a055c0d11ade19346bc8057022233ac018827102921c543bd85ad05f209ec1fa8d6880af33ac018827102921c543bd87130dae1b842d680d11ade02cc01f82a3028635dc0b88d7d0156021402b80591a2235a413d91768157193467583fd01da340c109842901a602ac688813921ed084e1fe8597097905c667580310b5a09c40a487150ef617e20a1c405010a015c02c8d11020f35a413d871b0b861762068cceb020e33ac16d80d1028635e2068cceb006209b40a487130dae0b6c2508d1101a2340c08e808500b235a40b88d7881a333ac6bc826d0062052438986d70942344438a877b0e161c5c2d68b611afa11bc0688d6882e300fc15182231a060b6480491351af9050e01f822301da084c16c40b3816633ac6b78143020f00c413681490e2a1dec6bb8d7904da10142ee40b399d600c401f81710166097c13d81491af235a4389871500b21b5c3bd81431aee101490081071af60b3c681421389860ff42018d75088644320b8c0310ca235ec2d98d7904e2052438a877b0c9619546be8d770b8a462a059c0b305f1052601f82a31ece16dc6bf40b38166050e2bc8d32816733ac27a8d77028635e488e9182807f02cc01f814399d609c46bc403f828602cc12f803f1afe16dc10a82130a3a052417d86510d7a19546bc857b02e209940e1832d1ad2011c16041498a3a05140a4857a828702cc01f8225171902ce10a822d02860bdc6bf82150ca235ec1a9838f07161c2c198832506c23f0c68e80b31ae1050e01f82150286340c16182b704ea19446bd42c3971a00fa13ac215007e050c681822d1af20adc6bd8623202e12bc0a28135071e35dc6758d11063210142ba9202845b00fc10a8b8d07aa340c11681438a3a050c0a0857a845b00fc35e82f7042903b6261850c807f35fc2db821505e603b46758031007e35e40b882c3045a1c543bd858f042a00fc13d8d691af203b46758d7f0b6e00c417982c3045a1c4c36b805905ee044404284050b3900fe01f82f3167e0f5468180ed19d600c46bf85b7042a0d3411687130e2a1b5c3bd8d7904ea05c4688805707c6163c17d43e38222050c2bb808481db0bcc01f8215050e2cfc1ea80ed1a050f5615b869d1af50bce01f869d1af635fc29584c30a3a35e413282711ad233ac1418d1d05e601040238d031aea115c15b84cf086a2e72179c06107aa0852160c4c50992087403080290a5e14ac160809f0262030a141c4c309920cc482a403f9afe08546bc8171050635ec01f82f304ca09c46b48ceb00c2011c1eac5fb1a650bce2db83d4807f0a0c6bd82151af205c46bf85b7042635d401f832d0caa0bcc1eacacf06a50cb66ba83c51af635e429584c309ea14746bb840f089e0ffc2178cad17320f5465486010bee1a42141c2151af205c46bf85b70b621944360862305e610a41968d75050635dc1ff920f07a90a0e10a81711afe16dc14185f70e261e6c6b985db1a3a0ff420183e319d50a0e3d9828307aa347467583fd07c70a1c0a481c1014d0cb610a865105e616c40b88d7f0b6e14b42dd86210bd61abc2eb87970e1a08b46b9831d1a3a0cb46b841718b8e17146b481711af90d4e6b990b31a3a340c198849885e7085412f82f2827b04f46b44229838634ca10acd7f1ade08a415882b31a0635ec36a8215069b0c6419084991a3908562d885b7045a1c2c3888fc30f62) (q (ReplayFast.packedGroup 6 0x6c482d904503c60e9c016818d0322215442981cd001503a659a8c3b01d23362116c0770db908865ed923115bd07c60b689fd177607c453e40df81b6037a0f8cc071f9e1df47ed81f118121ad460241f186122f6a0c3c4fd214905b635c8c0482ab0e6c28483bb1f4a143c7f541418726375481284e509c60bc43a4413f82420ef209dc6b905ed03fe33e8146806b073c1b1854d210641ac8859049006903062848fe5231902f6060813e816f19e47ea87bf0f99029603484f50a6e07c405e40418c6e479a010c22d02da26f2009c1010042129c1a980a5002603fc020864b07c501060aa804102a5008601082ed0d720e3a037cfc70ae1008608080b7206602940098353094e15a435c838f02820084037813a8043050435c838f020202dc8198203014a004c1a984a7094a15a4010806fa276054403780dd1b2a17c40368dd7209d00865a28187168208845c18b7d004229a2110c193201e29ac87c8b7e830f27ac4f1900f13d901be080815101ba36546eb806e8283040405b903304be080c1af413b96ae2d645a7900f16a102de35c8388814b0404253863920ca0eb43598388802704040098203016e04ec81980a505de0d7a052c13b03b20404819821f0436088425384a502a201c40a0838f0d120df443882ab0c2e061c3f68391071e01c48ee80a506be0274224827d07a220747fc88d284fb244c481827d123d0f4628486f12141050610f821b07060b6430d8141030f22f445688f1104a44943fe4141828202940c388d3107a44944974187830e2074466851302d20876284905a830f0e6c80788391ff224aa0a0c80f0fea403c405413b843e086c1c3838905da186416c40b78406086c10e814102760a2408084a506be40cc1c380e1016e22b446c88f1104a08943fe40b7816e061c3f288050ff21d4c4074187843a061c45989131066238c2a58169039e41846f580811205061e0c388b5107a08944734187830e2084416853d0289061e1f2822510fd02de432886d10d61fac40a8ff710c5029645688b3115222d43f9881b00430e6c7fc40138026040425385690042053c0aa82cb014a13dc27e81870a3e14c420f91da80430f8c08084a70042192c0a940a599ce0e1a010c3e30202129405284fd034a06640c3851f0a66107c0fe83b3004202dc49588cd125e403c47840b7816e36141af40b7872218a41f48591216a0e4403883f50a26477426c8401016e141c24891531fba1e0427686750ec210241e888c887d323dc48d890907d2203a05bc90511fe22bc46080b711d11006009801b123223ac48788b1016e23121fac825105a20a43f283e98922259a010c3830041029608081f919ce07fc29983b30946004c00d835506ae02921f2c8ad116622ac3a988b487c70404253847d0f5214cc8f940ff820200a46eb8d6d01fd0f5600a85650d090f361908f4e879734646ad831f1acd0e5602c85c7224d0d4e1e683528187147c29180c286f70f2c1e68015094e11e47d790e308f50d4e1e58187002900860108ac4830f129c23d4025802600940c342b189ae274a14ec353053a3a741588e1686a73a448e88e0a856f04046f242ab88e60aac1a982b7242d0d4e70f82ad1c6900be056802f21650d360de804302fd0c062db803b2109001600286248237046c5a042ff8b5e0c020a3c39305fe051c1dd4339885a0e52197c3e709b90cb633d85e50d310cae3bf91f4860b352c28a856d079e1372181c68d06f90aae2398f0d1e820aac71f407783c2078c0d6802d039a072c03d80770dbd0bee1de87490e9e0bce7ed8ffb0d890b5676c8ee106723ac2167c54d212102ee05d8108858716b41388f668583349c2198d22857b140c5d4428d8106385c75f82ab1d390a062a9907084ef2fcc248849512e109d62a0828d03c109168a18182801b0034854423d8c36038422a422f86ae2efa116c16f02d2289a007c00f214505b60b68a9a84533e3c10a42258a8240c210ac5410f4d084e28483931ba9056635a8bbe806b056401a86eb06090616341868d071105d683586fb06c505ce04581c482e317341fd414b80ce44fa0a4c54d0a422e146ed41478e7a1d220a2c681072e050e1dd8fbb1ba61d3a059c0b30802366a09ec3510765046e5a683a5157d03b61cd8c1281c7178c21a860881a30344137826d19ed034667282731ac1021e26184f5010d02ce218837a8157175c3bd8c92810f3eb48868047082900be017870a80c30484173405d83ee082a017cfb90999001e0038d5500ba01140178d6f0a56131c26184c90a3a35e40308d75010e340c6bf8283065e0a1468e8f39099e35ec22b843516e630bc134831f1ad235c41a08314810f001c6aa832f000e355402e8285171501860038d550b7e01841688fcc80c3130c0038d551f7a01742068fed0a56147422a82d3065e41da02ec02f1ade001c6aa8ceb065e02ac0d58d7900c209cc02e82d31a0635ec08e80871aea0d744b44087886a021a055c0071aaa0cbc675802f1ade35e4139805d1a06047403082a305a635ec2d380ab1aea100c8f884350bee1e8c3cd857d0bb102ae0038d550a56130c264851d1fda3ef40298455030a12a42558d1d128626040b6897480c335e402e80071aaa0cbc67584f520ee35d4209840301563fa46bf80611a3902ae6ba8d03005e35bc295851d1af6115c15a8c7a80c3) (ReplayFast.packedGroup 6 0x15d61cb8bd08abb0e5c5e6451787262f4a23dc53317590f1e6368533187d0ef60438bae874705bc1d142a78736145c0e48f8320fa290a075c0eb08060a9a154d005187d0a9e15380eb0552291c1538a2901d60a9c64582a9940219e42af8547097e05ac28284d30cbe2f3c0e78687072e05d687d84d10dea2e1437e8175078e1cf47ed874b0f8e08641b29093077a18f419682a9085719cc21582fe854f00ac66f82a701d600ac2a384bf191a292473381cf246e1a1c2828b3b0dea1bf426884a5040e1f1c66690170d32157477c8cc4854f03ac23d82a71406303414fcf6d0efe2e143438bd080df0a7c7b6877d0efe3f6c5c2806f1426415c510406f8d0e01ba153c55f0222151c25f8679181614047b6877d0efe1cf45c28df30c7a15d450f81cf072e11cc1b28775054e3f8a2bacff7179d13a66478cdd09d2292a23dc02b01d6303c50284e917a503b62a386671bba43d2075c0ed06ae11ec0158c150aea0e740758a028aeb126407690bb15ca11ee076835701da12642ba847a89a7419c2694575a42a19e485d89cb0a0a2dbc1a88ad688f703b401584990aea11ec5024575a1762b9a299c16f133503b60768c108a2f0e6c29789dc81db126403c802b01da0b3e4b58bc281db03b4573905d07220d6c5d7816f0cce0b3c1dd40ed97862924076852e893300ac36043a7839212641ce8517183648b41d34517a0fa3dfc61f44999882126460f450d93b2277c4ee87c9139d140e1cd917c89eb151c27a850d0f8a145c281452f82d61414248450d8a8e0e1427a8a13142a1f143cc45038d2e31b407a8a1289eb3fec3b88f6d0ade2842276c61d0c210ca60d283af06520d2a26ccf75062913361d681d906f900ae35a802a898b3a94765826b1b81065e00c819721b112be7f38a06893f37d48c6429f853e290a015c6b70056302c1ad85010d6230446788baa88f30e4c5e7433983921262153c2a7067111d656b808715c90f5629781f8859f0b3c3a543a798da338c60e439595fe2ba4580808782de44b2015c6b7140200ac0438c0b21e22b8a160d1fd18d9021e10885670582021c0d283af0a6a33ec0ff8721225e14bc11c87a50213042432080670b360d2c1a88316810f05ac2828086858308441d68f710316440c605406f990e43cc628402b8d6e01bc0158a0081a707647b881fd09ee034a043c0871f9e1dfc3c08b8520221a1c15ed10f17610a7e643829f18d9021e5de8193052a2f32015c16b0a0a00ac6058fcf0f0240448878bbe80ab040424f402b8d6200ac02a8501148e33c41a88a0880ab27fc015c4cb02d6015401580870d620af47e7877f170a1a1c5e885471f9e1dfc2ef863b079e37cc5c2816b075e0694821879103c21a640e380c50bfa33ec100813708a50af63588bcd039e0e141a884a0810f2fc47e7877f170a1a1c5e4402b875e1ac40d291cd0222159c1a881d90d1a42947b890070b1a060c0948101026a03f409780f9026e005420d830b005200ac04380d30472190468385eb05b2014c22942398b9a13fa069c55908e9021e68f8ce11a460d046948d251a3616a41398405072901560b585050d62151c26584290ab201546058fcf0efe2e142ef86870c76322c23c843103c1015621483af0d6206948e6856706a2076434690a51ee2401c2c6818307aa04a407e812f01f204dc23a84c919fa0b04014868b010e08e402a406f8d621adc03780d3057a0e9c4e544ab92d6284224cc39920f90e9e1d3850123a644421d3c1c914220e6424c42bd80de034c4e5835113fe338c4f740d38d6e0af4069816b0a0a2b847e787812022443c56c40d384160af40b5850502221a8c2a384cb066e0d440c184a31f9e1dfc5c285df0d0e18ec06983890db60eac3a183a71cd1034e0f181e1071e073401c82a301a5128e59b8cf115d90af687886b7057a0d447c18c6d20de47f215ec1c902d614142a381e30df2404415e44a19752199c606449993e241f44ff44918de2443a037c06f09221adc570449180de11ec35b89fe88f707242a3850502d62d5223cd04303c210d4011406f95c6132c214850100de1dfc5c291df140111ce0e781e488df0eb4078445598d2403c6694443a176300a01ac73f0069104e05284fe881f00747cc440d82d218121f1cdf3170a46c2005c00b06ae0f8a204c1210ae5074e25882ed01c2080c0ab81c103a5002e0058bbb17b605041f1835b174d0fd6340813e85c3032417091b683a7186c25882ed095a080c82c83f4827f073c2a08fd903a61a9c3e881e50ea204fa1fac3f502a6373c32b440386b60e22200c59f00510fd67de82d887d301f438c43e387c630121f2c77d0efe1cf45c280359be600d21f1c00b0d6a27f435c8bdb1812301c1e8c39701810d8e1018fd082db18b417f400b80160d5c602816d17b61ad460482f797760bc68078c0684fb186c13e42ab966a2bf48078b3284fb0bb425680e106d6464a116c39b17750886865874e83e325ac5df41b1981248b4603400b94fa2f2c4fe81f10ad605b40058fd10422044460283510d6a2f6c6048fcf0f121d443c090110efe37cc5c285090a822e9c6038891112605a43d7863d0782078482d81cd056a00b4116400b83e20d4400540e98d6a3022005c56b041607c44fe816d0a120cdc0c1822101d20eac5d38fcf0f0240443bf8b850a1215040b48e6903c2))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c0c28553098615a4817853708420e147e7878120221dfc5c285090a82154c800816705790e9e0ea9142870b06941d786af04721902194c4c32006059c26b8329038e302c2a08b928653059c1948c0b0a8214247e7877f0f022e1480882bd9fea0af2194c569034a0ebc194820102020f7a160c02b05810ce62a085091f9e1dfc3c08b8520223fbc19c43679846084c60f43399fea443c62940ed81da1b020c3c00b147103b6015818701d90a5e0058cd0830f061c07080f908460a5c7c94187830e0c9621482c0830f15a42619007075a01540ec85531f2e19042e684ff0d1a005490d909507c23ff202ac101030e0152076c429005603b4160c00b180503b634681d90ad2130c2a9853721c61334192838e81d7002c66940778cf22d4a037c76d002500ae07586bf058200ac075806f00ee0ce435c836701da338c9168bac81db0d5c1ce83a70b2603b463643678d720e1459b83671fcd0e5604d9140870b0d5c34a83950a0610aa160c07700de03ac01582c086730d6c03b42c18d720d5c1ad86bf09320b0459e808715e10b0619c82c109310ce6638859318890b0604383a6854f1df40868f73178501de07586b901d600ac1538a050d7e03ac0378339073a01dc1a884af01da3f9c521407781d601bc19c8077070a14046a9836480ef01bc1ac807705810ce64ee900f139e0d444e680870d7e2762153c06f01d600ac19c858301d61afc282806f054e0d4425183671ff10a9e03783a300ee0a9c1ac839487472cdc8078afe867314140b5854717ca2cf435f8b39010e0ce41a88af0870b281c2c98a1080ef3db43c487510f0240443bf8df30bbe2e142b58547054e0d9458089cf108a212456191ed02d618ec1e081e1086a0ad403b4367873a11d21b2d22d2462284a196c39d15c10b0619682a715fe0b0450842a7a01e0a9a196c39b073a2bfa037c0eb0d7201ba17fc51717850abe1cd8bbc853f0e6c1cb8c4e80df03ac35f806e83f71df47ed8bd120ae2f02037c06f06ae00ac0fd829f055e11ec7b6877d1fb6021c1848b9e855f0f1c8078bbc82db12341f7909f08ce435420e816c853f303c1de8c14852b133c38c41fb86b601ba0d7c8a502eb007401440e393362f02037c0eb0d7e03ac35c806e80e703148d7406f80560e1414a855f0a8e12fc0ba85011eda1df43bf873d170a37cc0378a030f3219e431e865f13e6073c1cb836506ce442c363832d204e1fbc157842d05fd01be01580eb070a0a540ba806f053e03d42a38f6d0efe177c31d85b5079e0f145c2868702d61e048088df30efa3f6c0da87890a0219e431e879103c217f421a81c70a2a0734062803900e606940fd8fe309d61aa415a81af01c6047491e87a283f70e440fd8bc9235e0842039c0c50bfa22dc62591af08a615dc24e84a9019201cc6268c490f461184315860882eb00ac1c2829502ea290c5148c8682eb27fc33c855f0a8e12fc0b585050ade197c2ae8bcd039e05d4343429589d228142828c0f231a1dfc5c2868717a501be19b8295201e01ba14ac295144629141c98fe6870b03ac0158469070a0e8c2508a0302d6151c6068f6d01ea1df43bf8fdb170a177c31d83c50b6a2f048198fd1042204045d690f90cc6412c82181e109e206440c681cd0072227c5ff85790d49128625089ff010e27ba250c3a30cf2151c0b585050ade2d4c33284a1231a1df43bf8789036a2e142ef8df303c6078431d863d0a2a03141e283cf086a17f427a82111fa215f227ad1af17490e8e60a83a31416021c52243a38746151c2828cf11882307c8c690331fa21dfc1088b850bbe37cc09481372086078431d8699079e17f421a8453186511a6075802b070a0d445e08351178615ec27a89f10cca0d442a3816b0a0a11a48c6877d0efe1e240da8b850bbe37cc3c881e10c7618f428a83c5079e10d42bec5fd018a21dc4b68bb700e6032422987a3093a12a43048bb9176a18ac230457b86a227c41a88bc10a0a05ac1a8854708d246343bf8b850bbe37cc0f0863b0c7a031421a83cf0bfa46bc5db446986a22ef21c2c02b070a11a450183090f9e3fec7b689fe88d3064c8079103181903ae07586bb08d114ce20990328a5f040491444698056151c6098c0b0a023db43be877f036a2e142ef852f175605bc29987b520a63fd467181e303c22efc3348663179e2b8c28a81cd039600e47e8903306ae03bc605889911362804108810121f22ff4277819108d215e6366862b21fd14be7b6877f170a03ac297835b140114be3438381179d13461ab8bbc870b28140b581930f82303a19cc385067112666208b390b2631ba215caed0a662bfa14ac1930a5e0a54881839b19110ce652289df067228521c2c38518de43c458143859f062ce48798b0281d703ac60842e1a00a310a075c02b01d612646098bcf072e03b4170835b17550b865e78c1312f2151c1cb81cf05c2157c25f8a010a0a1a1c87d84d1070a226c44c86f50dfa197c7ed87c7212618f4196842a85ff19cc17f40c785c6031a2bbd00f130d126624c8c1088f711ec5e044998aee12640158c130af215ec90a8ae28af741741c880ed175515e61ad8577805615dc6088c13140219e45a98351175515be2a3856e8aef30440158bbf201e304a2b7c3850ede15ba063c07b207d01ce36986fd03c607840e681cb018e1b340c88073035d) (q (ReplayFast.packedGroup 6 0x19e48078c4f039e0eec09c8fbb0e921d2c0b384e70eea2e146f9900308e618f42168c6081f700ac02780fb03b206ac02a8569025a063405f819187223fe20c6c12d1f9e1df40da81ab00aa130c2b4818d034a3f441d4903309fe04bc07780fd01f2040409a813707da06445ff908b02fa2fd20c8d1cd098613fc5cb8fcf0efe37cc351863d0bfa0d54365834b061600a436086571f960f7420b418d825a05545e081551f9e1e04808877f1be62e143be8fdb0cf218f48f485af044243e40b487af0cc2062c2788191031a13ac0f081ad039a1a941c8802d0bc6429443d8877210a04043168bb8844305545cf412d86a20d64096420782aa2d02096c1551f9e1e243a883c116820b741bf8b8681f700ac027812d03b206ac02a856901f60ea410380bf89861a242aa914506fa0bd41c180be840f081c7e89033026e04d408081a5025e15a4261822106aa1b2c5f88bfb169237ac3ce8be704460204242823684431a8c3604207835605f62a981a50752130c2b483550d960e9a07dc17d00a9004e07d801282fb05f460d8169055e06be8e4813882fb19d41cd900f23ae059c0b48449187d04b6015804f06a22ef402a86750736403c8eb81670892303202ac055025a2eec0be83bd0ea60d5c50e41478f121d440a3417d98063f3c3c4875100aa051e1dd8397179504f60b481399f760eec27884e3208104b602a8139025a0cdc35183b30a820e6c33a813d0332080c0eb912f0a8205148eb88df11c2059c0b9413d828a287209cc39b243e04b602a80bda01a31fa02ac0bd00aa051c5dd4055817a04b41928bef00aa2eec81980ef020204e202ac055017b02f41cd832517de300c4fe852f0a962fe411083ba817b04b41cd8ff9017904b61c0832517de04b4178813d05ee051e1b189fc827b2eec81980ef0202110c09ccfcf0efa06d45d38bf921f213bc84541338736403c7fc8cd0825b0d4417b40bd986a05a44cd4055888631a2027c055009e1aec35b8147017a0e2402a804f0d6e051c05e82070a9e12cc2528015203a1b9c2c8817d027a3e6205ec20709660d8485d8297178606bc50285690d7e1aec2a781d90726081c31384b30986129400a819920ba081436781d7012610e405e812d026604e414e82d91b2621d40144393898646fc2f741af8356153c373914302ce06bc8974297a1760d84103854f0966129400a835b203a1b9c2c8816702fa3e645e18a05035f0e44248850b178d051e027802b0d6e3022027c0550056013c0d78695126e303c60484c30aaa11248b68051028e080c0bb8297070b066410181d70ad20764344852f0d9e14dc2008426828f11240b38147070a281217fc44902ce0d441e386b91491051e22481670aaa130c2b48381228645140ad82ff028e10ac50a4221890e088217fc3a904f30d2c1aa90d2835f013c02a802b07c206bc1c4804f005601541f081af04f20d44289835b06520e4c17f921e8727156c5118a4b142a073c33e8393204a37543a5875109be2e146f985192302442a20dc3c71fea288a194ccc118fa28cc109835118c906be28981d9083630246078329245614bc367839117ee0664101809303ae0eec3a78ffb0ae215cc2838487196606bc0bb90588653303c26185130ad20ca40d28fd1206613fc0778101026a04bc1f683550d9611842338a37090e422c234c7830ae5119e7e7877d036a422c6004461986628cc5ba81690a1237ac82d8081195d10ae7e785090f0240445d78d1717851076029841688370d6c6078bf7140a0fbe60a8fcf0efe0f8c1bf8b9087c3013c36043df986631f41128a3284f3303c027c6b10d6a013c1c4835106b628046058bbf08f2487a027c12324260f7c02782791401013e34681d9075a486c8039213098615a40d28fd12066163411c84ff01f2040409a81290c82341c7e5841b0bd60b64185838d009e0f7426e427998163f3c3c09011177e09e45d543dfa426302c5008fcf0f121d441ac83c116960dfc2dc43bd86ae28e2091c02b180903b60158c0280ab048c01580ed0d7210a435a80eb00aa0e2402a84b1200605f42ea816709ae201c1a883b3181e22941e383bd02021ee21e3c541078d03fe07f836787c20f7c0b4836687c3288c50a814114150f7e81e8c53044a307a07fcc8919ba31bc07f8c40878f3f3c81e877f1012314a1dec541144628dc5168ff51f1e459a02ac1d900aa066410186cf0126075c0d78177200501562a984c3096215a40c38329034a3f441d4903300aa04bc8ce83df074f45141a54329981e0b061608a0502d22eba160c1471785061e40381d906a2400c0b3880109ae0f3c6078541114a09341ac8147142a317c6338b5d01021c620a3d03d140903b6214802b01da066410181470d2a1ac407589370892024c0bb8187052f0d5c1d988a51f31061e0cc820303ae076436789350051051e36084292426051c2ea8388828f0d5c909800b052e31fc5dd835b0cfa051c61a40ed885200ac07682c1074e061c22484d70d62059c522832914450e9e192844902ce1ac460783858a823f3c3bf8b851fea2f4a160c55708521ac40ec868901d6130c26b8ce907020e0c8a290e306fa0e441dd874f1ff6303c15ec5411f9e15c42838a2c81db03b4360842905820af44ff900302ce135c4f983298a823fd45c2877f0ae2141c4fb42bd88520b042a983291816) (ReplayFast.packedGroup 6 0x2f4c0a08bae8197032c8fa833b0efe14543b1856c81ff013c02480550112042407f813b016205641a88388830f14247e7922f02d21e2413a905b0ea248920acca150672319209dc991128e26341128351130903fe027804900aa0224084813b066e150407f80b10652400c26b8167057a3e3c20d413b936226443ae89468213012402a8089181d03b67f78cc08113013c04481090d6a08bc076411786ae25b2084c0ed0d6a0d6c5e78141175503b607681590d6a2f3c1098a0081db130c2b481a509fe0ebc35a82110a6a07fc8978721047211dc08440558092013c015897500aa03ac6698cd91906032c24a86e31e5d0156015804f12ea03b435a805481a73f948fa40558016032c2a091f50efe2e142398c808093013c01580550092034c0cc844901d2061c2aa8689022e130c0ec85690825045e2a0819902ce03c46738391037a0eec3a5874f170a3fec0f085730242045c08f8db3070604ea0c3c6b112f903a63588c0e81a745b422480510ad2130c34481d90aaa0e04079821123ba003c05fd0950826339a05dc06908ee02ea024c02b009e015402480bf01d202c40c380d302f9061e07480d304223f44058898c81d3034c074818701de05f40cc81d90ad20d5c26188d518e2234c632845f0aa603ec63384ff091e068a0c3d033178505f61ab898c81d3034c1088fd118ca05f436040bf81a602fc63740d38d6a02fc5df40898d6a302a024c02b009e0154024808901a602c435a897c81cb12a48ce40898d6a2fdc02a80d3030e066407486b503b215a407280ef03d6120c24b848f0112300412690b7121107ae2a984c3182a0074452824d180213fc0d1c3ed0291039602a855308be06642a086b503b203c4673839107761d3c7fd87a70ae6120c24780e5083e3e1c319890912163322072c76501ca32ca0c3c6b517ee0cdc0bec6b5030e0b02074c5410d6a130c0ec85691362268c3f087e301d2154c1268199134e13fc1f6817d01de052424584d7133905262a085730efa05243bf417d8d6a07643f187e1049a269c0cc80f119ce0e441dd874f1ff615cc8b3848302fa26720a4c1b50292118a0bec71f01cb0f6c0de841681a71ad460740498056013c02a80d30092336c4d780b1819647d4302877f02ce2e143b183048093152c261804f0ad211bc80380ef0c52302c024819909fe11dc5fe848708d21192024c42908de401c890821112f2032c24a8e1322a202c4072804909b9034e02a80d30d81052626185150832052429b40fba05e478c7ce40e99356268c4a38fef2079034e261856908de401c077862901d2034c0cc84ff07da11dc7e584d7197a330c65d8d45091e4402069c46f04222fcc1d68f7103460764346921b200e201c06940e9a00e11bc261856901d2066427f8fcb09ae2682074c3ad03b21a3490d900708de08447b881a301d203ec3eb80d3127d03ee81e8fef12e503a61d68f7103460764346921b200e267c3ef80d388be154c0f584372439015602a86b1181102fe7e880a186ae084202ac0e912ea0c945f78055199e28ec8fa87890ea2468c1ae8b7880ab03a40d58211064a335c2b483ad0d1a034c803404f8056013c02a86bf0d7602fc07d817d01422efc14b8357148d028635d86bf0142291c645835b05c1028619b80a082fb00ac02a86bf180903ee05f86bb0d7e301407d8bbf06a20a5c2ba817c852f2f3c1cb91fb168d03ee1cd91f9035d02fe85d86bb0d7e02fc5df8675073603ea0bec1af02d2310a07dc2970dcd02fe178807918d50156027802b00aa03ec05f817d089245b40b383c900a2088c14e8541051a0b740cc820302ee075c1ab88b9078600a41c886cf077641340c642dd8892059c14e828d017e27ca14ec22322da0f2405f86a313fe080c1ab88cd05390abe101829d87660f0a14bc16723ad0a361cb85410d021a9c7fa42238892059c4cd417d80aa02fc1c48055017e0d6c0be89ff140606464f980358cf215041cb83e50d4e1b1401a87cc82fb04e42a0900f028a288209cd00f148502fe09c80bf070211248b680510ad2130c0ec86890aaa14dc079819906ba080c367817712d2075c1c28029087e110410f828d070640ea05fc139070211240b381d90ad202fc1d4899b13e104e609c854102fa080c1b18733072206440a186791781064680786750a820eec8eb874f02ce3fec82c85710a0e2fa20bec223027215043518191052e27c42b484c3034a13fc1f68fd1206604d4097810101de1b2c4f089fb0d8205f46f589f913ee4794845429786aa27c2111c35b06a227c41ad8191a01e280a09cc13906c627fa09cc13904061ccc1c883bb0e923f6c7c48309181904e6521900f142103ee015804f01f606ac02a85690272088c2aa8297034a0d448a2819104f3130c13c42979f9e1dfc5c285410892059c7fa81551761088e09c8055098615a41118297034a0d543658ff91f9e1e243a8877f0e7214242a08391072e0d2c5d08b4305fa05a41e0832304da416a14bc155052e08945d84297982e0f4460e422386a204e40aa8ff71761063629181c71bb504e602a8139027b11240b3855d035d04e602a818d0272321c61f8681072e04f209cc55d0cf215342af83bb02723eec3a4874b02ce05a42738b851be6400c6108c31221618f40e7842d0ee906361a88055025b04b4643900d18d904b614f855f0a9a))) (q (ReplayFast.packedGroup 6 0xb6c7e7877f0a822e143be81b50a122b5c0b490f90f5e416c0f084ef0a2a01c40628157029a129c25a8b1f01022b22104c6b50411081e35a8355040d082657689d9167205a419681ae840f081c09fc13f041225ac1b24209841225ac50a4209831e1edc87c8c1e824f3104522812719b904fe85c80eb0956049c09f420782b206c40fd900f15b106c64ef8af1224a2c0a07dc35101f506462618f9b1f9103ee1ad80fa819f180c067902d2232145421d40fb80aa012407986b5032206c410380fb12d6284a103c20509ae48b44b58a1518ca411c1f78b0c840b07fc07d8a4b14262b4451541ffa45a0a9c15e41b18d6a06c459e81fb960205544ee41b18d6a06c435a81eb95b20e6c57341bd93a6141c28641b1a43e273c80789de8347059c8018b2a8323012407986b502b205f60758179a42a25ac637415987462ce2079c04901e60d5c0f88ae2829325ac5e04147964a403c57b414182f2082209fcc1b20d2310209ec96b177903ce07986c08277280c918818f21f23112091c18f208e43e48b840f381e601246058123027328040c790f91755048e6058ae5024604b65858aef044a276a091c54104162bbc4ed816921f214247e7903d20b613bc3be877f0f122efc03881b5170a1d4489b87af03c20f0428a80c505b605348318b2c822f290481b8c848213154c80180ffa28645140ad827881f748c4823839918e103ce0248ae306a207c2075c96b18d903a64ff906f0392038e0c7887280ab0124015812300aa2b7c35a81b0818f1ad4155407984161ad403c80bf245a48c451e40bf947e44ac61d407980f2060c2a08aeb13ae14247e781690f12416c3a8835507822b2c1398e6c80f302fc03c896b141d02fe57e8aeb224a275a02accd1165e485402a40798f6e063c87c8c1880ab1ad4669404f92d631a2024c0490d760124027802b00f2100c015804f009201e405f80550d6e031c0718a030aea0d440758bac81c71adc60a40c78d7e337c373816701c5015602480bf0056013c35f8079052e015205fc049017b1afc09140798ad2076405e807903324174102854f1f420db4052407980f21afc60840798d7e01e2044d09b1ee901e604480bd017e153c2b48079034a0ea4074407980f2022205fc35100f102f604480bd180e417c8078bba817b1afc66a8975011228ec8078bbf06a230dc0b48355018e2de2044c6bf00ab1adc6094049809e00ac0248055011202f407980bf06ae11240b38223051a2ec2079c0bd0ad2084405f84c30aaa11248b6805101e6450c0ae815b03f213fc34d80a481e711240b3835101e60a3481e86b9143d02fe05e89750016051c8fa40bd817a134405e8977017e03ec35c813d148103ee63f8c35177628e41cb816906aa2ddc8ac807b1f0102fe05f84db180502fe05e8c0308920d440b3829f035e284205ec2230179022602a8049009e00ac05f8089071103a68a282788113022407480fb021206ac1a885d501fe318c0fd91f48213022407480fb06a22f040c883d1176103ee1ad80fa81d303a41a8896c81d30d6c07440ff816200d462540fb8736055407d83f5144103ee0aa839b0cf202c4898813f1436141c26b8a1881d305548078944817f00ac027804900aa022405f84d101d215745d489ff01d705a40d740e986b602fc1a880e8817f03ac1ad80be81d7403c1548c8681d304b450840bf866e04b409c408992ea300c005833b039e2f2a02ac049009e00ac02a8689017e066404480e90986155407580f38d722efa075c1d90ad214ca074c08901d202fa044c223011102fe34481d90ad2084405f80eb04223f445dd40eb84221a240ec8569011202fe26180f30aaa11248b6838123ba003c02880be81130e6c4ba8c0301a6002a02ac049009e00ac02a808901d603fc07d8357178103ee07f80fb06ae21e207dc109016203fc07d8357176d03ee00e819906ae154c22f84c303b215a407d84ff07da045c26b8bb4822f154c2b48497042a1dfc3c48b850ea22ee4801814902ce489c0f04109822e03fe0ec900f01fe0e6c2a084c313363e941dd81670cee034c3a78ffb0f4e15cc2478bf50aa640bc38f8cb081ff403c4bd40eb809e08447e880eb178203ac02782111fa20124044867912da27c47e780ff0efa08847ed90f90316435c27540ff9fa214247e78781202203041c88f7103160d64876820681d7013c024808901d6055450140eba01e0122044c0eb01121342075c08904223f445de4089a01e303202ac97500aa300c04480e986ae2eea044c00b23ea1df47ed8309180d01564ba86a304223f4402a800b23ea1e243a88bbb07360eea02ac45519a10126027802b0092015404486b101d603a407f854122da0f3c22481670212032c09d8ff5170a1dfc3d386b9198a135c65c413b86ae314a084c17d01ff136c2a0916d079e11240b380ff019604247fa8141170a30cc3bf84d70f4e30b2084c6b9191903fe4c88141130903ae07480eb04221ac4224916d00a20f3c1e48555098615a407f81a506a213fc8a191dd02ba032c0fc83df014a426c22f83f681ff1ac417f836681d71504358844902ce26448f08946811325d435880eb19a6320c0e7833a80ab012402780550112042407f813b12fa05640e7833b06ae31942a0900309ae059c62f82291fe90566024805501122f4a09dc04900aa022408480ff06b6) (q (ReplayFast.packedGroup 6 0x40cc26c407b835601ec0ac429f805625ba14ec127136d0a5e58c802b14b50a3664f905718ad0a060158a7284f32c540158a5484eb263c015894e84d7256c01589488497264c0158952847f037c229423d9d423b6c1908e92845f370476582711d2108a64ad8975127a25fc6a689988447283483489d084431afc031421386a219e40158fa514e108260158a80840f0c3c1be42058056293a100c54509a507fe0158a8483f700ac54141f1873a293a0f6c02b14bd07ae138802e83cb035c4d441bd97ae47645ee419d802e43f202cc19d00b214920b2c96f00562532031c1391501017e02f80628117059404541b396da00ac53341b197ba06be0158a7e8347107c2f8419b8b8e16b42eb913322e503ce2d68271159e03ca0cacbed12e6123c5f8418f9f7e0a047de418da2f629d2053c5692469021684a8200805b00b404240a38146066c05341879f720a42071c40501c505f62bf8d1282f307048b1417783860842083c26f0b5a171c08387950f2e1c5c386824b00023d9a0b9c49506f1035e0d989a08123461438e8090807300e409084310eb2035a0acc94b136a01f4531414d94f229ec2428a76829324f4512807f13c905062a491ec80ab050402a414780562f6209fc13f12c602044c9413f80fa01ec5b1413d80562f6a09dc50519e104e60158bde826700ac5d1412d825a00ac5ee412d80561afc5ef4127805627d208cc01502020d4c270411781264702084d05902ee0e32048c5cb0c5d00ce06d8090805f0ab401740278066009a07dc68d099903ce01882c281db151c31d40eb8b5a1782074c6350c6218e400a85a281cb097c6f540e384d608fa069c54d07a502fe6fc921902321cc202ac4a900aa488205ed087009102462588fb680f315948f1405588461c7c1ed84a902ee0242024c1990406075c0b94035a0060cba015c02b0d7e03941ab80350056012407280550a9e158c37386b702ce0d448a1914502b609e41c880e9039221cc0c78a0480ab0d5c35b83510a9e158c3739143228a059c0ad8279017e2b9a01ac0bd005700d435c802a809f3b8c74a831d1da500ae01a8049005601e4027805506ae2b8c22485410d62059c89490cd170a1dfc2b884e521ce07b205fc391035e272a02ac35715c207243588a4119b60e74071404f809e300c56f86b106ae015405f4079809200d4015807901a603ac5df85410a861122075c0eb04462b62075c6b115cd034e358844902ce04f406940e983921bda069caff13362ce203cc1f11661015691889fc809f0d4402786b1180a0154224816709b601e49188a0080f301e481e8a4880f344a450a40558892059c26d8bbf207a276a027c35118062b8426d80e8806b012402a8035009e0d4407686b501a601e40758357027503ae35a8357245a2ebc0798a0480f301240158055006a013c1a880d301da01e41ab854106aa02c407580f313aa272417183c10e9e3fec3d382b081e715040c340eb9582273417187851f9d034e1a880ed0d6a255c06980f306ae03aa079d22d22560d5c4a3407981da0d441ab807881db2b8435a8c0d242a303a075c9b124622512027c03500920154015804f01d61b040768357027103b6598895706ae04b42b383ab15de276c2068109164d03ae3608c0d009200d40278ae101d60d5c0e48117226e18a45208c3d22be48bc3d787690de903ae02a8976818f049c4ba404f86a200d602a80490056013c07d80c7006a1ad409f8133029248b45e140d3930a48b44c140c7806a03ac35a8178806b03b457080c70a8206ac35a80f301a6212c5808847160600d40588af315f205343be877f036a2e1480184d7100206340b38147079e09340f181e1092e2bec28a909f02261c620a6c7a71a8a2bdc0a68afa81a7150435a8159167a0e6c4cd83bb01a6059c3a78b290e3e3fec3d38b2282b31ad48078ae6829b0f6c1f540f381e6256207dc04900aa2b8c07d8c0a827f25ac4c6922d131503ee07d8133177d03ee4b5896c81e72584807895e81db03b407986b5027d03ce07680f3029a1ad458080fb1605053635a81b102aa403c4ee40ed83e203b2099c54103923dcc3808b8503ca04343be8409032903b65708bbf13b640f40b48aee809f012402a802b01ca0d6c07686a30266013c0a6854106ca48b491891ef128a081424a84d714610536351817c826703b4351815903f603ee07d86a302b21504099900f1f9e212c42389590efe03040588b8510622be40c684d71002093457b83cf07d22bea099c6a302b206f449c84d70162275207dc9d702662bf2076c0fb009e03b42a086b5029a31c44d8878f088a059c8018cc6829b07240ff84d712d6263419d8c6481db1ad466e8a4518de42e44d5854d088a03b42b0404f839225d402781278676002a07dcadf01e61ad44b08b0313be02c40d1903c81e71ad40ac40e583e2012457140558092015407980fb01ca049c0a681eb245a05220f5d2151819053609380f30d6a0b3a093c04900aa03cc07d812701cb0d5c0724127809203cc35a81590092049a0a1c4b10479049e57381eb15ca150433c814281cb1ad4072814c82470e7433883ba81cb03942a081c9238a048c87340e5824e039490a8a4281cb0e7488d87032022485461f81691fe244540d685130a1601c40728cb6824f41ec093414d8416081c1048ae513963f3c3c487510782) (ReplayFast.packedGroup 6 0x19e40a3848f0ae62e8c441888717661df43bf8675036a3f6c5c28df3218a1a9434c8697072218b431585fd0b5e1984078858701de1d540248bd500aa2f5c0658605007a0f5a024c91102da145403f402589960092009c02b17c600ac06980ed00de004c02480870126080c4b74093809201bc015813d12de0764367819903ae1ccc0498117005207041b49086810f00ac069827518f20d5c157404980562f84280802b21ea2e8a012c02b17b62e8c0438be0803700ac5e2801381ea03b4012801b002604e40e7833b00921ad401584d718ae401464f40498056135c61340138272004c076802501ea0a7c35a8541009208543be877f1fb62e147fa81670056073c19d9003051901260158c55014a3092012c0ed0026031a00dc02b12de004e03781390026006c1ad81990406024c0eb802b072a042484488ad0d6a401447b401b80de04e4009809b20b212d4450820306c20d5c1ad8025082e01447cc86b50765004e0378203027201241ad8013002a0664049856906ae006c7cc86b506c20eca052d005192d006e00d859907f63e7a024c0f501da043403782030272004c00a802b057a0d8405b8049014a316c80286b5194902960158707014a425c62a8c95200a1ac464b40a58056315c64e90050d62327a024c2030056059c0b780a511da012205bc06f03a602da086c0ed026503d61ab806e818f073c01580f5018e05bc5d140f58a82078c6f680c681db0d6c03740e58ad2469c1ea8fc4814b06642b481d5210e07e418981010b2a0292037c02b00de049c7e780e50a1203d2072c56b01ca08447e880ec820f179c7d5829281130224350407d80fa28ba072c0e5005601bc09385091f9e03d63c0901101e903960d28063009a15a409380ed20663f440778101025e04d409986b91f9e1dfc5c2877d036a00ac5f08bd902761ebc5ed851506aa24445a282ad01ca2f52076c127005603b4037c04d0265004e253806f09fa067c009406f8202075c03740f59a2e2eca076c2251789034e08c87dc819f09940cd40c9854a041a062c04d071d02de0268386816b01341c4400584ca0012052c4c9032d020e27c80a480ff15348d6407d890e28d2026c0630d72013203ac39d0219013602681fb17c2013617882ab00ea01340ff4075855601345f1405b94ba00ac58d404d80b60dfc0268073971200ac536404d80e6013429f8122809b0134039853f00ea0d445458fdf016e2a6c30185d5152d01d68348351176501ce03a82050191016e03a807f0a7e01f4015812314a1013603a807f00e600ac06282950442082c1bf805b0cf214fc18c8205073a33e47ca82fb05e6071c0e891ed220a0acc15a808306d60ddc1b78d3f1c1e3a547698335016a19641838e690e6e17dc02687b31db90136225804c818b01fc140807394ea01f41bf8b8900e601d406240c980ea2b72062c53f018a3f3c3bf8b8507c603240e480d3132903264ad8b11019207840b3816b05b903161a8822280e701d40398a53137a42341a88a8a80e701d4110807d04160b0c4fa837f17123f3c3bf83e3170a177c29f8df323da17f4039800b05ee0dec1bb8375043e438c5eb84b1039209342a984d7161e0ed45894073a3be01cc5884075855601d40ff82e100eb084c03a86790a7e01f41bf8b89018a05ec1e780ed019e29d2076c5d517ad031653a807d06fe2e244fa8fcf0efe0f8c03a8bd70662400a03ac35b00e901f603f8bc480eb051403f82c30442084403e835100ea26f454d895115163db43c0901104b60d64530407586fe2e2403a89750552002a03ac37f17120d4433c853f097e14047b682b10efa1dfc3c4865f170a1c9c6f986e523da1804041828b06d60dbc7b890e503160d6407782a11f5e440c33c82b10a7e156c49e87fb0ffe279450680c9235a0b7c33a82d503c20ae40e581cd024a13cc2e48075060101f611082110a7e285c46d88d718f22a4c1c5898f01ea05ac7e782a30cbe18143be877f0f0231d40da8b850bbe37cc808861b08b2078407691ed038e03141e78453093a12a463b8c7300fa453c0b6414586b629d4161807f028a0dfc5c482b7144e002c1538fce856f0dfc5c48f6d0efe0f8c5eb853f1eda1dfc6f991ed0bfa177c5c289f500e705ac07681e1079e01ca0a2c53f142e31e41c5816b1f9e1dfc5c285df1be6078407691ed086a0f3c2568c7480ff0d6c29f82ab00fe051415b802b138e29746c39138856f0aac5f1814580fe14fc87082050a7e01fc8708adc80ff01fc0a282ab03fd05161558be300ff14fc0a2807f13ea14248c6877d1fb6415c1a88a8b1312073c17182cf0676031c0b3900318ad01fe29f81450cfa14fc2ad82c305560c644fa85091ba246343be877f1fb637cc82b91ed0b5e0d4454588bb117e0b8c8dd82cf18b6059c8019001051a147c2ff842d00fe139c26086a50cda18a43d682b70b0e18b462c42f38f7a0bcc3e242f78a7e3f3c041882e85c7140417142f5962e00ac52b42f1844206c2086c7490ce204347ed85110a1e2c22171c16b059d0b861558be28393072489c877f170a1164866816705bb400c00542cfa40e4632161c2ab04421b02160c6b504110af62808c90856314fc24f42ad89861b2a155c6b500c50a56536837f14e501f603e829508b50aa61f1832a854f0f8c3bf407f8cfa073c3ba407b80f6056403f89be8357)))) (q (q (ReplayFast.packedGroup 6 0x130c1108569034a1a7409380b5200e3f4481985eb0472455c10841ff8f3a02da0fbc2210362075453a81e780e6293a0eac02b13ea44a456e41cd86ae012209ec0d10531012610281ed027a07040df835d009202da0e5ca4d00e6298209ec69d009a060c261835f001a059c0e9820503da042411080b50396049c2b3818501f6445c89f828900e2010c09e81b1039a14e410e829c839b130c1c9843f1ff9072e0c18f55228a154c30f41af80e6258a0bec17d22e5068e0d1825c831f15942364181888e10f206acdff03de03540c085ad1ece1c2c7dc818f064239247a9878d1e8d063e73d8e031cfe02b414d40d59c4a3c047848e791e3e3c8c78c80ad0f1a16a47dc80d483033d8c1908e8882c701341b8816306210556110815482f30c847354171808605e40e0896482d70d141af4155837e082a0a1c1431e2e0c7c789414386420c6c7ad412d9d0639d418e8e868067088402580331cd60c8477540ed81da3c8c78a831f1cf103b60768f5d06363a2a095ce991daa0c74775411583b202d207acec91c26045472d40ed863a0c8474240cb8056123c06581a7155d032e24780ca81d3257424b8b2081c301cc54e40df84422b340398b6a81b708846058ca1193503060f681e302a1009e74f8e971c9e36ec0138e98816334ac68a831b1a75029e6958d150642353a046ca5900e62a7a03ac221041501ce11081af058201d40ff4053896a46a2025c04d01e900ce1058e98802f0bc40098a808023018c10d85690962004401981c7034e08bc070804b02a2014c00b808d013a05ac0c78fbd00e605c47cf405381be00ce35c80c4802f12c410d8017003e036c019812d02a2154c0294083950a055453840238046020c052cab91576403c5464083814a01dc8c6853f0efe1e046f9901123da2a4485089c680472a745518aa115322a5405286790916008a03bcabd151e05544e2404b809601140a84053813a3ef2008c053034e01dc00840538022014c03bc5570189014e00885530aae1544291852101f203f410d81c7045e014c2df8fbd02ea029c0e69155043e080c0fb80e906aa024c0768a83012601dc55989c1156a08b40604077812601dc4e389b90106270a03bc09300ee2aec05891c3225901de33c80771f4a2a1a076cba315462a844de8077153503a610d820701d1029e07c80fd043608bc0298175030225a2008c0a70022037e117804d12d1004605380df0022079c0ea84c9020212c410d85690426072c22980ed0b1204a409586570286103a0f3c5bd0396069a06fc4b1014e086c07e80df01f205d4029822f08a601340f34207816a074410341438d5a190a053c23505de040407c84b10cae1ad402682330c8616242e681430a56029c112822308a5029e10d81f9014d050e2588143044a113a119c0f901fa17d42f98232812329d45388a85136e06c453e809114ed08d60d38617018908ce2b483d9043605d406f805308a106061998327210d02660a9809902a101ce0c080728287050c039417382e601ca118c27d00e505be0b78072845f12b40394225854641da111c2a321bd087e8cb8072842b414403941e78546079a109c2a31f650816169807283f308cc03941ed859a01ca0f2c2c900e5078e16b807283c30b4403941db859601ca0e9c2c500e5074615f8072839f0aec03941cd846201ca0e5c2a3048107263078072838f0bb403941b585d601ca0d3c61b00e5067e16c8072833708d403941978c2a01ca062c2a30189064e174807281b3036403940dd81ba01ca0c3c1a520f10386070807282f71c5c0c340bd801a458a00ec01d017901be00e806e814f00740534085803a021208bc01d022d015600e805482e7007427640df803a037a0b7c01d0e8d05b600e913a82d7007484a4147803a33220a2c01d034d04f600e81da8277007486e4139803a3e72099c01d0b4504b600e823e811700740e0808a809f0ec4027412784421a74360404f873e013a092c6af08d6196a091cab70056329a014c01d09f613dc03281db1f4600a2012c2210056048c5b58b69004a2d8a091c2210056002c5b54059824246aa005c02b0016338c56340318062098c02c40d781ae0794244848f1979035e66580d7092a32ea08cc61900e504361aa82f882132214015881681eb04cc53740918a0a14ec2b887890ea21df47ed873b097e064c33a839b1fb20cf483983bf0d561dcc33f809081df3c1c788831f1ce503b621085ed089d034e56d8bd3073a2f1203ac0751ed502e629e821c810719e43e54069810602e40348104819700ac55440c79fa20c5a05bc1ed168900162d68004814b142428389be803719e400d4087814a021a058ca890026310204bc09712f902a64dd8013142102960b98cb5092632f204dc495092e2c7204bc957074a25b2049c0130259023e0568248809308bc0248dbb04e63a6a043c27712ed01fe0688d1e8033095c12a859500320c52037c097011e069c014830b06950126117826f04da371a01ecee91d5609a4764401b8a120ac2009c01b005604e435a88f7002500960b7909680271ae4009401b804a1ae400d40258d4600ac442801280371a8c01588f30026005635c8062802700ac5f1801301da02a400d8015004a04f40ec802b003a09340588bd6802b006c00980ed015201bc015802506ae2f84015854117b60054088806f0ad6) (q (ReplayFast.packedGroup 6 0x74c10281e303da193c322803701723e4412f8289007e02740309015016a028c2e185d70b5216ac78e40378002008c0e9820503c607b4026803704be0a241ae803f00c217741fe82c680c31dec39780a71e42018471540a7814e3bdc77980591c35029e3bd872f0f2a3ee438b82911c3a0184780403f9e223bf477a8f0f0b52171c0bd8fd2806f008c10281ed009a0d7c009c1c103fd000600080ab040a004c0f68037051200fa024c049021602fa000c0a7016200041ab8254800302c401180a7037e06dc01b80010026002c0f181ed0212019c03680bf018e094c3a2865d02dd031e00581ed04ae039435a85c30772025c02480f304de3782058c35d014f00dc00980230016078c026804b0162030412f85ad06aa09742e180f30bae1e5c3869173014d0306084806d00d641d4128816f0cba149c7cf40b1804601340068037002607b402582590b8603cc01f8de7063a377a01fc26f016d00de00080230086070401f80230382010c000801303a6078c02580ab04de030418e80b1006e171c0678e451c6e17a4064823b07fa42b46fd40379e6a3c9c01b8e2e8183004c05580230016065c0d381d303c619140608f291c663cf401bc0ad006e03aa060c26f0b5a030411591731c8e38ec80a83fd019103062e38ace8157004c2d681d303c607b402580b101820c747a18e411eb202ac79840c18b5a3cac7a68e3d1e7e02ae132817b0e1645ca000c013004608140f6804b01560004138826501820a0c063809b1e620c7479540c79b120c746c140c184be1e7456a8ced21a502e60e081bf02ad02c6322800a800302dc05580130b5a008c0058197034e04640f181ed021202d405185c301e6175c3cb80010e1a45cc6d440ab8016004c1378119016a04442d681090146170c055400184fe027480a8000814f36bc18e8daa813709fc86940378d864622000c5ad0f2a1e5c38b870d045645cc7b38e31000245fa009c013006e097c025809b063a363c6c690d28137097c6d18da521a500de005804b006e0c7404d864f1ec5026e0f1804b006e0c7472581ed1eae074c7a4800b024246ac3228f64806f002c0e981e31ec2390c7a285b7006e02b47b3870b1f7246243228f5e802707b402580131e960c747ab40138096004c799831d1e75004e00981d30096098404d8121014e0b9c39687290e1e3ee40be40a79e8a0c747a4409b83c6012c721831d1c95004e00581ed0bfa004c6af8f508027008c005801302aa026a009c00b0026193c79b401382ce002c0d3820503da0884130809b016e06c42038289002626dc03880b914f1026e3278ee881330ffc2d5803880ff002c0d3848f092a032c64c405d8016046405a4049835e2552023c221041a072c01591a516ca396a020c221037a01cc04d4023809607b410280490442008c1ae8041008e0834099404781260632020c1090016008c35a804b040a0d741ab81ed0092007403f83b90146011c08d8133038606e43ce8c5d0279008e02681090016046405a80a30132076435a8569009608140cb81a70392074c11081330422193c04980ed00460df4290852d0a62051c0a6818707e610441af4023809a024c11082110016046405a85fd075201741af8041018201c404e80228147065c0b781390cb90266102804b0442082c099407f8d6a012c1db804701a646848c8404981de012473e831d1d01012618d83cc808f050c096400b809a088400585690092011c34e8127016a408c9098357200e0da42379107011211dc90640498016074c34e80b501f6049a023c00b0ad201240e9820503c607b4026804b0d3a049c05a8185200e0eb41b081d900fe011c2ca84c70c3e196c1868429030210fc0d180d4808f0134110804680ff1a7405a800b024e0eb4803820503da0134110807f008f011c10881ab025e04042d085cf05121e740d9407f8906002c34e80b503b2049c1d6804d030a15a40e9820503c607b408482210b2a131c30f865b061a0c3c21f81030936068c1af828902da08244cb4047809a033489780c7062900961a0801880170094005809906ba012410281ed00960f2c05b804700fe034418d8d80808f012c0e180b0804b049c2b3809906ba434c0058049040a07b402580b70f3a070c099400b81320d74053804d024e06142b3869d016a012410281e303da0da41b8910700321abc2f5800b09fe1734320906d031e11dc2388537004a11740e180c0804b07140a980a3008e137406f803d0049037e110899700e603a417a4025809600940e5400b86ba012c026816103760c543ce861f01be072c214900300150266053804d024e06142b3869d016a0124102804b0442082c099836906e2441c04c84fd02c20c540d4861f0cb601940c0900a826708f40e64099809a029c1af82210416049c0c285670d3a02d4024820503c607b40258369220e1abc27f85eb0b9a1904836818f08ee11c41fc809909020a2485884dd150200ac01082291b6a39aa053c04d024e06142b3869d016a01240e98205009608841ab83550756082c0d081f706e2029c34e80b5024e44dc2f58247009a06142b380490212088427f823902e6190409984710b76062429b41f780960d2c05890d283430884105804b009a0d0c0d0834906fa148c8a181cd00423a84015807322c229320e6c44d1ce101260b381cd03ee012402681cd0306) (ReplayFast.packedGroup 6 0x91200cc2f9000e0884008820f002a012c01981e502661b042b381db000201341438355220e058c05a818506d2019429b8019062a196c09290711ef6021c00fceeb02f23a6200cc567003e058400c902f23d500ce00a80c480331a342b384c902c214dc911847109fd005e02c811f1b8636ec18e8dc88023005c35a8007002a024c0088a75003200fa008c0150442013404980c5000202d40ec80170ad2001c08481a506aa3f441d490330422015409b813501f203f432b918f06960dbc185819f02ea00444b4803300ba016c53c4019812629d403b80830031015609480d901ba021200ec0150169001e00380930039001e1ab8063002a007401586b5000d007653a8073149e08840d88015016a007402a81d90332042410186cf03ae48ac08b83690115015600e8357002a0664062800114ea042411080610d820594035874f1ff647d4889806d155a0154553406d9506403c538406b877629c41cd8a8480c315a400a80b5009a08840c286b5075a11bc3578f9f017611dc030401d86ba005406280b514ea0134084804b044201ac909852f24561b041b48231003a059c53e850103f61bbc33382010bbe2ab43498ab080d706341a78a7c80d33bbc18f8ed680cf09ac039896e80cb0da48684061811203ea02ed1750cad00ce022841c805b00cc016893b049600ac040815880b702cc6848d0d085e342a02cce191c0a0c74706405380be027a024c50901ce467a023c02914e901061778052804716242c58643004500ce088802d005601ea016c13f029100a601581f11509008e2de86568007182408387a100061c3c1d0401b844200ac03982f51366016c00d8a5a802705a44fa400b809628040b4808c8013012c110802b00e6295c4d98fd704f1001e5f18bb315ba41a45f040018046004c0038001001604640e9820503c607b40268221016a45bc327864506ba082c1aa9107005a01040148047001206c4019816509fa11fc03f402983da08140008013009a002c0cb8007023202d48b7822106ba008c10581e303a60d54020827f005a193c0d38053012a00d40198091005600a2023c9e70216109407b819c80130884105800b034e08140f181ed02a606c40198165001241b403f404185120854023825d0b2a174418a816103d20102023c06700da01ac020c0bf012e3502016d10702be05fc0068245008606a428d913f0511008e0498013000e00040058119040a07b42fe8109044202d48b78023005a0104186903302de093c144812f02ed010611080b50ad201348838041080e48ac0cc814b01e1010601f80770a7e00648cf877f1be647b4542403f84420292016c00b0232000405a804d000e45bc110802306e2004c10281ed1fa21ccc7b881fd225e062c03283150b2a09741448071014a01dc00c85090de6467a00cc2210152403c4e34013800e000400581a7023208140f685fd009a01748b78013004600b400c803f0e6600da01fc093044200dc915818d07821d2c6f9803f02ee1e7201fca6514d205045354037809a0d7a016c00100ba004c10281ed1fa240cc016812f016e0d043ce402d84420282011c09314e9004e009802b03cd004e0f68205009a0004012800b016e1e7401181ef0026069c014c04b044206c40de8a7515ba44ac8de40238c9e002a009c00b0c9e0134000802500ba002c0d3820503da0424009835f061a0d0c0b78023098601e4322810b008e174c0f783f30011008e026800b044208340d38205030619142e983f3001200ca009c001009a004c1ab9106802701340058001004a088410681a7040a078c0f68013004606ec836810b008e07bc0b281b1092a0652011cf7b0f3a0122009c04d0016065c02e8001004a0dcc0d38119040a078c0f68023002600b428f8029008e00240f7402d9ffa405480040298c8a11f2009c04d000200940058197034e08140f68d9d07ce004c26e4023821208842ac8023021607a40348d9d0aca00a427f4023844208340b280f5001308840b280410361001e000836900b9000601b800103a60814003802d0ad2159c293852916be0df46908d5c800f002401b80010046002c0e9820503c60424263800705063394680816f023a173c6b280d1235500b600480370002008c0058197034e074c10281e3009a193c322809b21a6097c1ae83550182097489f85c30ba2445c20a8093202a00b478f8e271e060164792402d807e00b47808f2103be08da01fce2d1c56388c7108e1d0b5219642f483c504321dda016c09902423bfc3958f1a801300dc000800b03a608140f181ed1aae356470f8efd1e0e085c32786451e123c2c78785c50bd23c442d486590136434c6e6825f080a047c3bb85d700121e6c36b802c806f00dc00082051d36008c0df800b023202d4011819703a6078c0f6804d021208840c182110416044408a803f09fa056c0fa81f3069a0df40a881390c8e174a01fc1d30ad200dc0008023001608140f181ed009a023c0848f9f014617347858e271e0600fc8d58f24806f002c08c8221006e0d5c030820b016a0694047c3a90695018601b800b009a04241ab8023023208140f6835500c235ac3ce8283008602d400780bd048e051483c816e80c300dc000800b0232074c10281e3016a0d8419b8e8f1d1a38142e3808e807f097c3ce81c106bd00de00581090002008c0cb81a70232))) (q (ReplayFast.packedGroup 5 0x1400481b521a50026002800904f60be2004c0170066001428e851b0326434a002c005000e004403a803303ca076c000803e800b001401981e5039e076c0088007002a088405a820b06c2002400f82871d1e3a6c2d380190caa3a640278e048013004411080070416005405a80170a3600cc0f281cf03b601340e3819302621b040618027017a00dc19b81910011009e0848037075601ba00fc015016a0d840088221000e082c00280170a3a146c01981e5039e076c02582870032195402980b7008601548604019800e043401b4005802e147c01981e5039e076c0088007002a013400c8075016a003c0c1800d06c2154c26a801f000a192c32a81c7015e105c013802d0b6637146d3804f1b7d001600b8019000e004403a804d001e00340c1855309aa007c01981e50002170400a80b506c208840b385390a46073c0ed82db0212012c3608123006e0cdc12383ab226e04ec18182f9021e0bf4088814f00c212dc2b983fd0efe1ce41918005006200bc70340059b7e36f40028dc6805f00c475681eb1d45007e11080110066076c0da8193020a01646d08e5b1c26371408980668033005405a80070066079400880190442083c0e781db009a007c1af825f036a002c72f8dfd005e398a02cc2210906037c7bd80d6803f001c11080110032083c025803303ca0d840e781db021a192c32a81b5003e02dc02a91650ece3a346dd85a701c5006601981e5039e004400380150442071c0c980b5041600dc1b083370016016200bc011000e08841058221002a00cc00b81c70d82001c0c9803703ca073c008801900b90186110848301b6053c03983c100e21d3480881ad00fa276202ec337009601340999001004a02d4004c04b06c2016401080730012016e13c8667052d016672f8e611cda00147314019816a159c02683ab01fe060a00bc03303ca073c0ed8011000e0054025804d0442083c00c8655036a0164099812b02ca060c0068613002d016602680010096009405a80b7228a0d848608183007e01547478e051d36169c0274055844e01440278dfd06423862027c433009d014676083211cc5013e0568106807f3bb470b8e9d019e3aba00cc007009a006401f804f0032001c00880330442083c0f281db0096013417c828700ce060c00b84bb0255013e02a8019002a088436080070022083c01981e503b60004025841f00b2115c028804f009a1a340ae9205205d015600c8221000e0044107803303ca012c02c8055097a021c0954055800e00cc110801903ca00441078055009a060c122815b07e1013e17c8355009d0166026803e80ab012c026822101ae12e4095803f82be) (q (ReplayFast.packedGroup 4 0xc73783211de1000e00a80b506c2004c004825f0096003402885b30bce000a009c005009639941908ed0801b004c2d98015016a0d84004825f0022001c2f380170f0e1c8c3928fb90e1e1b4439486c90c0e0b942a4802b00e6003410e89b2802f002412f803b051e3d9a009c0510095002e01980010012097c0028011000e3a4474d8e5f1d3a169c009801d06c20dbc0058e8f0bce1e1c39187251f72077436887290c120b9c172802b001a125474c86490bf23a7a009c1330095003e025802100e6016c00d400d8442038417a4009802a03140318001000e00dc02680050022012c11086b50012006403a8013002e0cfc1a380b7001e007c7768eef1d9601a42d7826104ce39b474d8dc7001a02f40b881b103c225a41fe803d03aa385401c8ee4801f012c0268ea51a5e3ab47598ea704de13fc139831f1d1a36f473081e112d2011402f80530cd6102c00783eb1701004e02582f1008e00a400981d4803f09a41328d37098a3a44022805f00a619ac4b4824307d612d401140179dbe3aa400b8ec4803308841058d391a8e34c400bc269016d00260268007006e0044025816b0692009400490d309f2149c29480751a82354469e8d21063a0df40e88d2c80130884105804b009a353c69d831f063a345402b8d2a800b00cc00b851b0a3a) (ReplayFast.packedGroup 2 0x221000e00441058015018a018c35a8005001200040f081f903360a140058011000e005411083550006003c01a91090082042c05f806680030004005c007002a00241aa816700220884001c1b103aa29c45418049136d000600a804b016a00041b781328003002c01980010096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23434 : (runProg 6 (evenMask 217) (s23434,get4 s23434 0) p23434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h92 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u96 := (R u128 (R u94 (R u92 Z1664 92) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s23434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4084 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R (R (R Z4975 u23 23) u56 56) u87 87),Z776,Z776⟩,⟨Z1850,(R (R Z5571 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2743,Z6910,Z2743,Z2743⟩⟩,⟨⟨Z161,(R (R Z4380 u23 23) u87 87),Z161,Z161⟩,⟨(R u92 Z1026 92),(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2048,(R Z5739 u56 56),Z2048,Z2048⟩,⟨(R u45 Z3121 45),(R Z7236 u122 122),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z335,Z4600,Z335,Z335⟩,⟨Z1258,Z5256,Z1258,Z1258⟩,⟨(R u43 Z2243 43),Z6042,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3462,Z7417,Z3462,Z3462⟩⟩,⟨⟨(R Z507 u78 78),(R Z4834 u56 56),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1552 94),(R Z5414 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u49 Z2495 49),Z6450,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4146 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5010,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),Z5603,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2782,Z6935,Z2782,Z2782⟩⟩,⟨⟨Z189,(R (R Z4414 u23 23) u87 87),Z189,Z189⟩,⟨(R Z1094 u87 87),(R (R Z5155 u78 78) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2081,(R (R Z5770 u56 56) u96 96),Z2081,Z2081⟩,⟨(R u94 Z3204 94),(R (R Z7305 u16 16) u122 122),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z369,Z4676,Z369,Z369⟩,⟨Z1327,(R Z5281 u56 56),Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6204,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩,⟨⟨(R u107 Z554 107),(R Z4879 u56 56),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,(R (R Z5510 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z6680 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4200 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5047 u56 56),Z932,Z932⟩,⟨Z1976,Z5646,Z1976,Z1976⟩,⟨(R Z2836 u87 87),(R Z6980 u122 122),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4478,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5195,Z1127,Z1127⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5831,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R (R Z7330 u16 16) u122 122),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨Z393,Z4745,Z393,Z393⟩,⟨(R u92 Z1388 92),(R (R Z5328 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2333 45),(R Z6264 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3595,Z7574,Z3595,Z3595⟩⟩,⟨⟨(R u92 Z605 92),(R Z4915 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5530 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6767 u16 16),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R (R Z5078 u78 78) u96 96),Z990,Z990⟩,⟨Z2017,Z5682,Z2017,Z2017⟩,⟨Z2953,(R Z7174 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z289,Z4532,Z289,Z289⟩,⟨Z1215,(R (R Z5230 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u43 Z2212 43),Z5962,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3378,(R Z7374 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z446 65),Z4783,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,Z5372,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6330 u116 116),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3654,(R (R Z7725 u116 116) u122 122),Z3654,Z3654⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4938 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1775,(R (R (R Z5549 u23 23) u87 87) u96 96),Z1775,Z1775⟩,⟨Z2681,Z6821,Z2681,Z2681⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z825 u78 78),(R Z4987 u56 56),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1859,(R (R Z5576 u23 23) u87 87),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R Z6919 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z167,(R (R (R Z4384 u23 23) u87 87) u96 96),Z167,Z167⟩,⟨(R Z1038 u116 116),(R Z5126 u78 78),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2053,Z5746,Z2053,Z2053⟩,⟨(R u109 Z3141 109),(R Z7278 u116 116),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z349 u87 87),Z4618,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1281,Z5263,Z1281,Z1281⟩,⟨(R u43 Z2249 43),Z6074,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3467,Z7428,Z3467,Z3467⟩⟩,⟨⟨(R Z511 u78 78),(R Z4839 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R (R Z5421 u23 23) u87 87) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u113 Z2506 113),(R Z6488 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,Z5023,Z905,Z905⟩,⟨Z1943,Z5617,Z1943,Z1943⟩,⟨Z2787,Z6942,Z2787,Z2787⟩⟩,⟨⟨Z193,Z4422,Z193,Z193⟩,⟨Z1099,(R Z5165 u78 78),Z1099,Z1099⟩,⟨Z2087,Z5790,Z2087,Z2087⟩,⟨(R Z3235 u64 64),(R Z7312 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z381,(R Z4696 u56 56),Z381,Z381⟩,⟨(R u92 Z1336 92),Z5290,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2321 109),(R Z6226 u122 122),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3545,(R Z7499 u122 122),Z3545,Z3545⟩⟩,⟨⟨Z559,(R Z4894 u56 56),Z559,Z559⟩,⟨Z1610,(R (R Z5516 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u49 Z2524 49),Z6719,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z958 u23 23),(R Z5053 u56 56),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1986,Z5654,Z1986,Z1986⟩,⟨(R u128 Z2874 128),(R Z7025 u122 122),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z261,Z4490,Z261,Z261⟩,⟨(R u94 Z1132 94),Z5201,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5842,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3322,(R Z7337 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z398,(R Z4751 u78 78),Z398,Z398⟩,⟨(R u92 Z1394 92),(R (R Z5335 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2337 45),(R Z6278 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3614,(R (R Z7625 u116 116) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u45 Z622 45),Z4921,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5534 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6777 u16 16) u122 122),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4284,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R Z5086 u78 78),Z996,Z996⟩,⟨Z2022,Z5693,Z2022,Z2022⟩,⟨Z2966,(R Z7180 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R Z297 u78 78),(R Z4554 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1239,Z5235,Z1239,Z1239⟩,⟨(R u43 Z2218 43),Z5976,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3417,(R (R Z7383 u16 16) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z471,Z4805,Z471,Z471⟩,⟨(R u94 Z1493 94),(R Z5376 u96 96),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6350,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3684⟩,⟨⟨Z724,(R Z4948 u56 56),Z724,Z724⟩,⟨Z1781,(R (R Z5557 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2694 49),Z6833,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4997,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1885 u108 108),(R (R (R Z5582 u23 23) u56 56) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2770,(R Z6925 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z176,(R (R Z4397 u23 23) u87 87),Z176,Z176⟩,⟨(R Z1065 u23 23),(R Z5137 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R Z5755 u96 96),Z2060,Z2060⟩,⟨(R u109 Z3151 109),(R Z7295 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z353,Z4628,Z353,Z353⟩,⟨Z1301,(R Z5269 u96 96),Z1301,Z1301⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3493,(R Z7432 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u43 Z521 43),Z4858,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1572,(R (R Z5430 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R Z6612 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z5034,Z920,Z920⟩,⟨Z1956,Z5627,Z1956,Z1956⟩,⟨Z2815,Z6952,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z221 65),Z4438,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R Z5177 u78 78),Z1107,Z1107⟩,⟨Z2091,Z5800,Z2091,Z2091⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7317 u16 16),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z385,Z4708,Z385,Z385⟩,⟨(R u94 (R u92 Z1345 92) 94),(R Z5299 u56 56),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R u109 Z2325 109),(R Z6240 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3553,(R Z7510 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4903,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5521 u23 23) u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2528 49),(R Z6732 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R Z5062 u78 78),Z972,Z972⟩,⟨Z1991,Z5661,Z1991,Z1991⟩,⟨(R u128 Z2881 128),(R Z7054 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z268,Z4508,Z268,Z268⟩,⟨(R u94 Z1138 94),Z5207,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2177,Z5855,Z2177,Z2177⟩,⟨Z3328,(R (R Z7341 u16 16) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z402,(R (R Z4758 u78 78) u96 96),Z402,Z402⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5342 u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2357 109),(R (R Z6288 u16 16) u122 122),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3619,(R Z7673 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u45 Z631 45),(R Z4927 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R (R Z5540 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2617 113),(R Z6788 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z4314 u23 23) u87 87),Z141,Z141⟩,⟨Z1005,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z2034,Z5707,Z2034,Z2034⟩,⟨(R u43 Z3011 43),(R (R Z7186 u16 16) u122 122),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z309,(R Z4570 u96 96),Z309,Z309⟩,⟨(R (R Z1248 u87 87) u96 96),Z5246,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u43 Z2224 43),Z6000,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3434,(R (R Z7393 u16 16) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z483,(R (R Z4817 u23 23) u87 87),Z483,Z483⟩,⟨(R u94 Z1498 94),Z5384,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6406,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3713⟩,⟨⟨(R Z749 u16 16),(R (R Z4967 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5561 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4068 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5003,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z5592,Z1890,Z1890⟩,⟨Z2775,(R (R Z6930 u16 16) u122 122),Z2775,Z2775⟩⟩,⟨⟨Z184,(R (R (R Z4405 u23 23) u56 56) u87 87),Z184,Z184⟩,⟨(R Z1089 u87 87),(R (R Z5150 u78 78) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2072 u56 56),(R Z5761 u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7301 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z359,Z4642,Z359,Z359⟩,⟨Z1307,(R Z5275 u96 96),Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z6174,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩,⟨⟨(R u107 Z545 107),(R Z4866 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,Z5473,Z1578,Z1578⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z5042,Z928,Z928⟩,⟨Z1965,Z5641,Z1965,Z1965⟩,⟨Z2821,Z6967,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z231 65),Z4470,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1116 u30 30),(R Z5185 u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2099,(R Z5813 u56 56),Z2099,Z2099⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7325 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨Z389,Z4734,Z389,Z389⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨Z2329,(R Z6248 u16 16),Z2329,Z2329⟩,⟨Z3564,(R Z7558 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u92 Z597 92),(R Z4908 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5525 u23 23) u87 87),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2532 49),Z6758,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4236,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),(R (R Z5069 u56 56) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1995,(R Z5665 u96 96),Z1995,Z1995⟩,⟨(R u49 Z2902 49),(R Z7061 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z276,(R Z4514 u96 96),Z276,Z276⟩,⟨Z1144,(R (R Z5223 u23 23) u87 87),Z1144,Z1144⟩,⟨(R Z2203 u108 108),Z5862,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3359,(R Z7350 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z414 1),Z4772,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5351,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R Z2381 u78 78),Z6304,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3635,(R Z7685 u122 122),Z3635,Z3635⟩⟩,⟨⟨(R u109 Z660 109),Z4932,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,(R (R (R Z5544 u23 23) u87 87) u96 96),Z1756,Z1756⟩,⟨(R Z2651 u56 56),(R Z6801 u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3984⟩⟩,⟨⟨⟨Z156,(R (R Z4374 u23 23) u87 87),Z156,Z156⟩,⟨Z1018,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1018,Z1018⟩,⟨Z2043,(R Z5711 u96 96),Z2043,Z2043⟩,⟨(R u45 Z3108 45),Z7196,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z328,(R Z4588 u96 96),Z328,Z328⟩,⟨(R (R Z1252 u87 87) u96 96),Z5250,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u107 Z2235 107),(R Z6012 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3454,(R Z7406 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z500,(R (R (R Z4822 u23 23) u56 56) u87 87),Z500,Z500⟩,⟨Z1506,(R Z5404 u56 56),Z1506,Z1506⟩,⟨(R u128 Z2481 128),(R Z6430 u116 116),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3741⟩,⟨⟨Z772,(R (R Z4971 u23 23) u87 87),Z772,Z772⟩,⟨(R u107 Z1828 107),(R (R Z5566 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),(R Z6885 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4088,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R (R Z4977 u23 23) u87 87),Z808,Z808⟩,⟨Z1853,(R (R Z5572 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2754,Z6911,Z2754,Z2754⟩⟩,⟨⟨Z162,(R (R (R Z4381 u23 23) u87 87) u96 96),Z162,Z162⟩,⟨Z1027,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1027,Z1027⟩,⟨Z2049,Z5742,Z2049,Z2049⟩,⟨(R u109 Z3134 109),Z7240,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z341,Z4602,Z341,Z341⟩,⟨Z1276,Z5257,Z1276,Z1276⟩,⟨(R u43 Z2244 43),Z6050,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3463,(R Z7418 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R Z508 u78 78),Z4836,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1554 94),Z5417,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u49 Z2496 49),Z6452,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4148 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5011,Z883,Z883⟩,⟨(R u109 Z1925 109),Z5607,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2784,Z6939,Z2784,Z2784⟩⟩,⟨⟨Z190,(R (R Z4416 u23 23) u87 87),Z190,Z190⟩,⟨Z1095,(R (R Z5156 u78 78) u96 96),Z1095,Z1095⟩,⟨Z2082,(R (R Z5775 u56 56) u96 96),Z2082,Z2082⟩,⟨Z3211,(R Z7307 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z372,(R Z4680 u56 56),Z372,Z372⟩,⟨(R (R Z1328 u28 28) u30 30),Z5283,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3521,(R Z7477 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u107 Z556 107),Z4882,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R (R Z6682 u116 116) u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z5049,Z933,Z933⟩,⟨Z1981,(R Z5648 u56 56),Z1981,Z1981⟩,⟨(R Z2839 u87 87),(R Z6987 u116 116),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z244,Z4480,Z244,Z244⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5833 u56 56),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3318,(R Z7332 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z395,(R Z4747 u56 56),Z395,Z395⟩,⟨(R u92 Z1389 92),(R (R Z5329 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2334 45),(R Z6270 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3606,(R Z7576 u122 122),Z3606,Z3606⟩⟩,⟨⟨(R u92 Z608 92),(R Z4916 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1678,(R (R Z5531 u23 23) u87 87),Z1678,Z1678⟩,⟨Z2575,(R Z6768 u16 16),Z2575,Z2575⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4270,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R Z5079 u78 78),Z992,Z992⟩,⟨Z2018,Z5685,Z2018,Z2018⟩,⟨Z2956,(R Z7175 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R Z294 u78 78),Z4534,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(R (R (R Z5231 u23 23) u56 56) u87 87),Z1218,Z1218⟩,⟨(R u43 Z2213 43),(R Z5968 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3390,(R (R Z7375 u16 16) u122 122),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z449 65),(R Z4789 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1489 u30 30),(R Z5373 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6332 u116 116),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3672,(R (R Z7835 u116 116) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4940,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1778,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1778,Z1778⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4990,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1870,(R (R (R Z5577 u23 23) u56 56) u87 87),Z1870,Z1870⟩,⟨Z2759,(R Z6920 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z172,(R (R Z4388 u23 23) u87 87),Z172,Z172⟩,⟨Z1042,(R (R Z5128 u78 78) u96 96),Z1042,Z1042⟩,⟨Z2054,(R Z5748 u56 56),Z2054,Z2054⟩,⟨(R u109 Z3145 109),(R Z7281 u122 122),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z350 u87 87),Z4620,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1292,(R Z5264 u56 56),Z1292,Z1292⟩,⟨(R u43 Z2251 43),Z6078,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3488,(R Z7429 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z512,Z4847,Z512,Z512⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R Z5423 u23 23) u87 87),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u113 Z2507 113),Z6504,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4156 u78 78),Z35,Z35⟩,⟨Z906,Z5027,Z906,Z906⟩,⟨Z1949,Z5619,Z1949,Z1949⟩,⟨Z2801,Z6943,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R Z5166 u78 78),Z1101,Z1101⟩,⟨Z2088,(R Z5792 u56 56),Z2088,Z2088⟩,⟨(R Z3236 u64 64),(R Z7314 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z382,Z4702,Z382,Z382⟩,⟨(R u94 Z1338 94),Z5291,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 Z2322 109),(R Z6234 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3546,Z7501,Z3546,Z3546⟩⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨Z1611,(R (R (R Z5517 u23 23) u56 56) u87 87),Z1611,Z1611⟩,⟨(R u49 Z2525 49),Z6720,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z5056,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1987,Z5655,Z1987,Z1987⟩,⟨(R u128 Z2875 128),(R (R Z7029 u116 116) u122 122),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z262,Z4492,Z262,Z262⟩,⟨(R u94 Z1135 94),Z5202,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2155,(R Z5843 u56 56),Z2155,Z2155⟩,⟨Z3324,(R (R Z7338 u16 16) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z399,(R Z4752 u78 78),Z399,Z399⟩,⟨(R Z1412 u123 123),(R (R (R Z5336 u23 23) u56 56) u87 87),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2338 45),(R Z6280 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3615,(R Z7638 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4923 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5536 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R Z5087 u78 78),Z999,Z999⟩,⟨Z2025,Z5696,Z2025,Z2025⟩,⟨(R Z2968 u60 60),(R Z7182 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4558 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1240,Z5241,Z1240,Z1240⟩,⟨(R u43 Z2221 43),Z5978,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3418,(R (R Z7386 u16 16) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z472,(R (R Z4813 u23 23) u87 87),Z472,Z472⟩,⟨(R u94 Z1494 94),(R Z5377 u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,Z3691⟩,⟨⟨(R Z746 u16 16),Z4950,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R (R Z5558 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5000,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R (R Z5583 u23 23) u56 56) u87 87),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨Z2772,(R Z6926 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z178,(R (R Z4399 u23 23) u87 87),Z178,Z178⟩,⟨Z1067,(R (R Z5138 u78 78) u96 96),Z1067,Z1067⟩,⟨Z2062,(R (R Z5757 u56 56) u96 96),Z2062,Z2062⟩,⟨Z3153,(R Z7296 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z354,Z4630,Z354,Z354⟩,⟨Z1302,(R Z5270 u96 96),Z1302,Z1302⟩,⟨(R u45 Z2307 45),(R Z6152 u116 116),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3495,Z7436,Z3495,Z3495⟩⟩,⟨⟨(R u43 Z522 43),(R Z4859 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1573,Z5435,Z1573,Z1573⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z5035,Z921,Z921⟩,⟨Z1959,Z5631,Z1959,Z1959⟩,⟨Z2816,(R Z6957 u122 122),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z225 65),Z4450,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R Z5178 u78 78),Z1108,Z1108⟩,⟨Z2093,Z5801,Z2093,Z2093⟩,⟨(R u128 Z3292 128),(R (R Z7318 u16 16) u122 122),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z386,(R Z4716 u56 56),Z386,Z386⟩,⟨(R u92 Z1347 92),Z5301,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2326 109),(R Z6242 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3555,(R Z7517 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R (R Z5522 u23 23) u87 87) u96 96),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2529 49),Z6736,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4229,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5063 u78 78) u96 96),Z982,Z982⟩,⟨Z1992,Z5662,Z1992,Z1992⟩,⟨Z2882,(R Z7055 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z270,Z4510,Z270,Z270⟩,⟨(R u94 Z1139 94),Z5211,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2178,Z5856,Z2178,Z2178⟩,⟨Z3339,(R Z7345 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z403,(R Z4759 u78 78),Z403,Z403⟩,⟨(R u92 Z1447 92),Z5344,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2360 109),Z6296,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3620,(R Z7676 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u45 Z634 45),Z4928,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1743,(R (R Z5541 u23 23) u87 87),Z1743,Z1743⟩,⟨(R (R Z2626 u116 116) u123 123),Z6790,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z3910⟩⟩,⟨⟨⟨Z146,Z4338,Z146,Z146⟩,⟨Z1008,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨Z2035,(R Z5708 u96 96),Z2035,Z2035⟩,⟨(R u43 Z3016 43),Z7190,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z315,(R (R Z4574 u56 56) u96 96),Z315,Z315⟩,⟨(R (R Z1249 u87 87) u96 96),Z5247,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3439,Z7398,Z3439,Z3439⟩⟩,⟨⟨Z484,(R (R Z4818 u23 23) u87 87),Z484,Z484⟩,⟨(R u94 Z1499 94),Z5391,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6420,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3716⟩,⟨⟨Z755,(R (R Z4968 u23 23) u87 87),Z755,Z755⟩,⟨(R u107 Z1818 107),(R (R (R Z5562 u23 23) u56 56) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5004,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5593,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2776,Z6932,Z2776,Z2776⟩⟩,⟨⟨Z185,(R (R (R Z4407 u23 23) u56 56) u87 87),Z185,Z185⟩,⟨(R Z1090 u87 87),(R (R Z5151 u78 78) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2076,(R (R Z5764 u56 56) u96 96),Z2076,Z2076⟩,⟨(R u128 (R u94 Z3188 94) 128),(R (R Z7302 u16 16) u116 116),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨Z360,Z4646,Z360,Z360⟩,⟨Z1315,(R Z5276 u96 96),Z1315,Z1315⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3501,Z7471,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z547 107),Z4870,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,(R Z5043 u56 56),Z929,Z929⟩,⟨Z1968,Z5642,Z1968,Z1968⟩,⟨Z2827,(R Z6969 u122 122),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z232 65),(R Z4473 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1123 94),(R Z5186 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2100,(R Z5819 u56 56),Z2100,Z2100⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7326 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z390,(R (R Z4737 u23 23) u87 87),Z390,Z390⟩,⟨(R Z1383 u28 28),(R Z5309 u56 56),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2330 45),(R Z6250 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,(R (R Z7559 u116 116) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u92 Z599 92),(R Z4909 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5526 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6764 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4240 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R Z5071 u78 78),Z986,Z986⟩,⟨Z2006,(R Z5666 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2937 113),(R Z7062 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z277,(R Z4515 u96 96),Z277,Z277⟩,⟨Z1201,(R (R Z5224 u23 23) u87 87),Z1201,Z1201⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z5865 u56 56),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3372,(R (R Z7351 u16 16) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z434 65),(R Z4774 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5359 u56 56),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6306,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3637,(R Z7710 u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u109 Z663 109),(R Z4933 u56 56),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1768,Z1768⟩,⟨(R Z2652 u60 60),Z6803,(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨Z158,(R (R Z4375 u23 23) u87 87),Z158,Z158⟩,⟨(R u92 Z1020 92),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2044,(R Z5716 u96 96),Z2044,Z2044⟩,⟨(R u45 Z3113 45),Z7221,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z330,Z4592,Z330,Z330⟩,⟨(R Z1253 u96 96),Z5251,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u107 Z2237 107),Z6016,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3456,Z7408,Z3456,Z3456⟩⟩,⟨⟨Z501,(R (R Z4824 u23 23) u87 87),Z501,Z501⟩,⟨Z1507,(R Z5408 u56 56),Z1507,Z1507⟩,⟨(R Z2483 u108 108),Z6434,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3756⟩,⟨⟨Z773,(R (R Z4972 u23 23) u87 87),Z773,Z773⟩,⟨Z1833,(R (R Z5567 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2726 113),Z6890,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4081 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4102,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z810,(R (R Z4978 u23 23) u87 87),Z810,Z810⟩,⟨Z1856,(R (R (R Z5573 u23 23) u56 56) u87 87),Z1856,Z1856⟩,⟨(R Z2755 u56 56),(R Z6917 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z164,(R (R (R Z4382 u23 23) u87 87) u96 96),Z164,Z164⟩,⟨(R u92 Z1029 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2050,(R Z5743 u56 56),Z2050,Z2050⟩,⟨(R u109 Z3137 109),Z7242,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z347 u87 87),Z4614,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1278,(R Z5258 u96 96),Z1278,Z1278⟩,⟨(R u43 Z2246 43),Z6070,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3464,Z7419,Z3464,Z3464⟩⟩,⟨⟨Z509,Z4837,Z509,Z509⟩,⟨(R u94 Z1563 94),(R (R Z5418 u23 23) u87 87),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u49 Z2499 49),Z6464,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4150 u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z5012 u96 96),Z895,Z895⟩,⟨(R u109 Z1931 109),(R Z5608 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2785,Z6940,Z2785,Z2785⟩⟩,⟨⟨Z191,(R (R Z4418 u23 23) u87 87),Z191,Z191⟩,⟨Z1096,(R Z5159 u78 78),Z1096,Z1096⟩,⟨Z2084,(R Z5778 u96 96),Z2084,Z2084⟩,⟨(R Z3232 u64 64),(R Z7308 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4688,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u94 (R u92 Z1334 92) 94),Z5284,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u109 Z2319 109),(R Z6214 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3525,(R Z7480 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u107 Z557 107),(R Z4885 u56 56),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,(R (R Z5513 u23 23) u87 87),Z1591,Z1591⟩,⟨Z2522,(R (R Z6684 u116 116) u122 122),Z2522,Z2522⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4205,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z5050,Z934,Z934⟩,⟨Z1982,Z5652,Z1982,Z1982⟩,⟨(R u128 Z2868 128),Z6989,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z247,Z4482,Z247,Z247⟩,⟨(R u94 Z1130 94),Z5197,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5834 u56 56),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3320,(R Z7335 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z396,Z4749,Z396,Z396⟩,⟨(R u92 Z1391 92),(R (R (R Z5330 u23 23) u87 87) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2335 45),(R Z6272 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3609,(R Z7583 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z613 u108 108),(R Z4919 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6773 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4274 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R Z5080 u78 78),Z993,Z993⟩,⟨Z2020,Z5686,Z2020,Z2020⟩,⟨Z2963,(R Z7176 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z295 u78 78),Z4548,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5233 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2214 43),Z5970,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3399,(R (R Z7378 u16 16) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z455,Z4790,Z455,Z455⟩,⟨(R Z1490 u30 30),(R Z5374 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6338,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3677,(R (R Z7846 u116 116) u122 122),Z3677,Z3677⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4942 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1779,(R (R Z5551 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2687 49),(R Z6824 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4992 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1876,(R (R Z5579 u23 23) u87 87),Z1876,Z1876⟩,⟨(R Z2760 u56 56),(R Z6921 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z173,(R (R Z4392 u23 23) u87 87),Z173,Z173⟩,⟨(R Z1063 u23 23),(R Z5133 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2056,(R Z5749 u56 56),Z2056,Z2056⟩,⟨(R u109 Z3147 109),(R Z7293 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z351 u87 87),Z4624,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1293,Z5267,Z1293,Z1293⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3489,Z7430,Z3489,Z3489⟩⟩,⟨⟨(R u43 Z516 43),Z4848,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R (R (R Z5427 u23 23) u56 56) u87 87),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2508 113),(R Z6514 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4158 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z5028,Z907,Z907⟩,⟨Z1953,Z5624,Z1953,Z1953⟩,⟨Z2804,(R Z6944 u122 122),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z200 1),(R Z4430 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R Z5171 u78 78),Z1102,Z1102⟩,⟨Z2089,Z5794,Z2089,Z2089⟩,⟨(R u128 Z3246 128),(R (R Z7315 u16 16) u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z383,Z4704,Z383,Z383⟩,⟨(R u94 Z1339 94),(R Z5294 u56 56),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u109 Z2323 109),(R Z6236 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4899 u56 56),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1614,(R (R Z5519 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4216 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,(R Z5057 u78 78),Z960,Z960⟩,⟨Z1988,Z5656,Z1988,Z1988⟩,⟨Z2876,(R Z7037 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z263,Z4494,Z263,Z263⟩,⟨(R u94 Z1136 94),Z5203,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2171,(R Z5849 u56 56),Z2171,Z2171⟩,⟨Z3325,(R Z7339 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z400,(R (R (R Z4754 u23 23) u78 78) u87 87),Z400,Z400⟩,⟨(R u92 Z1441 92),(R (R Z5339 u23 23) u87 87),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2339 45),(R Z6284 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3616,Z7640,Z3616,Z3616⟩⟩,⟨⟨(R u45 Z627 45),Z4924,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5537 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z6781,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4310,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1001,Z1001⟩,⟨Z2028,Z5700,Z2028,Z2028⟩,⟨(R Z2970 u60 60),(R (R Z7183 u16 16) u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4566 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1243,Z5242,Z1243,Z1243⟩,⟨(R u43 Z2222 43),Z5982,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3432,(R (R Z7388 u16 16) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z475,(R (R Z4814 u23 23) u87 87),Z475,Z475⟩,⟨(R u94 Z1496 94),(R (R Z5378 u56 56) u96 96),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R Z2456 u64 64),(R Z6384 u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3708⟩,⟨⟨(R Z747 u16 16),Z4951,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R (R Z5559 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2712 113),Z6863,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R (R Z4066 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5001,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1888 u108 108) u116 116),(R (R Z5586 u23 23) u87 87),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨Z2773,(R (R Z6927 u16 16) u116 116),Z2773,Z2773⟩⟩,⟨⟨Z179,(R (R Z4400 u23 23) u87 87),Z179,Z179⟩,⟨(R Z1068 u23 23),(R (R Z5148 u78 78) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2064,(R Z5759 u96 96),Z2064,Z2064⟩,⟨Z3158,(R Z7299 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z356,Z4632,Z356,Z356⟩,⟨Z1304,(R Z5271 u96 96),Z1304,Z1304⟩,⟨(R u45 Z2310 45),(R Z6170 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3496,Z7438,Z3496,Z3496⟩⟩,⟨⟨(R u43 Z531 43),(R Z4860 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,(R Z5439 u56 56),Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R Z6624 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R Z5038 u56 56),Z922,Z922⟩,⟨Z1962,Z5638,Z1962,Z1962⟩,⟨Z2818,Z6959,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z226 65),Z4466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R Z5182 u78 78),Z1111,Z1111⟩,⟨Z2094,(R Z5807 u56 56),Z2094,Z2094⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7320 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z387,(R Z4718 u56 56),Z387,Z387⟩,⟨(R u94 Z1350 94),Z5302,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 Z2327 109),(R Z6244 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3559,Z7519,Z3559,Z3559⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4905 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1621 u96 96),(R (R Z5523 u23 23) u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2530 49),Z6742,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4231,Z87,Z87⟩,⟨(R Z983 u87 87),(R Z5067 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1993,(R Z5663 u96 96),Z1993,Z1993⟩,⟨(R u128 Z2886 128),(R Z7056 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z272,Z4512,Z272,Z272⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨Z2199,(R Z5858 u56 56),Z2199,Z2199⟩,⟨Z3352,(R Z7347 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z404,Z4768,Z404,Z404⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5346,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u109 Z2361 109),Z6298,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3632,(R Z7678 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u109 Z657 109),Z4929,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R (R (R Z5542 u23 23) u87 87) u96 96),Z1754,Z1754⟩,⟨(R (R Z2649 u56 56) u60 60),Z6794,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z3918 u23 23) u87 87)⟩⟩,⟨⟨⟨Z147,Z4366,Z147,Z147⟩,⟨Z1016,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z1016,Z1016⟩,⟨Z2038,(R Z5709 u96 96),Z2038,Z2038⟩,⟨(R u43 Z3018 43),Z7194,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z318,(R Z4584 u96 96),Z318,Z318⟩,⟨(R Z1250 u87 87),(R Z5248 u96 96),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2232 107),Z6008,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3451,Z7399,Z3451,Z3451⟩⟩,⟨⟨Z485,(R (R Z4820 u23 23) u87 87),Z485,Z485⟩,⟨(R u94 Z1500 94),Z5396,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6422,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z756,(R (R (R Z4969 u23 23) u87 87) u96 96),Z756,Z756⟩,⟨(R u107 Z1819 107),(R (R Z5564 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2719 113),(R Z6872 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4142 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),Z5596,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2779,Z6933,Z2779,Z2779⟩⟩,⟨⟨Z186,(R (R (R Z4408 u23 23) u56 56) u87 87),Z186,Z186⟩,⟨(R Z1091 u87 87),(R (R Z5152 u78 78) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2078,(R Z5766 u96 96),Z2078,Z2078⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7303 u16 16),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨Z365,Z4648,Z365,Z365⟩,⟨Z1316,Z5277,Z1316,Z1316⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,(R Z7472 u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u107 Z548 107),Z4875,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1582,Z5482,Z1582,Z1582⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4186 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z5045,Z930,Z930⟩,⟨Z1972,(R Z5643 u56 56),Z1972,Z1972⟩,⟨Z2830,Z6971,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z233 65),(R Z4474 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,(R Z5192 u78 78),Z1125,Z1125⟩,⟨Z2101,(R Z5828 u56 56),Z2101,Z2101⟩,⟨(R u128 Z3304 128),(R (R Z7327 u16 16) u116 116),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z391,(R Z4741 u96 96),Z391,Z391⟩,⟨(R Z1385 u28 28),Z5312,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6252 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3589,(R Z7564 u122 122),Z3589,Z3589⟩⟩,⟨⟨Z602,(R (R Z4911 u78 78) u96 96),Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5527 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6765 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4246,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),(R Z5072 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2012,(R Z5671 u96 96),Z2012,Z2012⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z7066 u16 16) u122 122),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z285,Z4524,Z285,Z285⟩,⟨Z1212,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1212,Z1212⟩,⟨(R (R Z2205 u108 108) u122 122),Z5868,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3373,(R Z7370 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z437 65),(R Z4780 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5362,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6320,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3639,(R Z7721 u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u109 Z664 109),Z4935,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R (R Z5546 u23 23) u87 87) u96 96),Z1772,Z1772⟩,⟨(R (R Z2653 u56 56) u60 60),Z6812,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(R Z4012 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4376 u23 23) u87 87),Z159,Z159⟩,⟨Z1021,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1021,Z1021⟩,⟨Z2046,Z5731,Z2046,Z2046⟩,⟨(R u45 Z3115 45),Z7227,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z331,Z4596,Z331,Z331⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z6034,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3458,Z7411,Z3458,Z3458⟩⟩,⟨⟨Z505,(R (R Z4825 u23 23) u87 87),Z505,Z505⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z6438,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩,⟨⟨Z774,(R (R Z4973 u23 23) u87 87),Z774,Z774⟩,⟨Z1837,(R (R (R Z5568 u23 23) u56 56) u87 87),Z1837,Z1837⟩,⟨Z2734,(R Z6901 u16 16),Z2734,Z2734⟩,(R Z4082 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z812,Z4986,Z812,Z812⟩,⟨Z1858,(R (R Z5575 u23 23) u87 87),Z1858,Z1858⟩,⟨(R Z2756 u56 56),(R Z6918 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z166,(R (R (R Z4383 u23 23) u87 87) u96 96),Z166,Z166⟩,⟨(R u92 Z1032 92),(R Z5115 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2051,Z5745,Z2051,Z2051⟩,⟨(R u109 Z3139 109),(R Z7270 u122 122),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z348,Z4616,Z348,Z348⟩,⟨Z1279,Z5262,Z1279,Z1279⟩,⟨(R u43 Z2247 43),Z6072,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3465,Z7423,Z3465,Z3465⟩⟩,⟨⟨(R Z510 u78 78),Z4838,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R Z5419 u23 23) u87 87),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u49 Z2505 49),(R Z6476 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4152 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z5015 u96 96),Z898,Z898⟩,⟨Z1939,(R Z5609 u96 96),Z1939,Z1939⟩,⟨Z2786,(R Z6941 u116 116),Z2786,Z2786⟩⟩,⟨⟨Z192,(R (R Z4420 u23 23) u87 87),Z192,Z192⟩,⟨Z1098,(R Z5164 u78 78),Z1098,Z1098⟩,⟨Z2085,(R (R Z5779 u56 56) u96 96),Z2085,Z2085⟩,⟨(R Z3234 u64 64),(R Z7309 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨(R u92 Z1335 92),(R Z5288 u56 56),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩,⟨⟨(R u107 Z558 107),Z4888,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1598 u23 23),(R (R Z5515 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u49 Z2523 49),(R Z6715 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u23 23),(R Z5052 u56 56),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1983,(R Z5653 u96 96),Z1983,Z1983⟩,⟨Z2869,(R Z7020 u122 122),Z2869,Z2869⟩⟩,⟨⟨Z258,Z4484,Z258,Z258⟩,⟨Z1131,(R Z5198 u96 96),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5837,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3321,(R Z7336 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z397,Z4750,Z397,Z397⟩,⟨(R u92 Z1392 92),(R (R Z5331 u23 23) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2336 45),(R (R Z6276 u16 16) u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3613,(R Z7621 u122 122),Z3613,Z3613⟩⟩,⟨⟨Z618,(R Z4920 u78 78),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5533 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6774 u16 16) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z5084 u56 56) u78 78),Z995,Z995⟩,⟨Z2021,Z5692,Z2021,Z2021⟩,⟨Z2965,(R Z7177 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z296,Z4550,Z296,Z296⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5234 u23 23) u87 87),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2217 43),Z5972,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3412,(R Z7379 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z459,Z4793,Z459,Z459⟩,⟨Z1492,(R Z5375 u96 96),Z1492,Z1492⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6342 u122 122),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3680⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4946,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,(R (R Z5554 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2688 49),(R Z6827 u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4118,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z828 u96 96),Z4996,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R (R Z1884 u108 108) u116 116),(R (R Z5580 u23 23) u87 87),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨Z2764,(R Z6924 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z174,(R (R Z4396 u23 23) u87 87),Z174,Z174⟩,⟨(R Z1064 u23 23),(R Z5136 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2058,Z5752,Z2058,Z2058⟩,⟨(R u109 Z3150 109),(R Z7294 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z352 u87 87),Z4626,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1299,(R Z5268 u96 96),Z1299,Z1299⟩,⟨(R u45 Z2300 45),(R Z6108 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3491,Z7431,Z3491,Z3491⟩⟩,⟨⟨(R u43 Z519 43),(R Z4849 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R Z5429 u23 23) u87 87),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R u113 Z2509 113),(R Z6516 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4166 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z5032 u56 56),Z908,Z908⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨(R (R Z2810 u23 23) u56 56),Z6948,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4434,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R (R Z5174 u56 56) u78 78),Z1105,Z1105⟩,⟨Z2090,Z5795,Z2090,Z2090⟩,⟨(R Z3263 u123 123),(R Z7316 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z384,Z4706,Z384,Z384⟩,⟨(R u94 (R u92 Z1344 92) 94),Z5298,(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R u109 Z2324 109),(R Z6238 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3551,(R Z7507 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z587 u16 16),(R Z4900 u56 56),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1617,(R (R Z5520 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u49 Z2527 49),(R Z6729 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R (R Z5059 u23 23) u78 78) u87 87),Z971,Z971⟩,⟨Z1990,Z5658,Z1990,Z1990⟩,⟨(R u128 Z2880 128),(R Z7053 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z267,Z4496,Z267,Z267⟩,⟨Z1137,(R Z5204 u56 56),Z1137,Z1137⟩,⟨Z2175,(R Z5853 u56 56),Z2175,Z2175⟩,⟨Z3326,(R Z7340 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z401,(R Z4757 u78 78),Z401,Z401⟩,⟨(R u92 Z1442 92),Z5340,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2356 109),(R (R Z6286 u16 16) u122 122),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3618,(R Z7641 u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u45 Z628 45),Z4925,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R (R (R Z5538 u23 23) u56 56) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6787,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4312,Z139,Z139⟩,⟨Z1002,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1002,Z1002⟩,⟨Z2032,Z5701,Z2032,Z2032⟩,⟨Z2971,(R Z7184 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z300,(R Z4568 u96 96),Z300,Z300⟩,⟨Z1246,(R Z5243 u56 56),Z1246,Z1246⟩,⟨(R u43 Z2223 43),Z5984,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3433,(R (R (R Z7390 u16 16) u116 116) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z478,(R (R (R Z4816 u23 23) u87 87) u96 96),Z478,Z478⟩,⟨(R u94 Z1497 94),(R Z5381 u96 96),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R Z2457 u16 16),Z6402,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3710⟩,⟨⟨(R Z748 u16 16),(R (R Z4966 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5560 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R Z6869 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4067 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5002 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1889 u108 108) u116 116),Z5587,(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨Z2774,(R Z6928 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z180,(R (R Z4404 u23 23) u87 87),Z180,Z180⟩,⟨Z1076,(R (R Z5149 u78 78) u96 96),Z1076,Z1076⟩,⟨Z2067,(R Z5760 u96 96),Z2067,Z2067⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7300 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z357,(R Z4636 u56 56),Z357,Z357⟩,⟨Z1305,(R Z5272 u96 96),Z1305,Z1305⟩,⟨(R u45 Z2311 45),(R Z6172 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3498,(R Z7466 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4864 u56 56) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5463,Z1576,Z1576⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u56 56) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z925,Z5041,Z925,Z925⟩,⟨Z1964,(R Z5639 u56 56),Z1964,Z1964⟩,⟨Z2819,Z6960,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z227 65),Z4469,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5183 u56 56) u78 78),Z1114,Z1114⟩,⟨Z2096,Z5809,Z2096,Z2096⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7321 u16 16),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z388,Z4732,Z388,Z388⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨(R u109 Z2328 109),(R Z6246 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3560,(R Z7552 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5524 u23 23) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2531 49),(R Z6748 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),(R Z5068 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1994,(R Z5664 u96 96),Z1994,Z1994⟩,⟨(R Z2889 u116 116),(R Z7060 u16 16),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z273,(R Z4513 u96 96),Z273,Z273⟩,⟨(R u94 Z1141 94),(R (R Z5222 u23 23) u87 87),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z5859 u56 56),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3357,(R (R Z7348 u16 16) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z405,(R (R Z4770 u23 23) u87 87),Z405,Z405⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5350,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2363 109),Z6302,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3633,(R (R Z7680 u116 116) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u109 Z659 109),Z4931,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R (R (R Z5543 u23 23) u87 87) u96 96),Z1755,Z1755⟩,⟨(R (R Z2650 u56 56) u60 60),Z6800,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3976⟩⟩,⟨⟨⟨Z149,(R (R Z4373 u23 23) u87 87),Z149,Z149⟩,⟨(R u92 Z1017 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2041,(R Z5710 u96 96),Z2041,Z2041⟩,⟨Z3105,Z7195,Z3105,Z3105⟩⟩,⟨⟨(R Z323 u23 23),(R Z4586 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1251 u87 87) u96 96),Z5249,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u107 Z2234 107),(R Z6010 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,Z7405,Z3452,Z3452⟩⟩,⟨⟨Z489,(R (R Z4821 u23 23) u87 87),Z489,Z489⟩,⟨(R u94 Z1501 94),Z5403,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u128 Z2477 128),Z6426,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3735⟩,⟨⟨Z758,(R (R Z4970 u23 23) u87 87),Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5565 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R Z6875 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4144 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5008 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),Z5597,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2781,Z6934,Z2781,Z2781⟩⟩,⟨⟨Z188,(R (R Z4413 u23 23) u87 87),Z188,Z188⟩,⟨Z1093,(R (R (R Z5153 u56 56) u78 78) u96 96),Z1093,Z1093⟩,⟨Z2079,(R Z5767 u96 96),Z2079,Z2079⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7304 u16 16),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨Z366,Z4674,Z366,Z366⟩,⟨Z1317,Z5278,Z1317,Z1317⟩,⟨(R u109 Z2315 109),Z6186,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3517,(R Z7474 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u107 Z551 107),Z4878,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,(R (R Z5509 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R Z6676 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4188 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z5046,Z931,Z931⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R Z2835 u87 87),Z6978,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4475 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1126 94),(R (R Z5194 u23 23) u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5830,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7328 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z392,Z4743,Z392,Z392⟩,⟨(R u92 Z1387 92),(R (R Z5313 u23 23) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2332 45),(R Z6262 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩,⟨⟨(R u92 Z603 92),(R Z4912 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5528 u23 23) u56 56) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6766 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4248,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z5074 u23 23) u78 78) u87 87),Z989,Z989⟩,⟨Z2015,Z5679,Z2015,Z2015⟩,⟨Z2952,(R Z7173 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z286,Z4530,Z286,Z286⟩,⟨Z1213,(R (R Z5229 u23 23) u87 87),Z1213,Z1213⟩,⟨(R u43 Z2210 43),(R Z5871 u56 56),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3375,(R (R Z7372 u16 16) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z440 65),Z4782,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5363 u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6328,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3641,(R Z7724 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z665 u78 78),Z4936,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1774,(R (R (R (R Z5547 u23 23) u56 56) u87 87) u96 96),Z1774,Z1774⟩,⟨(R (R Z2654 u56 56) u60 60),Z6818,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4032⟩⟩,⟨⟨⟨Z160,(R (R Z4378 u23 23) u87 87),Z160,Z160⟩,⟨(R u92 Z1023 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2047,Z5738,Z2047,Z2047⟩,⟨(R u45 Z3119 45),Z7232,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z333,Z4598,Z333,Z333⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z6040 u16 16),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3460,Z7416,Z3460,Z3460⟩⟩,⟨⟨(R Z506 u78 78),(R Z4828 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1550 94),Z5411,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2491 49),(R Z6442 u122 122),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3759⟩,⟨⟨Z775,(R (R Z4974 u23 23) u87 87),Z775,Z775⟩,⟨Z1849,(R (R Z5570 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2742,Z6902,Z2742,Z2742⟩,(R Z4083 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23434 ok23434)
